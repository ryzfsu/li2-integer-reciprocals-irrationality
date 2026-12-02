/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G020.Coordinates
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
def q11EdgeS002G020082F02U : Rat := ((6150521673341898460661 : Rat) / 1257456665819175445000)
def q11EdgeS002G020082F02LogArgument : Rat := ((37877796230776349152544156369108361364556921 : Rat) / 1581197266413077471910230259690948025000000)
def q11EdgeS002G020082F02AtanArgument : Rat := ((6150521673341898460661 : Rat) / 221086807675000000000)
theorem q11EdgeS002G020082F02U_exact : q11EdgeS002G020082X + frequencyEdge 2 = q11EdgeS002G020082F02U := by
  have hBridge1 : q11EdgeS002G020082X = N3.frac (3006880008793959848161) (1257456665819175445000) := rfl
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1257456665819175445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1257456665819175445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3006880008793959848161 : Int) * 2 + (5 : Int) * 1257456665819175445000) * (1257456665819175445000 : Int) = (6150521673341898460661 : Int) * 1257456665819175445000 * 2 := rfl
  have hBridge7 : (q11EdgeS002G020082X + frequencyEdge 2) = N3.frac (6150521673341898460661) (1257456665819175445000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G020082F02U = N3.frac (6150521673341898460661) (1257456665819175445000) := rfl
  have hInt9 : (1257456665819175445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1257456665819175445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (6150521673341898460661 : Int) * 1257456665819175445000 = (6150521673341898460661 : Int) * 1257456665819175445000 := rfl
  have hBridge12 : (q11EdgeS002G020082X + frequencyEdge 2) = q11EdgeS002G020082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G020082F02LogArgument_exact : q11EdgeS002G020082F02U ^ 2 + q11EdgeS002G020082Y ^ 2 = q11EdgeS002G020082F02LogArgument := by
  have hBridge1 : q11EdgeS002G020082F02U = N3.frac (6150521673341898460661) (1257456665819175445000) := rfl
  have hInt2 : (1257456665819175445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1257456665819175445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1581197266413077471910230259690948025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6150521673341898460661 : Int) * (6150521673341898460661 : Int) * (1581197266413077471910230259690948025000000 : Int) = (37828916854248426713638531369108361364556921 : Int) * 1257456665819175445000 * 1257456665819175445000 := rfl
  have hBridge6 : (q11EdgeS002G020082F02U * q11EdgeS002G020082F02U) = N3.frac (37828916854248426713638531369108361364556921) (1581197266413077471910230259690948025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082F02U ^ 2) = (q11EdgeS002G020082F02U * q11EdgeS002G020082F02U) := pow_two q11EdgeS002G020082F02U
  have hBridge8 : (q11EdgeS002G020082F02U ^ 2) = N3.frac (37828916854248426713638531369108361364556921) (1581197266413077471910230259690948025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G020082Y = N3.frac (44217361535000000) (251491333163835089) := rfl
  have hInt10 : (251491333163835089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (251491333163835089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (63247890656523098876409210387637921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (44217361535000000 : Int) * (44217361535000000 : Int) * (63247890656523098876409210387637921 : Int) = (1955175061116897556225000000000000 : Int) * 251491333163835089 * 251491333163835089 := rfl
  have hBridge14 : (q11EdgeS002G020082Y * q11EdgeS002G020082Y) = N3.frac (1955175061116897556225000000000000) (63247890656523098876409210387637921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G020082Y ^ 2) = (q11EdgeS002G020082Y * q11EdgeS002G020082Y) := pow_two q11EdgeS002G020082Y
  have hBridge16 : (q11EdgeS002G020082Y ^ 2) = N3.frac (1955175061116897556225000000000000) (63247890656523098876409210387637921) := hBridge15.trans hBridge14
  have hInt17 : (1581197266413077471910230259690948025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (63247890656523098876409210387637921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1581197266413077471910230259690948025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((37828916854248426713638531369108361364556921 : Int) * 63247890656523098876409210387637921 + (1955175061116897556225000000000000 : Int) * 1581197266413077471910230259690948025000000) * (1581197266413077471910230259690948025000000 : Int) = (37877796230776349152544156369108361364556921 : Int) * 1581197266413077471910230259690948025000000 * 63247890656523098876409210387637921 := rfl
  have hBridge21 : ((q11EdgeS002G020082F02U ^ 2) + (q11EdgeS002G020082Y ^ 2)) = N3.frac (37877796230776349152544156369108361364556921) (1581197266413077471910230259690948025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G020082F02LogArgument = N3.frac (37877796230776349152544156369108361364556921) (1581197266413077471910230259690948025000000) := rfl
  have hInt23 : (1581197266413077471910230259690948025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1581197266413077471910230259690948025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (37877796230776349152544156369108361364556921 : Int) * 1581197266413077471910230259690948025000000 = (37877796230776349152544156369108361364556921 : Int) * 1581197266413077471910230259690948025000000 := rfl
  have hBridge26 : ((q11EdgeS002G020082F02U ^ 2) + (q11EdgeS002G020082Y ^ 2)) = q11EdgeS002G020082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G020082F02AtanArgument_exact : q11EdgeS002G020082F02U / q11EdgeS002G020082Y = q11EdgeS002G020082F02AtanArgument := by
  have hBridge1 : q11EdgeS002G020082F02U = N3.frac (6150521673341898460661) (1257456665819175445000) := rfl
  have hBridge2 : q11EdgeS002G020082Y = N3.frac (44217361535000000) (251491333163835089) := rfl
  have hInt3 : (1257456665819175445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (251491333163835089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (221086807675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (44217361535000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (6150521673341898460661 : Int) * 251491333163835089 * (221086807675000000000 : Int) = (6150521673341898460661 : Int) * 1257456665819175445000 * (44217361535000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G020082F02U / q11EdgeS002G020082Y) = N3.frac (6150521673341898460661) (221086807675000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G020082F02AtanArgument = N3.frac (6150521673341898460661) (221086807675000000000) := rfl
  have hInt10 : (221086807675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (221086807675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6150521673341898460661 : Int) * 221086807675000000000 = (6150521673341898460661 : Int) * 221086807675000000000 := rfl
  have hBridge13 : (q11EdgeS002G020082F02U / q11EdgeS002G020082Y) = q11EdgeS002G020082F02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G020082F02LogK : Int := 5
def q11EdgeS002G020082F02LogDown : Rat := ((823092220111 : Rat) / 1099511627776)
def q11EdgeS002G020082F02LogUp : Rat := ((51443263757 : Rat) / 68719476736)
def q11EdgeS002G020082F02LogY : Rat := ((-276419407665 : Rat) / 1922603847887)
theorem q11EdgeS002G020082F02LogK_exact : logRed q11EdgeS002G020082F02LogArgument = q11EdgeS002G020082F02LogK := by
  have hBridge1 : q11EdgeS002G020082F02LogArgument = N3.frac (37877796230776349152544156369108361364556921) (1581197266413077471910230259690948025000000) := rfl
  have hInt2 : (1581197266413077471910230259690948025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (194988599051177860023007309243022617201481 : Int) * 37877796230776349152544156369108361364556921 + (-4670978491469001547378726618812724841550342 : Int) * 1581197266413077471910230259690948025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G020082F02LogArgument.num = (37877796230776349152544156369108361364556921 : Int) ∧ q11EdgeS002G020082F02LogArgument.den = (1581197266413077471910230259690948025000000 : Nat) := N3.canonical hInt2 (194988599051177860023007309243022617201481) (-4670978491469001547378726618812724841550342) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 37877796230776349152544156369108361364556921 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (37877796230776349152544156369108361364556921 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 37877796230776349152544156369108361364556921 = 144 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1581197266413077471910230259690948025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1581197266413077471910230259690948025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1581197266413077471910230259690948025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (1581197266413077471910230259690948025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25299156262609239550563684155055168400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (37877796230776349152544156369108361364556921 : Int) * 1 * (25299156262609239550563684155055168400000000 : Int) = (37877796230776349152544156369108361364556921 : Int) * 1581197266413077471910230259690948025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS002G020082F02LogArgument / pow2z (4 : Int)) = N3.frac (37877796230776349152544156369108361364556921) (25299156262609239550563684155055168400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (25299156262609239550563684155055168400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25299156262609239550563684155055168399999999 rfl
  have hInt41 : (4 : Int) * 25299156262609239550563684155055168400000000 < (37877796230776349152544156369108361364556921 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12436763641892089255377732487104410493670762 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G020082F02LogArgument / pow2z (4 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (144 : Int) - 140 = 4 := rfl
  have he : (Nat.log2 q11EdgeS002G020082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G020082F02LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 37877796230776349152544156369108361364556921 : Int) - (Nat.log2 1581197266413077471910230259690948025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS002G020082F02LogArgument (4) he hBridge42
theorem q11EdgeS002G020082F02LogDown_exact : rdn (q11EdgeS002G020082F02LogArgument / pow2z q11EdgeS002G020082F02LogK) = q11EdgeS002G020082F02LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G020082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS002G020082F02LogK]
  have hBridge8 : pow2z q11EdgeS002G020082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G020082F02LogArgument = N3.frac (37877796230776349152544156369108361364556921) (1581197266413077471910230259690948025000000) := rfl
  have hInt10 : (1581197266413077471910230259690948025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50598312525218479101127368310110336800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (37877796230776349152544156369108361364556921 : Int) * 1 * (50598312525218479101127368310110336800000000 : Int) = (37877796230776349152544156369108361364556921 : Int) * 1581197266413077471910230259690948025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS002G020082F02LogArgument / pow2z q11EdgeS002G020082F02LogK) = N3.frac (37877796230776349152544156369108361364556921) (50598312525218479101127368310110336800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50598312525218479101127368310110336800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (823092220111 : Int) * 50598312525218479101127368310110336800000000 ≤ (37877796230776349152544156369108361364556921 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16244366246562235763508841594065376916637696 rfl
  have hInt18 : (37877796230776349152544156369108361364556921 : Int) * 1099511627776 < ((823092220111 : Int)+1) * 50598312525218479101127368310110336800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34353946278656243337618526716044959883362303 rfl
  have hBridge19 : (rdn (q11EdgeS002G020082F02LogArgument / pow2z q11EdgeS002G020082F02LogK)) = N3.frac (823092220111) 1099511627776 := root129_rdn_cert (823092220111 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G020082F02LogDown = N3.frac (823092220111) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (823092220111 : Int) * 1099511627776 = (823092220111 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G020082F02LogArgument / pow2z q11EdgeS002G020082F02LogK)) = q11EdgeS002G020082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G020082F02LogUp_exact : rup (q11EdgeS002G020082F02LogArgument / pow2z q11EdgeS002G020082F02LogK) = q11EdgeS002G020082F02LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G020082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS002G020082F02LogK]
  have hBridge8 : pow2z q11EdgeS002G020082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G020082F02LogArgument = N3.frac (37877796230776349152544156369108361364556921) (1581197266413077471910230259690948025000000) := rfl
  have hInt10 : (1581197266413077471910230259690948025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50598312525218479101127368310110336800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (37877796230776349152544156369108361364556921 : Int) * 1 * (50598312525218479101127368310110336800000000 : Int) = (37877796230776349152544156369108361364556921 : Int) * 1581197266413077471910230259690948025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS002G020082F02LogArgument / pow2z q11EdgeS002G020082F02LogK) = N3.frac (37877796230776349152544156369108361364556921) (50598312525218479101127368310110336800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50598312525218479101127368310110336800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((823092220112 : Int)-1) * 50598312525218479101127368310110336800000000 < (37877796230776349152544156369108361364556921 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16244366246562235763508841594065376916637695 rfl
  have hInt18 : (37877796230776349152544156369108361364556921 : Int) * 1099511627776 ≤ (823092220112 : Int) * 50598312525218479101127368310110336800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34353946278656243337618526716044959883362304 rfl
  have hBridge19 : (rup (q11EdgeS002G020082F02LogArgument / pow2z q11EdgeS002G020082F02LogK)) = N3.frac (823092220112) 1099511627776 := root129_rup_cert (823092220112 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G020082F02LogUp = N3.frac (51443263757) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (823092220112 : Int) * 68719476736 = (51443263757 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G020082F02LogArgument / pow2z q11EdgeS002G020082F02LogK)) = q11EdgeS002G020082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G020082F02LogY_exact : logCoordinate q11EdgeS002G020082F02LogDown = q11EdgeS002G020082F02LogY := by
  have hBridge1 : q11EdgeS002G020082F02LogDown = N3.frac (823092220111) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((823092220111 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-276419407665 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G020082F02LogDown - (1 : Rat)) = N3.frac (-276419407665) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((823092220111 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1922603847887 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G020082F02LogDown + (1 : Rat)) = N3.frac (1922603847887) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1922603847887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1922603847887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-276419407665 : Int) * 1099511627776 * (1922603847887 : Int) = (-276419407665 : Int) * 1099511627776 * (1922603847887 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G020082F02LogDown - (1 : Rat)) / (q11EdgeS002G020082F02LogDown + (1 : Rat))) = N3.frac (-276419407665) (1922603847887) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G020082F02LogDown = ((q11EdgeS002G020082F02LogDown - (1 : Rat)) / (q11EdgeS002G020082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G020082F02LogDown = N3.frac (-276419407665) (1922603847887) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G020082F02LogY = N3.frac (-276419407665) (1922603847887) := rfl
  have hInt23 : (1922603847887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1922603847887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-276419407665 : Int) * 1922603847887 = (-276419407665 : Int) * 1922603847887 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G020082F02LogDown = q11EdgeS002G020082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G020082F02LogH0 : Rat := ((53506722742356969866641830124120050027273066479583618040363619168063974099931877758843787638413290137418005921664759993061148 : Rat) / 53135992491287623685859473270453426027834613111833823526237099079011740503035252422125871495843284321016219660596343510163373)
def q11EdgeS002G020082F02LogH1 : Rat := ((14556005668102788012242816872349016820749005146221073106582485369480699581382760261087664460845541997 : Rat) / 43125131986396274192471835540079129466950340681298722772434787995138012190134752719497024222913890151)
def q11EdgeS002G020082F02LogH2 : Rat := ((3947283211117336236666763852531515023350552725566045366580121598943238172768 : Rat) / 19444625025631010853072656880288531827219250528318426650676590365669262914465)
def q11EdgeS002G020082F02LogH3 : Rat := ((152754799432928412082084644173153027148522522455671 : Rat) / 1052082880599640640437887783706389542105379428598797)
def q11EdgeS002G020082F02LogH4 : Rat := ((41348130315413710124782484 : Rat) / 365944150035079964802112131)
def q11EdgeS002G020082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G020082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G020082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G020082F02LogP1 : Rat := ((76407688933869460752225 : Rat) / 3696405555909898634364769)
def q11EdgeS002G020082F02LogP2 : Rat := ((5838134928214957651880675937251509662842450625 : Rat) / 13663414033761566758933607580602461585784148423361)
def q11EdgeS002G020082F02LogP3 : Rat := ((446078397549006798408943612903792269489453830432883286377074921390625 : Rat) / 50505519547093534683305602286463719031738313060567341949809325625114968609)
def q11EdgeS002G020082F02LogP4 : Rat := ((34083819440043468735017084947136403630043235442966515323906879435599344438600600555562890625 : Rat) / 186688883057992528971739547792550344012772037581379752261622458853411308182401526924229542090536321)
def q11EdgeS002G020082F02LogP5 : Rat := ((2604265873453014146392537703694281301561039488926924577701569029673020381203246794535738878078678416916107900390625 : Rat) / 690077824562176930985187964551343195166683287166673032808274014013139487052405875612024305140821874298911943644108357274849)
def q11EdgeS002G020082F02LogP6 : Rat := ((198985936759889754454135899314262792722654976563943764562169207926667034659649028972944831556139436724047322909216375529246023183837890625 : Rat) / 2550807504721847120761035850444183589442620878397339840602542734213702507683057435864929336503122901487565333765741214326875492589681829031055394881)
theorem q11EdgeS002G020082F02LogH6_exact : hsum (q11EdgeS002G020082F02LogY ^ 2) 6 0 = q11EdgeS002G020082F02LogH6 := by
  have hBridge1 : q11EdgeS002G020082F02LogY = N3.frac (-276419407665) (1922603847887) := rfl
  have hInt2 : (1922603847887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1922603847887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3696405555909898634364769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-276419407665 : Int) * (-276419407665 : Int) * (3696405555909898634364769 : Int) = (76407688933869460752225 : Int) * 1922603847887 * 1922603847887 := rfl
  have hBridge6 : (q11EdgeS002G020082F02LogY * q11EdgeS002G020082F02LogY) = N3.frac (76407688933869460752225) (3696405555909898634364769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082F02LogY ^ 2) = (q11EdgeS002G020082F02LogY * q11EdgeS002G020082F02LogY) := pow_two q11EdgeS002G020082F02LogY
  have hBridge8 : (q11EdgeS002G020082F02LogY ^ 2) = N3.frac (76407688933869460752225) (3696405555909898634364769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G020082F02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G020082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G020082F02LogH5_exact : hsum (q11EdgeS002G020082F02LogY ^ 2) 5 1 = q11EdgeS002G020082F02LogH5 := by
  have hBridge1 : q11EdgeS002G020082F02LogY = N3.frac (-276419407665) (1922603847887) := rfl
  have hInt2 : (1922603847887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1922603847887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3696405555909898634364769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-276419407665 : Int) * (-276419407665 : Int) * (3696405555909898634364769 : Int) = (76407688933869460752225 : Int) * 1922603847887 * 1922603847887 := rfl
  have hBridge6 : (q11EdgeS002G020082F02LogY * q11EdgeS002G020082F02LogY) = N3.frac (76407688933869460752225) (3696405555909898634364769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082F02LogY ^ 2) = (q11EdgeS002G020082F02LogY * q11EdgeS002G020082F02LogY) := pow_two q11EdgeS002G020082F02LogY
  have hBridge8 : (q11EdgeS002G020082F02LogY ^ 2) = N3.frac (76407688933869460752225) (3696405555909898634364769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G020082F02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G020082F02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3696405555909898634364769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (76407688933869460752225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3696405555909898634364769 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G020082F02LogY ^ 2) * q11EdgeS002G020082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G020082F02LogY ^ 2) * q11EdgeS002G020082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G020082F02LogY ^ 2) * q11EdgeS002G020082F02LogH6)) = q11EdgeS002G020082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G020082F02LogY ^ 2) 5 0 q11EdgeS002G020082F02LogH6 q11EdgeS002G020082F02LogH5 q11EdgeS002G020082F02LogH6_exact hBridge32
theorem q11EdgeS002G020082F02LogH4_exact : hsum (q11EdgeS002G020082F02LogY ^ 2) 4 2 = q11EdgeS002G020082F02LogH4 := by
  have hBridge1 : q11EdgeS002G020082F02LogY = N3.frac (-276419407665) (1922603847887) := rfl
  have hInt2 : (1922603847887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1922603847887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3696405555909898634364769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-276419407665 : Int) * (-276419407665 : Int) * (3696405555909898634364769 : Int) = (76407688933869460752225 : Int) * 1922603847887 * 1922603847887 := rfl
  have hBridge6 : (q11EdgeS002G020082F02LogY * q11EdgeS002G020082F02LogY) = N3.frac (76407688933869460752225) (3696405555909898634364769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082F02LogY ^ 2) = (q11EdgeS002G020082F02LogY * q11EdgeS002G020082F02LogY) := pow_two q11EdgeS002G020082F02LogY
  have hBridge8 : (q11EdgeS002G020082F02LogY ^ 2) = N3.frac (76407688933869460752225) (3696405555909898634364769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G020082F02LogH4 = N3.frac (41348130315413710124782484) (365944150035079964802112131) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G020082F02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3696405555909898634364769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (40660461115008884978012459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (76407688933869460752225 : Int) * (1 : Int) * (40660461115008884978012459 : Int) = (76407688933869460752225 : Int) * 3696405555909898634364769 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G020082F02LogY ^ 2) * q11EdgeS002G020082F02LogH5) = N3.frac (76407688933869460752225) (40660461115008884978012459) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40660461115008884978012459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (365944150035079964802112131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 40660461115008884978012459 + (76407688933869460752225 : Int) * 9) * (365944150035079964802112131 : Int) = (41348130315413710124782484 : Int) * 9 * 40660461115008884978012459 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G020082F02LogY ^ 2) * q11EdgeS002G020082F02LogH5)) = N3.frac (41348130315413710124782484) (365944150035079964802112131) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (365944150035079964802112131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (365944150035079964802112131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (41348130315413710124782484 : Int) * 365944150035079964802112131 = (41348130315413710124782484 : Int) * 365944150035079964802112131 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G020082F02LogY ^ 2) * q11EdgeS002G020082F02LogH5)) = q11EdgeS002G020082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G020082F02LogY ^ 2) 4 1 q11EdgeS002G020082F02LogH5 q11EdgeS002G020082F02LogH4 q11EdgeS002G020082F02LogH5_exact hBridge32
theorem q11EdgeS002G020082F02LogH3_exact : hsum (q11EdgeS002G020082F02LogY ^ 2) 3 3 = q11EdgeS002G020082F02LogH3 := by
  have hBridge1 : q11EdgeS002G020082F02LogY = N3.frac (-276419407665) (1922603847887) := rfl
  have hInt2 : (1922603847887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1922603847887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3696405555909898634364769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-276419407665 : Int) * (-276419407665 : Int) * (3696405555909898634364769 : Int) = (76407688933869460752225 : Int) * 1922603847887 * 1922603847887 := rfl
  have hBridge6 : (q11EdgeS002G020082F02LogY * q11EdgeS002G020082F02LogY) = N3.frac (76407688933869460752225) (3696405555909898634364769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082F02LogY ^ 2) = (q11EdgeS002G020082F02LogY * q11EdgeS002G020082F02LogY) := pow_two q11EdgeS002G020082F02LogY
  have hBridge8 : (q11EdgeS002G020082F02LogY ^ 2) = N3.frac (76407688933869460752225) (3696405555909898634364769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G020082F02LogH3 = N3.frac (152754799432928412082084644173153027148522522455671) (1052082880599640640437887783706389542105379428598797) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G020082F02LogH4 = N3.frac (41348130315413710124782484) (365944150035079964802112131) := rfl
  have hInt19 : (3696405555909898634364769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (365944150035079964802112131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (150297554371377234348269683386627077443625632656971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (76407688933869460752225 : Int) * (41348130315413710124782484 : Int) * (150297554371377234348269683386627077443625632656971 : Int) = (351035008793025390544994398075135672128127114100 : Int) * 3696405555909898634364769 * 365944150035079964802112131 := rfl
  have hBridge23 : ((q11EdgeS002G020082F02LogY ^ 2) * q11EdgeS002G020082F02LogH4) = N3.frac (351035008793025390544994398075135672128127114100) (150297554371377234348269683386627077443625632656971) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (150297554371377234348269683386627077443625632656971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1052082880599640640437887783706389542105379428598797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 150297554371377234348269683386627077443625632656971 + (351035008793025390544994398075135672128127114100 : Int) * 7) * (1052082880599640640437887783706389542105379428598797 : Int) = (152754799432928412082084644173153027148522522455671 : Int) * 7 * 150297554371377234348269683386627077443625632656971 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G020082F02LogY ^ 2) * q11EdgeS002G020082F02LogH4)) = N3.frac (152754799432928412082084644173153027148522522455671) (1052082880599640640437887783706389542105379428598797) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1052082880599640640437887783706389542105379428598797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1052082880599640640437887783706389542105379428598797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (152754799432928412082084644173153027148522522455671 : Int) * 1052082880599640640437887783706389542105379428598797 = (152754799432928412082084644173153027148522522455671 : Int) * 1052082880599640640437887783706389542105379428598797 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G020082F02LogY ^ 2) * q11EdgeS002G020082F02LogH4)) = q11EdgeS002G020082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G020082F02LogY ^ 2) 3 2 q11EdgeS002G020082F02LogH4 q11EdgeS002G020082F02LogH3 q11EdgeS002G020082F02LogH4_exact hBridge32
theorem q11EdgeS002G020082F02LogH2_exact : hsum (q11EdgeS002G020082F02LogY ^ 2) 2 4 = q11EdgeS002G020082F02LogH2 := by
  have hBridge1 : q11EdgeS002G020082F02LogY = N3.frac (-276419407665) (1922603847887) := rfl
  have hInt2 : (1922603847887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1922603847887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3696405555909898634364769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-276419407665 : Int) * (-276419407665 : Int) * (3696405555909898634364769 : Int) = (76407688933869460752225 : Int) * 1922603847887 * 1922603847887 := rfl
  have hBridge6 : (q11EdgeS002G020082F02LogY * q11EdgeS002G020082F02LogY) = N3.frac (76407688933869460752225) (3696405555909898634364769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082F02LogY ^ 2) = (q11EdgeS002G020082F02LogY * q11EdgeS002G020082F02LogY) := pow_two q11EdgeS002G020082F02LogY
  have hBridge8 : (q11EdgeS002G020082F02LogY ^ 2) = N3.frac (76407688933869460752225) (3696405555909898634364769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G020082F02LogH2 = N3.frac (3947283211117336236666763852531515023350552725566045366580121598943238172768) (19444625025631010853072656880288531827219250528318426650676590365669262914465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G020082F02LogH3 = N3.frac (152754799432928412082084644173153027148522522455671) (1052082880599640640437887783706389542105379428598797) := rfl
  have hInt19 : (3696405555909898634364769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1052082880599640640437887783706389542105379428598797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3888925005126202170614531376057706365443850105663685330135318073133852582893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (76407688933869460752225 : Int) * (152754799432928412082084644173153027148522522455671 : Int) * (3888925005126202170614531376057706365443850105663685330135318073133852582893 : Int) = (11671641198226813210446495294761731581340523980472007288960705161877117975 : Int) * 3696405555909898634364769 * 1052082880599640640437887783706389542105379428598797 := rfl
  have hBridge23 : ((q11EdgeS002G020082F02LogY ^ 2) * q11EdgeS002G020082F02LogH3) = N3.frac (11671641198226813210446495294761731581340523980472007288960705161877117975) (3888925005126202170614531376057706365443850105663685330135318073133852582893) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3888925005126202170614531376057706365443850105663685330135318073133852582893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (19444625025631010853072656880288531827219250528318426650676590365669262914465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3888925005126202170614531376057706365443850105663685330135318073133852582893 + (11671641198226813210446495294761731581340523980472007288960705161877117975 : Int) * 5) * (19444625025631010853072656880288531827219250528318426650676590365669262914465 : Int) = (3947283211117336236666763852531515023350552725566045366580121598943238172768 : Int) * 5 * 3888925005126202170614531376057706365443850105663685330135318073133852582893 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G020082F02LogY ^ 2) * q11EdgeS002G020082F02LogH3)) = N3.frac (3947283211117336236666763852531515023350552725566045366580121598943238172768) (19444625025631010853072656880288531827219250528318426650676590365669262914465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (19444625025631010853072656880288531827219250528318426650676590365669262914465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19444625025631010853072656880288531827219250528318426650676590365669262914465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3947283211117336236666763852531515023350552725566045366580121598943238172768 : Int) * 19444625025631010853072656880288531827219250528318426650676590365669262914465 = (3947283211117336236666763852531515023350552725566045366580121598943238172768 : Int) * 19444625025631010853072656880288531827219250528318426650676590365669262914465 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G020082F02LogY ^ 2) * q11EdgeS002G020082F02LogH3)) = q11EdgeS002G020082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G020082F02LogY ^ 2) 2 3 q11EdgeS002G020082F02LogH3 q11EdgeS002G020082F02LogH2 q11EdgeS002G020082F02LogH3_exact hBridge32
theorem q11EdgeS002G020082F02LogH1_exact : hsum (q11EdgeS002G020082F02LogY ^ 2) 1 5 = q11EdgeS002G020082F02LogH1 := by
  have hBridge1 : q11EdgeS002G020082F02LogY = N3.frac (-276419407665) (1922603847887) := rfl
  have hInt2 : (1922603847887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1922603847887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3696405555909898634364769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-276419407665 : Int) * (-276419407665 : Int) * (3696405555909898634364769 : Int) = (76407688933869460752225 : Int) * 1922603847887 * 1922603847887 := rfl
  have hBridge6 : (q11EdgeS002G020082F02LogY * q11EdgeS002G020082F02LogY) = N3.frac (76407688933869460752225) (3696405555909898634364769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082F02LogY ^ 2) = (q11EdgeS002G020082F02LogY * q11EdgeS002G020082F02LogY) := pow_two q11EdgeS002G020082F02LogY
  have hBridge8 : (q11EdgeS002G020082F02LogY ^ 2) = N3.frac (76407688933869460752225) (3696405555909898634364769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G020082F02LogH1 = N3.frac (14556005668102788012242816872349016820749005146221073106582485369480699581382760261087664460845541997) (43125131986396274192471835540079129466950340681298722772434787995138012190134752719497024222913890151) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G020082F02LogH2 = N3.frac (3947283211117336236666763852531515023350552725566045366580121598943238172768) (19444625025631010853072656880288531827219250528318426650676590365669262914465) := rfl
  have hInt19 : (3696405555909898634364769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (19444625025631010853072656880288531827219250528318426650676590365669262914465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14375043995465424730823945180026376488983446893766240924144929331712670730044917573165674740971296717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (76407688933869460752225 : Int) * (3947283211117336236666763852531515023350552725566045366580121598943238172768 : Int) * (14375043995465424730823945180026376488983446893766240924144929331712670730044917573165674740971296717 : Int) = (60320557545787760472957230774213443921852750818277394145852012589342950445947562640663239958081760 : Int) * 3696405555909898634364769 * 19444625025631010853072656880288531827219250528318426650676590365669262914465 := rfl
  have hBridge23 : ((q11EdgeS002G020082F02LogY ^ 2) * q11EdgeS002G020082F02LogH2) = N3.frac (60320557545787760472957230774213443921852750818277394145852012589342950445947562640663239958081760) (14375043995465424730823945180026376488983446893766240924144929331712670730044917573165674740971296717) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14375043995465424730823945180026376488983446893766240924144929331712670730044917573165674740971296717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (43125131986396274192471835540079129466950340681298722772434787995138012190134752719497024222913890151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 14375043995465424730823945180026376488983446893766240924144929331712670730044917573165674740971296717 + (60320557545787760472957230774213443921852750818277394145852012589342950445947562640663239958081760 : Int) * 3) * (43125131986396274192471835540079129466950340681298722772434787995138012190134752719497024222913890151 : Int) = (14556005668102788012242816872349016820749005146221073106582485369480699581382760261087664460845541997 : Int) * 3 * 14375043995465424730823945180026376488983446893766240924144929331712670730044917573165674740971296717 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G020082F02LogY ^ 2) * q11EdgeS002G020082F02LogH2)) = N3.frac (14556005668102788012242816872349016820749005146221073106582485369480699581382760261087664460845541997) (43125131986396274192471835540079129466950340681298722772434787995138012190134752719497024222913890151) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (43125131986396274192471835540079129466950340681298722772434787995138012190134752719497024222913890151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (43125131986396274192471835540079129466950340681298722772434787995138012190134752719497024222913890151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (14556005668102788012242816872349016820749005146221073106582485369480699581382760261087664460845541997 : Int) * 43125131986396274192471835540079129466950340681298722772434787995138012190134752719497024222913890151 = (14556005668102788012242816872349016820749005146221073106582485369480699581382760261087664460845541997 : Int) * 43125131986396274192471835540079129466950340681298722772434787995138012190134752719497024222913890151 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G020082F02LogY ^ 2) * q11EdgeS002G020082F02LogH2)) = q11EdgeS002G020082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G020082F02LogY ^ 2) 1 4 q11EdgeS002G020082F02LogH2 q11EdgeS002G020082F02LogH1 q11EdgeS002G020082F02LogH2_exact hBridge32
theorem q11EdgeS002G020082F02LogH0_exact : hsum (q11EdgeS002G020082F02LogY ^ 2) 0 6 = q11EdgeS002G020082F02LogH0 := by
  have hBridge1 : q11EdgeS002G020082F02LogY = N3.frac (-276419407665) (1922603847887) := rfl
  have hInt2 : (1922603847887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1922603847887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3696405555909898634364769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-276419407665 : Int) * (-276419407665 : Int) * (3696405555909898634364769 : Int) = (76407688933869460752225 : Int) * 1922603847887 * 1922603847887 := rfl
  have hBridge6 : (q11EdgeS002G020082F02LogY * q11EdgeS002G020082F02LogY) = N3.frac (76407688933869460752225) (3696405555909898634364769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082F02LogY ^ 2) = (q11EdgeS002G020082F02LogY * q11EdgeS002G020082F02LogY) := pow_two q11EdgeS002G020082F02LogY
  have hBridge8 : (q11EdgeS002G020082F02LogY ^ 2) = N3.frac (76407688933869460752225) (3696405555909898634364769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G020082F02LogH0 = N3.frac (53506722742356969866641830124120050027273066479583618040363619168063974099931877758843787638413290137418005921664759993061148) (53135992491287623685859473270453426027834613111833823526237099079011740503035252422125871495843284321016219660596343510163373) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G020082F02LogH1 = N3.frac (14556005668102788012242816872349016820749005146221073106582485369480699581382760261087664460845541997) (43125131986396274192471835540079129466950340681298722772434787995138012190134752719497024222913890151) := rfl
  have hInt19 : (3696405555909898634364769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (43125131986396274192471835540079129466950340681298722772434787995138012190134752719497024222913890151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (53135992491287623685859473270453426027834613111833823526237099079011740503035252422125871495843284321016219660596343510163373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (76407688933869460752225 : Int) * (14556005668102788012242816872349016820749005146221073106582485369480699581382760261087664460845541997 : Int) * (53135992491287623685859473270453426027834613111833823526237099079011740503035252422125871495843284321016219660596343510163373 : Int) = (370730251069346180782356853666623999438453367749794514126520089052233596896625336717916142570005816401786261068416482897775 : Int) * 3696405555909898634364769 * 43125131986396274192471835540079129466950340681298722772434787995138012190134752719497024222913890151 := rfl
  have hBridge23 : ((q11EdgeS002G020082F02LogY ^ 2) * q11EdgeS002G020082F02LogH1) = N3.frac (370730251069346180782356853666623999438453367749794514126520089052233596896625336717916142570005816401786261068416482897775) (53135992491287623685859473270453426027834613111833823526237099079011740503035252422125871495843284321016219660596343510163373) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (53135992491287623685859473270453426027834613111833823526237099079011740503035252422125871495843284321016219660596343510163373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (53135992491287623685859473270453426027834613111833823526237099079011740503035252422125871495843284321016219660596343510163373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 53135992491287623685859473270453426027834613111833823526237099079011740503035252422125871495843284321016219660596343510163373 + (370730251069346180782356853666623999438453367749794514126520089052233596896625336717916142570005816401786261068416482897775 : Int) * 1) * (53135992491287623685859473270453426027834613111833823526237099079011740503035252422125871495843284321016219660596343510163373 : Int) = (53506722742356969866641830124120050027273066479583618040363619168063974099931877758843787638413290137418005921664759993061148 : Int) * 1 * 53135992491287623685859473270453426027834613111833823526237099079011740503035252422125871495843284321016219660596343510163373 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G020082F02LogY ^ 2) * q11EdgeS002G020082F02LogH1)) = N3.frac (53506722742356969866641830124120050027273066479583618040363619168063974099931877758843787638413290137418005921664759993061148) (53135992491287623685859473270453426027834613111833823526237099079011740503035252422125871495843284321016219660596343510163373) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (53135992491287623685859473270453426027834613111833823526237099079011740503035252422125871495843284321016219660596343510163373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (53135992491287623685859473270453426027834613111833823526237099079011740503035252422125871495843284321016219660596343510163373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (53506722742356969866641830124120050027273066479583618040363619168063974099931877758843787638413290137418005921664759993061148 : Int) * 53135992491287623685859473270453426027834613111833823526237099079011740503035252422125871495843284321016219660596343510163373 = (53506722742356969866641830124120050027273066479583618040363619168063974099931877758843787638413290137418005921664759993061148 : Int) * 53135992491287623685859473270453426027834613111833823526237099079011740503035252422125871495843284321016219660596343510163373 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G020082F02LogY ^ 2) * q11EdgeS002G020082F02LogH1)) = q11EdgeS002G020082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G020082F02LogY ^ 2) 0 5 q11EdgeS002G020082F02LogH1 q11EdgeS002G020082F02LogH0 q11EdgeS002G020082F02LogH1_exact hBridge32
theorem q11EdgeS002G020082F02LogP0_exact : (q11EdgeS002G020082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G020082F02LogP0 := by
  have hBridge1 : q11EdgeS002G020082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G020082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G020082F02LogP1_exact : (q11EdgeS002G020082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G020082F02LogP1 := by
  have hBridge1 : q11EdgeS002G020082F02LogP1 = N3.frac (76407688933869460752225) (3696405555909898634364769) := rfl
  have hBridge2 : q11EdgeS002G020082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G020082F02LogY = N3.frac (-276419407665) (1922603847887) := rfl
  have hInt4 : (1922603847887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1922603847887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3696405555909898634364769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-276419407665 : Int) * (-276419407665 : Int) * (3696405555909898634364769 : Int) = (76407688933869460752225 : Int) * 1922603847887 * 1922603847887 := rfl
  have hBridge8 : (q11EdgeS002G020082F02LogY * q11EdgeS002G020082F02LogY) = N3.frac (76407688933869460752225) (3696405555909898634364769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G020082F02LogY ^ 2) = (q11EdgeS002G020082F02LogY * q11EdgeS002G020082F02LogY) := pow_two q11EdgeS002G020082F02LogY
  have hBridge10 : (q11EdgeS002G020082F02LogY ^ 2) = N3.frac (76407688933869460752225) (3696405555909898634364769) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3696405555909898634364769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3696405555909898634364769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (76407688933869460752225 : Int) * (3696405555909898634364769 : Int) = (76407688933869460752225 : Int) * 1 * 3696405555909898634364769 := rfl
  have hBridge15 : (q11EdgeS002G020082F02LogP0 * (q11EdgeS002G020082F02LogY ^ 2)) = N3.frac (76407688933869460752225) (3696405555909898634364769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3696405555909898634364769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3696405555909898634364769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (76407688933869460752225 : Int) * 3696405555909898634364769 = (76407688933869460752225 : Int) * 3696405555909898634364769 := rfl
  have hBridge19 : (q11EdgeS002G020082F02LogP0 * (q11EdgeS002G020082F02LogY ^ 2)) = q11EdgeS002G020082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G020082F02LogY ^ 2) 0 q11EdgeS002G020082F02LogP0 q11EdgeS002G020082F02LogP1 q11EdgeS002G020082F02LogP0_exact hBridge19
theorem q11EdgeS002G020082F02LogP2_exact : (q11EdgeS002G020082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G020082F02LogP2 := by
  have hBridge1 : q11EdgeS002G020082F02LogP2 = N3.frac (5838134928214957651880675937251509662842450625) (13663414033761566758933607580602461585784148423361) := rfl
  have hBridge2 : q11EdgeS002G020082F02LogP1 = N3.frac (76407688933869460752225) (3696405555909898634364769) := rfl
  have hBridge3 : q11EdgeS002G020082F02LogY = N3.frac (-276419407665) (1922603847887) := rfl
  have hInt4 : (1922603847887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1922603847887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3696405555909898634364769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-276419407665 : Int) * (-276419407665 : Int) * (3696405555909898634364769 : Int) = (76407688933869460752225 : Int) * 1922603847887 * 1922603847887 := rfl
  have hBridge8 : (q11EdgeS002G020082F02LogY * q11EdgeS002G020082F02LogY) = N3.frac (76407688933869460752225) (3696405555909898634364769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G020082F02LogY ^ 2) = (q11EdgeS002G020082F02LogY * q11EdgeS002G020082F02LogY) := pow_two q11EdgeS002G020082F02LogY
  have hBridge10 : (q11EdgeS002G020082F02LogY ^ 2) = N3.frac (76407688933869460752225) (3696405555909898634364769) := hBridge9.trans hBridge8
  have hInt11 : (3696405555909898634364769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3696405555909898634364769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13663414033761566758933607580602461585784148423361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (76407688933869460752225 : Int) * (76407688933869460752225 : Int) * (13663414033761566758933607580602461585784148423361 : Int) = (5838134928214957651880675937251509662842450625 : Int) * 3696405555909898634364769 * 3696405555909898634364769 := rfl
  have hBridge15 : (q11EdgeS002G020082F02LogP1 * (q11EdgeS002G020082F02LogY ^ 2)) = N3.frac (5838134928214957651880675937251509662842450625) (13663414033761566758933607580602461585784148423361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13663414033761566758933607580602461585784148423361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13663414033761566758933607580602461585784148423361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5838134928214957651880675937251509662842450625 : Int) * 13663414033761566758933607580602461585784148423361 = (5838134928214957651880675937251509662842450625 : Int) * 13663414033761566758933607580602461585784148423361 := rfl
  have hBridge19 : (q11EdgeS002G020082F02LogP1 * (q11EdgeS002G020082F02LogY ^ 2)) = q11EdgeS002G020082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G020082F02LogY ^ 2) 1 q11EdgeS002G020082F02LogP1 q11EdgeS002G020082F02LogP2 q11EdgeS002G020082F02LogP1_exact hBridge19
theorem q11EdgeS002G020082F02LogP3_exact : (q11EdgeS002G020082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G020082F02LogP3 := by
  have hBridge1 : q11EdgeS002G020082F02LogP3 = N3.frac (446078397549006798408943612903792269489453830432883286377074921390625) (50505519547093534683305602286463719031738313060567341949809325625114968609) := rfl
  have hBridge2 : q11EdgeS002G020082F02LogP2 = N3.frac (5838134928214957651880675937251509662842450625) (13663414033761566758933607580602461585784148423361) := rfl
  have hBridge3 : q11EdgeS002G020082F02LogY = N3.frac (-276419407665) (1922603847887) := rfl
  have hInt4 : (1922603847887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1922603847887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3696405555909898634364769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-276419407665 : Int) * (-276419407665 : Int) * (3696405555909898634364769 : Int) = (76407688933869460752225 : Int) * 1922603847887 * 1922603847887 := rfl
  have hBridge8 : (q11EdgeS002G020082F02LogY * q11EdgeS002G020082F02LogY) = N3.frac (76407688933869460752225) (3696405555909898634364769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G020082F02LogY ^ 2) = (q11EdgeS002G020082F02LogY * q11EdgeS002G020082F02LogY) := pow_two q11EdgeS002G020082F02LogY
  have hBridge10 : (q11EdgeS002G020082F02LogY ^ 2) = N3.frac (76407688933869460752225) (3696405555909898634364769) := hBridge9.trans hBridge8
  have hInt11 : (13663414033761566758933607580602461585784148423361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3696405555909898634364769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (50505519547093534683305602286463719031738313060567341949809325625114968609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5838134928214957651880675937251509662842450625 : Int) * (76407688933869460752225 : Int) * (50505519547093534683305602286463719031738313060567341949809325625114968609 : Int) = (446078397549006798408943612903792269489453830432883286377074921390625 : Int) * 13663414033761566758933607580602461585784148423361 * 3696405555909898634364769 := rfl
  have hBridge15 : (q11EdgeS002G020082F02LogP2 * (q11EdgeS002G020082F02LogY ^ 2)) = N3.frac (446078397549006798408943612903792269489453830432883286377074921390625) (50505519547093534683305602286463719031738313060567341949809325625114968609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (50505519547093534683305602286463719031738313060567341949809325625114968609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (50505519547093534683305602286463719031738313060567341949809325625114968609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (446078397549006798408943612903792269489453830432883286377074921390625 : Int) * 50505519547093534683305602286463719031738313060567341949809325625114968609 = (446078397549006798408943612903792269489453830432883286377074921390625 : Int) * 50505519547093534683305602286463719031738313060567341949809325625114968609 := rfl
  have hBridge19 : (q11EdgeS002G020082F02LogP2 * (q11EdgeS002G020082F02LogY ^ 2)) = q11EdgeS002G020082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G020082F02LogY ^ 2) 2 q11EdgeS002G020082F02LogP2 q11EdgeS002G020082F02LogP3 q11EdgeS002G020082F02LogP2_exact hBridge19
theorem q11EdgeS002G020082F02LogP4_exact : (q11EdgeS002G020082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G020082F02LogP4 := by
  have hBridge1 : q11EdgeS002G020082F02LogP4 = N3.frac (34083819440043468735017084947136403630043235442966515323906879435599344438600600555562890625) (186688883057992528971739547792550344012772037581379752261622458853411308182401526924229542090536321) := rfl
  have hBridge2 : q11EdgeS002G020082F02LogP3 = N3.frac (446078397549006798408943612903792269489453830432883286377074921390625) (50505519547093534683305602286463719031738313060567341949809325625114968609) := rfl
  have hBridge3 : q11EdgeS002G020082F02LogY = N3.frac (-276419407665) (1922603847887) := rfl
  have hInt4 : (1922603847887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1922603847887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3696405555909898634364769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-276419407665 : Int) * (-276419407665 : Int) * (3696405555909898634364769 : Int) = (76407688933869460752225 : Int) * 1922603847887 * 1922603847887 := rfl
  have hBridge8 : (q11EdgeS002G020082F02LogY * q11EdgeS002G020082F02LogY) = N3.frac (76407688933869460752225) (3696405555909898634364769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G020082F02LogY ^ 2) = (q11EdgeS002G020082F02LogY * q11EdgeS002G020082F02LogY) := pow_two q11EdgeS002G020082F02LogY
  have hBridge10 : (q11EdgeS002G020082F02LogY ^ 2) = N3.frac (76407688933869460752225) (3696405555909898634364769) := hBridge9.trans hBridge8
  have hInt11 : (50505519547093534683305602286463719031738313060567341949809325625114968609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3696405555909898634364769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (186688883057992528971739547792550344012772037581379752261622458853411308182401526924229542090536321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (446078397549006798408943612903792269489453830432883286377074921390625 : Int) * (76407688933869460752225 : Int) * (186688883057992528971739547792550344012772037581379752261622458853411308182401526924229542090536321 : Int) = (34083819440043468735017084947136403630043235442966515323906879435599344438600600555562890625 : Int) * 50505519547093534683305602286463719031738313060567341949809325625114968609 * 3696405555909898634364769 := rfl
  have hBridge15 : (q11EdgeS002G020082F02LogP3 * (q11EdgeS002G020082F02LogY ^ 2)) = N3.frac (34083819440043468735017084947136403630043235442966515323906879435599344438600600555562890625) (186688883057992528971739547792550344012772037581379752261622458853411308182401526924229542090536321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (186688883057992528971739547792550344012772037581379752261622458853411308182401526924229542090536321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (186688883057992528971739547792550344012772037581379752261622458853411308182401526924229542090536321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (34083819440043468735017084947136403630043235442966515323906879435599344438600600555562890625 : Int) * 186688883057992528971739547792550344012772037581379752261622458853411308182401526924229542090536321 = (34083819440043468735017084947136403630043235442966515323906879435599344438600600555562890625 : Int) * 186688883057992528971739547792550344012772037581379752261622458853411308182401526924229542090536321 := rfl
  have hBridge19 : (q11EdgeS002G020082F02LogP3 * (q11EdgeS002G020082F02LogY ^ 2)) = q11EdgeS002G020082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G020082F02LogY ^ 2) 3 q11EdgeS002G020082F02LogP3 q11EdgeS002G020082F02LogP4 q11EdgeS002G020082F02LogP3_exact hBridge19
theorem q11EdgeS002G020082F02LogP5_exact : (q11EdgeS002G020082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G020082F02LogP5 := by
  have hBridge1 : q11EdgeS002G020082F02LogP5 = N3.frac (2604265873453014146392537703694281301561039488926924577701569029673020381203246794535738878078678416916107900390625) (690077824562176930985187964551343195166683287166673032808274014013139487052405875612024305140821874298911943644108357274849) := rfl
  have hBridge2 : q11EdgeS002G020082F02LogP4 = N3.frac (34083819440043468735017084947136403630043235442966515323906879435599344438600600555562890625) (186688883057992528971739547792550344012772037581379752261622458853411308182401526924229542090536321) := rfl
  have hBridge3 : q11EdgeS002G020082F02LogY = N3.frac (-276419407665) (1922603847887) := rfl
  have hInt4 : (1922603847887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1922603847887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3696405555909898634364769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-276419407665 : Int) * (-276419407665 : Int) * (3696405555909898634364769 : Int) = (76407688933869460752225 : Int) * 1922603847887 * 1922603847887 := rfl
  have hBridge8 : (q11EdgeS002G020082F02LogY * q11EdgeS002G020082F02LogY) = N3.frac (76407688933869460752225) (3696405555909898634364769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G020082F02LogY ^ 2) = (q11EdgeS002G020082F02LogY * q11EdgeS002G020082F02LogY) := pow_two q11EdgeS002G020082F02LogY
  have hBridge10 : (q11EdgeS002G020082F02LogY ^ 2) = N3.frac (76407688933869460752225) (3696405555909898634364769) := hBridge9.trans hBridge8
  have hInt11 : (186688883057992528971739547792550344012772037581379752261622458853411308182401526924229542090536321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3696405555909898634364769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (690077824562176930985187964551343195166683287166673032808274014013139487052405875612024305140821874298911943644108357274849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (34083819440043468735017084947136403630043235442966515323906879435599344438600600555562890625 : Int) * (76407688933869460752225 : Int) * (690077824562176930985187964551343195166683287166673032808274014013139487052405875612024305140821874298911943644108357274849 : Int) = (2604265873453014146392537703694281301561039488926924577701569029673020381203246794535738878078678416916107900390625 : Int) * 186688883057992528971739547792550344012772037581379752261622458853411308182401526924229542090536321 * 3696405555909898634364769 := rfl
  have hBridge15 : (q11EdgeS002G020082F02LogP4 * (q11EdgeS002G020082F02LogY ^ 2)) = N3.frac (2604265873453014146392537703694281301561039488926924577701569029673020381203246794535738878078678416916107900390625) (690077824562176930985187964551343195166683287166673032808274014013139487052405875612024305140821874298911943644108357274849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (690077824562176930985187964551343195166683287166673032808274014013139487052405875612024305140821874298911943644108357274849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (690077824562176930985187964551343195166683287166673032808274014013139487052405875612024305140821874298911943644108357274849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2604265873453014146392537703694281301561039488926924577701569029673020381203246794535738878078678416916107900390625 : Int) * 690077824562176930985187964551343195166683287166673032808274014013139487052405875612024305140821874298911943644108357274849 = (2604265873453014146392537703694281301561039488926924577701569029673020381203246794535738878078678416916107900390625 : Int) * 690077824562176930985187964551343195166683287166673032808274014013139487052405875612024305140821874298911943644108357274849 := rfl
  have hBridge19 : (q11EdgeS002G020082F02LogP4 * (q11EdgeS002G020082F02LogY ^ 2)) = q11EdgeS002G020082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G020082F02LogY ^ 2) 4 q11EdgeS002G020082F02LogP4 q11EdgeS002G020082F02LogP5 q11EdgeS002G020082F02LogP4_exact hBridge19
theorem q11EdgeS002G020082F02LogP6_exact : (q11EdgeS002G020082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G020082F02LogP6 := by
  have hBridge1 : q11EdgeS002G020082F02LogP6 = N3.frac (198985936759889754454135899314262792722654976563943764562169207926667034659649028972944831556139436724047322909216375529246023183837890625) (2550807504721847120761035850444183589442620878397339840602542734213702507683057435864929336503122901487565333765741214326875492589681829031055394881) := rfl
  have hBridge2 : q11EdgeS002G020082F02LogP5 = N3.frac (2604265873453014146392537703694281301561039488926924577701569029673020381203246794535738878078678416916107900390625) (690077824562176930985187964551343195166683287166673032808274014013139487052405875612024305140821874298911943644108357274849) := rfl
  have hBridge3 : q11EdgeS002G020082F02LogY = N3.frac (-276419407665) (1922603847887) := rfl
  have hInt4 : (1922603847887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1922603847887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3696405555909898634364769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-276419407665 : Int) * (-276419407665 : Int) * (3696405555909898634364769 : Int) = (76407688933869460752225 : Int) * 1922603847887 * 1922603847887 := rfl
  have hBridge8 : (q11EdgeS002G020082F02LogY * q11EdgeS002G020082F02LogY) = N3.frac (76407688933869460752225) (3696405555909898634364769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G020082F02LogY ^ 2) = (q11EdgeS002G020082F02LogY * q11EdgeS002G020082F02LogY) := pow_two q11EdgeS002G020082F02LogY
  have hBridge10 : (q11EdgeS002G020082F02LogY ^ 2) = N3.frac (76407688933869460752225) (3696405555909898634364769) := hBridge9.trans hBridge8
  have hInt11 : (690077824562176930985187964551343195166683287166673032808274014013139487052405875612024305140821874298911943644108357274849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3696405555909898634364769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2550807504721847120761035850444183589442620878397339840602542734213702507683057435864929336503122901487565333765741214326875492589681829031055394881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2604265873453014146392537703694281301561039488926924577701569029673020381203246794535738878078678416916107900390625 : Int) * (76407688933869460752225 : Int) * (2550807504721847120761035850444183589442620878397339840602542734213702507683057435864929336503122901487565333765741214326875492589681829031055394881 : Int) = (198985936759889754454135899314262792722654976563943764562169207926667034659649028972944831556139436724047322909216375529246023183837890625 : Int) * 690077824562176930985187964551343195166683287166673032808274014013139487052405875612024305140821874298911943644108357274849 * 3696405555909898634364769 := rfl
  have hBridge15 : (q11EdgeS002G020082F02LogP5 * (q11EdgeS002G020082F02LogY ^ 2)) = N3.frac (198985936759889754454135899314262792722654976563943764562169207926667034659649028972944831556139436724047322909216375529246023183837890625) (2550807504721847120761035850444183589442620878397339840602542734213702507683057435864929336503122901487565333765741214326875492589681829031055394881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2550807504721847120761035850444183589442620878397339840602542734213702507683057435864929336503122901487565333765741214326875492589681829031055394881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2550807504721847120761035850444183589442620878397339840602542734213702507683057435864929336503122901487565333765741214326875492589681829031055394881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (198985936759889754454135899314262792722654976563943764562169207926667034659649028972944831556139436724047322909216375529246023183837890625 : Int) * 2550807504721847120761035850444183589442620878397339840602542734213702507683057435864929336503122901487565333765741214326875492589681829031055394881 = (198985936759889754454135899314262792722654976563943764562169207926667034659649028972944831556139436724047322909216375529246023183837890625 : Int) * 2550807504721847120761035850444183589442620878397339840602542734213702507683057435864929336503122901487565333765741214326875492589681829031055394881 := rfl
  have hBridge19 : (q11EdgeS002G020082F02LogP5 * (q11EdgeS002G020082F02LogY ^ 2)) = q11EdgeS002G020082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G020082F02LogY ^ 2) 5 q11EdgeS002G020082F02LogP5 q11EdgeS002G020082F02LogP6 q11EdgeS002G020082F02LogP5_exact hBridge19
def q11EdgeS002G020082F02LogPositive : QI := ⟨((218265617651 : Rat) / 68719476736), ((873062470617 : Rat) / 274877906944)⟩
theorem q11EdgeS002G020082F02LogPositive_exact : logPos q11EdgeS002G020082F02LogArgument q11EdgeS002G020082F02LogK = q11EdgeS002G020082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G020082F02LogArgument q11EdgeS002G020082F02LogK q11EdgeS002G020082F02LogDown q11EdgeS002G020082F02LogUp q11EdgeS002G020082F02LogY q11EdgeS002G020082F02LogH0 q11EdgeS002G020082F02LogP6 q11EdgeS002G020082F02LogPositive
    q11EdgeS002G020082F02LogDown_exact q11EdgeS002G020082F02LogUp_exact q11EdgeS002G020082F02LogY_exact q11EdgeS002G020082F02LogH0_exact q11EdgeS002G020082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G020082F02LogDown = N3.frac (823092220111) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G020082F02LogUp = N3.frac (51443263757) (68719476736) := rfl
  have hBridge6 : q11EdgeS002G020082F02LogY = N3.frac (-276419407665) (1922603847887) := rfl
  have hBridge7 : q11EdgeS002G020082F02LogH0 = N3.frac (53506722742356969866641830124120050027273066479583618040363619168063974099931877758843787638413290137418005921664759993061148) (53135992491287623685859473270453426027834613111833823526237099079011740503035252422125871495843284321016219660596343510163373) := rfl
  have hBridge8 : q11EdgeS002G020082F02LogP6 = N3.frac (198985936759889754454135899314262792722654976563943764562169207926667034659649028972944831556139436724047322909216375529246023183837890625) (2550807504721847120761035850444183589442620878397339840602542734213702507683057435864929336503122901487565333765741214326875492589681829031055394881) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (823092220111 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 823092220110 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G020082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1922603847887 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1922603847886 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-276419407665 : Int) * 1 < (0 : Int) * 1922603847887 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 276419407664 rfl
  have hBridge16 : q11EdgeS002G020082F02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G020082F02LogY) = N3.frac (276419407665) (1922603847887) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-276419407665) (1922603847887))
  have hInt18 : (1922603847887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (53135992491287623685859473270453426027834613111833823526237099079011740503035252422125871495843284321016219660596343510163373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (102159463625044324621693865020524781106336945135257652166459153591200436132384705309587537354561590961513560061600951185722541221810842851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-276419407665 : Int) * (53506722742356969866641830124120050027273066479583618040363619168063974099931877758843787638413290137418005921664759993061148 : Int) * (102159463625044324621693865020524781106336945135257652166459153591200436132384705309587537354561590961513560061600951185722541221810842851 : Int) = (-14790296606537698016521388725620817657888988131494670514554919671651883805529071166950787494275250860248871649372035347986352040284899420 : Int) * 1922603847887 * 53135992491287623685859473270453426027834613111833823526237099079011740503035252422125871495843284321016219660596343510163373 := rfl
  have hBridge22 : (q11EdgeS002G020082F02LogY * q11EdgeS002G020082F02LogH0) = N3.frac (-14790296606537698016521388725620817657888988131494670514554919671651883805529071166950787494275250860248871649372035347986352040284899420) (102159463625044324621693865020524781106336945135257652166459153591200436132384705309587537354561590961513560061600951185722541221810842851) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (102159463625044324621693865020524781106336945135257652166459153591200436132384705309587537354561590961513560061600951185722541221810842851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (102159463625044324621693865020524781106336945135257652166459153591200436132384705309587537354561590961513560061600951185722541221810842851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-14790296606537698016521388725620817657888988131494670514554919671651883805529071166950787494275250860248871649372035347986352040284899420 : Int) * (102159463625044324621693865020524781106336945135257652166459153591200436132384705309587537354561590961513560061600951185722541221810842851 : Int) = (-29580593213075396033042777451241635315777976262989341029109839343303767611058142333901574988550501720497743298744070695972704080569798840 : Int) * 1 * 102159463625044324621693865020524781106336945135257652166459153591200436132384705309587537354561590961513560061600951185722541221810842851 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G020082F02LogY * q11EdgeS002G020082F02LogH0)) = N3.frac (-29580593213075396033042777451241635315777976262989341029109839343303767611058142333901574988550501720497743298744070695972704080569798840) (102159463625044324621693865020524781106336945135257652166459153591200436132384705309587537354561590961513560061600951185722541221810842851) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1922603847887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2550807504721847120761035850444183589442620878397339840602542734213702507683057435864929336503122901487565333765741214326875492589681829031055394881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4904192323797260196009319489883942827180642330404849491247255897395618366632547407230740860356253939392065146981323506521514794650880838928151167018860842466447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (276419407665 : Int) * (198985936759889754454135899314262792722654976563943764562169207926667034659649028972944831556139436724047322909216375529246023183837890625 : Int) * (4904192323797260196009319489883942827180642330404849491247255897395618366632547407230740860356253939392065146981323506521514794650880838928151167018860842466447 : Int) = (55003574772833875256914540697860600850544961247969792396645030522591524478302209465493833649471263293407909059994575093112386612533327127945556640625 : Int) * 1922603847887 * 2550807504721847120761035850444183589442620878397339840602542734213702507683057435864929336503122901487565333765741214326875492589681829031055394881 := rfl
  have hBridge32 : ((-q11EdgeS002G020082F02LogY) * q11EdgeS002G020082F02LogP6) = N3.frac (55003574772833875256914540697860600850544961247969792396645030522591524478302209465493833649471263293407909059994575093112386612533327127945556640625) (4904192323797260196009319489883942827180642330404849491247255897395618366632547407230740860356253939392065146981323506521514794650880838928151167018860842466447) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1922603847887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1922603847887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3696405555909898634364769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-276419407665 : Int) * (-276419407665 : Int) * (3696405555909898634364769 : Int) = (76407688933869460752225 : Int) * 1922603847887 * 1922603847887 := rfl
  have hBridge37 : (q11EdgeS002G020082F02LogY * q11EdgeS002G020082F02LogY) = N3.frac (76407688933869460752225) (3696405555909898634364769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G020082F02LogY ^ 2) = (q11EdgeS002G020082F02LogY * q11EdgeS002G020082F02LogY) := pow_two q11EdgeS002G020082F02LogY
  have hBridge39 : (q11EdgeS002G020082F02LogY ^ 2) = N3.frac (76407688933869460752225) (3696405555909898634364769) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3696405555909898634364769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3696405555909898634364769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3696405555909898634364769 - (76407688933869460752225 : Int) * 1) * (3696405555909898634364769 : Int) = (3619997866976029173612544 : Int) * 1 * 3696405555909898634364769 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G020082F02LogY ^ 2)) = N3.frac (3619997866976029173612544) (3696405555909898634364769) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (4904192323797260196009319489883942827180642330404849491247255897395618366632547407230740860356253939392065146981323506521514794650880838928151167018860842466447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3696405555909898634364769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4802818706676307742137607914482939032743949837025301134291745063418102136156530184995386973443495254943887291403911712532796577496619716046377022941134975926272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3619997866976029173612544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (55003574772833875256914540697860600850544961247969792396645030522591524478302209465493833649471263293407909059994575093112386612533327127945556640625 : Int) * 3696405555909898634364769 * (4802818706676307742137607914482939032743949837025301134291745063418102136156530184995386973443495254943887291403911712532796577496619716046377022941134975926272 : Int) = (55003574772833875256914540697860600850544961247969792396645030522591524478302209465493833649471263293407909059994575093112386612533327127945556640625 : Int) * 4904192323797260196009319489883942827180642330404849491247255897395618366632547407230740860356253939392065146981323506521514794650880838928151167018860842466447 * (3619997866976029173612544 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G020082F02LogY) * q11EdgeS002G020082F02LogP6) / ((1 : Rat) - (q11EdgeS002G020082F02LogY ^ 2))) = N3.frac (55003574772833875256914540697860600850544961247969792396645030522591524478302209465493833649471263293407909059994575093112386612533327127945556640625) (4802818706676307742137607914482939032743949837025301134291745063418102136156530184995386973443495254943887291403911712532796577496619716046377022941134975926272) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4802818706676307742137607914482939032743949837025301134291745063418102136156530184995386973443495254943887291403911712532796577496619716046377022941134975926272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2401409353338153871068803957241469516371974918512650567145872531709051068078265092497693486721747627471943645701955856266398288748309858023188511470567487963136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (55003574772833875256914540697860600850544961247969792396645030522591524478302209465493833649471263293407909059994575093112386612533327127945556640625 : Int) * (2401409353338153871068803957241469516371974918512650567145872531709051068078265092497693486721747627471943645701955856266398288748309858023188511470567487963136 : Int) = (55003574772833875256914540697860600850544961247969792396645030522591524478302209465493833649471263293407909059994575093112386612533327127945556640625 : Int) * 1 * 4802818706676307742137607914482939032743949837025301134291745063418102136156530184995386973443495254943887291403911712532796577496619716046377022941134975926272 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G020082F02LogY) * q11EdgeS002G020082F02LogP6) / ((1 : Rat) - (q11EdgeS002G020082F02LogY ^ 2)))) = N3.frac (55003574772833875256914540697860600850544961247969792396645030522591524478302209465493833649471263293407909059994575093112386612533327127945556640625) (2401409353338153871068803957241469516371974918512650567145872531709051068078265092497693486721747627471943645701955856266398288748309858023188511470567487963136) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge61 : (q11EdgeS002G020082F02LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS002G020082F02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G020082F02LogK : Rat) = N3.frac (5) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G020082F02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((51443263757 : Int) * 1099511627776 - (823092220111 : Int) * 68719476736) * (1099511627776 : Int) = (1 : Int) * 68719476736 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS002G020082F02LogUp - q11EdgeS002G020082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (823092220111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (823092220111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (823092220111 : Int) = (1 : Int) * 1099511627776 * (823092220111 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G020082F02LogUp - q11EdgeS002G020082F02LogDown) / q11EdgeS002G020082F02LogDown) = N3.frac (1) (823092220111) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (102159463625044324621693865020524781106336945135257652166459153591200436132384705309587537354561590961513560061600951185722541221810842851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2401409353338153871068803957241469516371974918512650567145872531709051068078265092497693486721747627471943645701955856266398288748309858023188511470567487963136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (3773643269531384654536691932808023525727389157662736605514942549828508821265845145353518336277031986027340014674502059847197310890201205465010518025177481084928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-29580593213075396033042777451241635315777976262989341029109839343303767611058142333901574988550501720497743298744070695972704080569798840 : Int) * 2401409353338153871068803957241469516371974918512650567145872531709051068078265092497693486721747627471943645701955856266398288748309858023188511470567487963136 - (55003574772833875256914540697860600850544961247969792396645030522591524478302209465493833649471263293407909059994575093112386612533327127945556640625 : Int) * 102159463625044324621693865020524781106336945135257652166459153591200436132384705309587537354561590961513560061600951185722541221810842851) * (3773643269531384654536691932808023525727389157662736605514942549828508821265845145353518336277031986027340014674502059847197310890201205465010518025177481084928 : Int) = (-1092670248404990708167989215465926084673057336166568588007737061795300032387879437145065597090817182456118068971768596540138010831440124876587530577691039829645 : Int) * 102159463625044324621693865020524781106336945135257652166459153591200436132384705309587537354561590961513560061600951185722541221810842851 * 2401409353338153871068803957241469516371974918512650567145872531709051068078265092497693486721747627471943645701955856266398288748309858023188511470567487963136 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G020082F02LogY * q11EdgeS002G020082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G020082F02LogY) * q11EdgeS002G020082F02LogP6) / ((1 : Rat) - (q11EdgeS002G020082F02LogY ^ 2))))) = N3.frac (-1092670248404990708167989215465926084673057336166568588007737061795300032387879437145065597090817182456118068971768596540138010831440124876587530577691039829645) (3773643269531384654536691932808023525727389157662736605514942549828508821265845145353518336277031986027340014674502059847197310890201205465010518025177481084928) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G020082F02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (3773643269531384654536691932808023525727389157662736605514942549828508821265845145353518336277031986027340014674502059847197310890201205465010518025177481084928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (359882666543138947919530099182894089291323581472657833625311140997744447828850283179618676784232328989728929011774259552688342179317589327336360743062732800000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-1092670248404990708167989215465926084673057336166568588007737061795300032387879437145065597090817182456118068971768596540138010831440124876587530577691039829645 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 3773643269531384654536691932808023525727389157662736605514942549828508821265845145353518336277031986027340014674502059847197310890201205465010518025177481084928) * (359882666543138947919530099182894089291323581472657833625311140997744447828850283179618676784232328989728929011774259552688342179317589327336360743062732800000000000000000000 : Int) = (1143053123013350916548211615390033430286780492275631777512044672499950953134857186127131380071418832802606702578030074366392050372305383783349600234720438924007246086826645763 : Int) * 3773643269531384654536691932808023525727389157662736605514942549828508821265845145353518336277031986027340014674502059847197310890201205465010518025177481084928 * 200000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G020082F02LogY * q11EdgeS002G020082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G020082F02LogY) * q11EdgeS002G020082F02LogP6) / ((1 : Rat) - (q11EdgeS002G020082F02LogY ^ 2))))) + ((q11EdgeS002G020082F02LogK : Rat) * L2.lo)) = N3.frac (1143053123013350916548211615390033430286780492275631777512044672499950953134857186127131380071418832802606702578030074366392050372305383783349600234720438924007246086826645763) (359882666543138947919530099182894089291323581472657833625311140997744447828850283179618676784232328989728929011774259552688342179317589327336360743062732800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (102159463625044324621693865020524781106336945135257652166459153591200436132384705309587537354561590961513560061600951185722541221810842851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2401409353338153871068803957241469516371974918512650567145872531709051068078265092497693486721747627471943645701955856266398288748309858023188511470567487963136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (26415502886719692581756843529656164680091724103639156238604597848799561748860916017474628353939223902191380102721514418930381176231408438255073626176242367594496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-29580593213075396033042777451241635315777976262989341029109839343303767611058142333901574988550501720497743298744070695972704080569798840 : Int) * 2401409353338153871068803957241469516371974918512650567145872531709051068078265092497693486721747627471943645701955856266398288748309858023188511470567487963136 + (55003574772833875256914540697860600850544961247969792396645030522591524478302209465493833649471263293407909059994575093112386612533327127945556640625 : Int) * 102159463625044324621693865020524781106336945135257652166459153591200436132384705309587537354561590961513560061600951185722541221810842851) * (26415502886719692581756843529656164680091724103639156238604597848799561748860916017474628353939223902191380102721514418930381176231408438255073626176242367594496 : Int) = (-7648691737624856312173579252609362697358468134453990968598823999840909555218142521492810571394855936904458690347406176461085423771608368660379517229035032713765 : Int) * 102159463625044324621693865020524781106336945135257652166459153591200436132384705309587537354561590961513560061600951185722541221810842851 * 2401409353338153871068803957241469516371974918512650567145872531709051068078265092497693486721747627471943645701955856266398288748309858023188511470567487963136 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G020082F02LogY * q11EdgeS002G020082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G020082F02LogY) * q11EdgeS002G020082F02LogP6) / ((1 : Rat) - (q11EdgeS002G020082F02LogY ^ 2))))) = N3.frac (-7648691737624856312173579252609362697358468134453990968598823999840909555218142521492810571394855936904458690347406176461085423771608368660379517229035032713765) (26415502886719692581756843529656164680091724103639156238604597848799561748860916017474628353939223902191380102721514418930381176231408438255073626176242367594496) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (26415502886719692581756843529656164680091724103639156238604597848799561748860916017474628353939223902191380102721514418930381176231408438255073626176242367594496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (823092220111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (26415502886719692581756843529656164680091724103639156238604597848799561748860916017474628353939223902191380102721514418930381176231408438255073626176242367594496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-7648691737624856312173579252609362697358468134453990968598823999840909555218142521492810571394855936904458690347406176461085423771608368660379517229035032713765 : Int) * 823092220111 + (1 : Int) * 26415502886719692581756843529656164680091724103639156238604597848799561748860916017474628353939223902191380102721514418930381176231408438255073626176242367594496) * (26415502886719692581756843529656164680091724103639156238604597848799561748860916017474628353939223902191380102721514418930381176231408438255073626176242367594496 : Int) = (-7648691737592763306989837667727948646806733840247141075828997043948708550396635096463725019062401461699922341851137015491934679579961594777668517315472306248229 : Int) * 26415502886719692581756843529656164680091724103639156238604597848799561748860916017474628353939223902191380102721514418930381176231408438255073626176242367594496 * 823092220111 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G020082F02LogY * q11EdgeS002G020082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G020082F02LogY) * q11EdgeS002G020082F02LogP6) / ((1 : Rat) - (q11EdgeS002G020082F02LogY ^ 2))))) + ((q11EdgeS002G020082F02LogUp - q11EdgeS002G020082F02LogDown) / q11EdgeS002G020082F02LogDown)) = N3.frac (-7648691737592763306989837667727948646806733840247141075828997043948708550396635096463725019062401461699922341851137015491934679579961594777668517315472306248229) (26415502886719692581756843529656164680091724103639156238604597848799561748860916017474628353939223902191380102721514418930381176231408438255073626176242367594496) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G020082F02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (26415502886719692581756843529656164680091724103639156238604597848799561748860916017474628353939223902191380102721514418930381176231408438255073626176242367594496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (2519178665801972635436710694280258625039265070308604835377177986984211134801951982257330737489626302928102503082419816868818395255223125291354525201439129600000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-7648691737592763306989837667727948646806733840247141075828997043948708550396635096463725019062401461699922341851137015491934679579961594777668517315472306248229 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 26415502886719692581756843529656164680091724103639156238604597848799561748860916017474628353939223902191380102721514418930381176231408438255073626176242367594496) * (2519178665801972635436710694280258625039265070308604835377177986984211134801951982257330737489626302928102503082419816868818395255223125291354525201439129600000000000000000000 : Int) = (8001371861211919135785121188384295559173663295112230351941919691555804004851824242479966730938090188724337204560582323829361156419473758590103858157165273886980906793852309739 : Int) * 26415502886719692581756843529656164680091724103639156238604597848799561748860916017474628353939223902191380102721514418930381176231408438255073626176242367594496 * 100000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G020082F02LogY * q11EdgeS002G020082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G020082F02LogY) * q11EdgeS002G020082F02LogP6) / ((1 : Rat) - (q11EdgeS002G020082F02LogY ^ 2))))) + ((q11EdgeS002G020082F02LogUp - q11EdgeS002G020082F02LogDown) / q11EdgeS002G020082F02LogDown)) + ((q11EdgeS002G020082F02LogK : Rat) * L2.hi)) = N3.frac (8001371861211919135785121188384295559173663295112230351941919691555804004851824242479966730938090188724337204560582323829361156419473758590103858157165273886980906793852309739) (2519178665801972635436710694280258625039265070308604835377177986984211134801951982257330737489626302928102503082419816868818395255223125291354525201439129600000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (359882666543138947919530099182894089291323581472657833625311140997744447828850283179618676784232328989728929011774259552688342179317589327336360743062732800000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (3492249882416 : Int) * 359882666543138947919530099182894089291323581472657833625311140997744447828850283179618676784232328989728929011774259552688342179317589327336360743062732800000000000000000000 ≤ (1143053123013350916548211615390033430286780492275631777512044672499950953134857186127131380071418832802606702578030074366392050372305383783349600234720438924007246086826645763 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16304370696751717771409055468855389485174554066386155662050909950266837441602372282188071449399234415473719662727400623854837888129940314154465120770664945771513206263513088 rfl
  have hInt115 : (1143053123013350916548211615390033430286780492275631777512044672499950953134857186127131380071418832802606702578030074366392050372305383783349600234720438924007246086826645763 : Int) * 1099511627776 < ((3492249882416 : Int)+1) * 359882666543138947919530099182894089291323581472657833625311140997744447828850283179618676784232328989728929011774259552688342179317589327336360743062732800000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 343578295846387230148121043714038699806149027406271677963260231047477610387247910897430605334833094574255209349046858928833504291187649013181895622292067854228486793736486911 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G020082F02LogY * q11EdgeS002G020082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G020082F02LogY) * q11EdgeS002G020082F02LogP6) / ((1 : Rat) - (q11EdgeS002G020082F02LogY ^ 2))))) + ((q11EdgeS002G020082F02LogK : Rat) * L2.lo))) = N3.frac (3492249882416) 1099511627776 := root129_rdn_cert (3492249882416 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (2519178665801972635436710694280258625039265070308604835377177986984211134801951982257330737489626302928102503082419816868818395255223125291354525201439129600000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((3492249882468 : Int)-1) * 2519178665801972635436710694280258625039265070308604835377177986984211134801951982257330737489626302928102503082419816868818395255223125291354525201439129600000000000000000000 < (8001371861211919135785121188384295559173663295112230351941919691555804004851824242479966730938090188724337204560582323829361156419473758590103858157165273886980906793852309739 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1887156679378608284529201250386194032508531104835774013038912018219571171865410056771075852573336392214251005990933969740834406128700081328216084480462759941090350865227710463 rfl
  have hInt119 : (8001371861211919135785121188384295559173663295112230351941919691555804004851824242479966730938090188724337204560582323829361156419473758590103858157165273886980906793852309739 : Int) * 1099511627776 ≤ (3492249882468 : Int) * 2519178665801972635436710694280258625039265070308604835377177986984211134801951982257330737489626302928102503082419816868818395255223125291354525201439129600000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 632021986423364350907509443894064592530733965472830822338265968764639962936541925486254884916289910713851497091485847127983989126523043963138440720976369658909649134772289536 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G020082F02LogY * q11EdgeS002G020082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G020082F02LogY) * q11EdgeS002G020082F02LogP6) / ((1 : Rat) - (q11EdgeS002G020082F02LogY ^ 2))))) + ((q11EdgeS002G020082F02LogUp - q11EdgeS002G020082F02LogDown) / q11EdgeS002G020082F02LogDown)) + ((q11EdgeS002G020082F02LogK : Rat) * L2.hi))) = N3.frac (3492249882468) 1099511627776 := root129_rup_cert (3492249882468 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G020082F02LogPositive.lo = N3.frac (218265617651) (68719476736) := rfl
  have hBridge122 : q11EdgeS002G020082F02LogPositive.hi = N3.frac (873062470617) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (3492249882416 : Int) * 68719476736 = (218265617651 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G020082F02LogY * q11EdgeS002G020082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G020082F02LogY) * q11EdgeS002G020082F02LogP6) / ((1 : Rat) - (q11EdgeS002G020082F02LogY ^ 2))))) + ((q11EdgeS002G020082F02LogK : Rat) * L2.lo))) = q11EdgeS002G020082F02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (3492249882468 : Int) * 274877906944 = (873062470617 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G020082F02LogY * q11EdgeS002G020082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G020082F02LogY) * q11EdgeS002G020082F02LogP6) / ((1 : Rat) - (q11EdgeS002G020082F02LogY ^ 2))))) + ((q11EdgeS002G020082F02LogUp - q11EdgeS002G020082F02LogDown) / q11EdgeS002G020082F02LogDown)) + ((q11EdgeS002G020082F02LogK : Rat) * L2.hi))) = q11EdgeS002G020082F02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G020082F02LogValue : QI := ⟨((218265617651 : Rat) / 68719476736), ((873062470617 : Rat) / 274877906944)⟩
theorem q11EdgeS002G020082F02LogValue_exact : logI q11EdgeS002G020082F02LogArgument = q11EdgeS002G020082F02LogValue := by
  refine q11LogI082_exact q11EdgeS002G020082F02LogArgument q11EdgeS002G020082F02LogK q11EdgeS002G020082F02LogPositive q11EdgeS002G020082F02LogValue q11EdgeS002G020082F02LogK_exact q11EdgeS002G020082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G020082F02LogArgument = N3.frac (37877796230776349152544156369108361364556921) (1581197266413077471910230259690948025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1581197266413077471910230259690948025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1581197266413077471910230259690948024999999 rfl
  have hInt7 : (0 : Int) * 1581197266413077471910230259690948025000000 < (37877796230776349152544156369108361364556921 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37877796230776349152544156369108361364556920 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G020082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G020082F02LogPositive.lo = N3.frac (218265617651) (68719476736) := rfl
  have hBridge10 : q11EdgeS002G020082F02LogPositive.hi = N3.frac (873062470617) (274877906944) := rfl
  have hBridge11 : q11EdgeS002G020082F02LogValue.lo = N3.frac (218265617651) (68719476736) := rfl
  have hBridge12 : q11EdgeS002G020082F02LogValue.hi = N3.frac (873062470617) (274877906944) := rfl
  have hInt13 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (218265617651 : Int) * 68719476736 = (218265617651 : Int) * 68719476736 := rfl
  have hBridge16 : q11EdgeS002G020082F02LogPositive.lo = q11EdgeS002G020082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (873062470617 : Int) * 274877906944 = (873062470617 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS002G020082F02LogPositive.hi = q11EdgeS002G020082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G020082F02AtanMagnitude : Rat := ((6150521673341898460661 : Rat) / 221086807675000000000)
def q11EdgeS002G020082F02AtanReduced : Rat := ((221086807675000000000 : Rat) / 6150521673341898460661)
def q11EdgeS002G020082F02AtanRatio : Rat := ((221086807675000000000 : Rat) / 6150521673341898460661)
def q11EdgeS002G020082F02AtanDown : Rat := ((39523072789 : Rat) / 1099511627776)
def q11EdgeS002G020082F02AtanUp : Rat := ((19761536395 : Rat) / 549755813888)
def q11EdgeS002G020082F02AtanIndex : Nat := 0
theorem q11EdgeS002G020082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G020082F02AtanArgument = q11EdgeS002G020082F02AtanMagnitude := by
  have hBridge1 : q11EdgeS002G020082F02AtanArgument = N3.frac (6150521673341898460661) (221086807675000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (221086807675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 221086807674999999999 rfl
  have hInt5 : (0 : Int) * 221086807675000000000 ≤ (6150521673341898460661 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6150521673341898460661 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G020082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G020082F02AtanMagnitude = N3.frac (6150521673341898460661) (221086807675000000000) := rfl
  have hInt8 : (221086807675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (221086807675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (6150521673341898460661 : Int) * 221086807675000000000 = (6150521673341898460661 : Int) * 221086807675000000000 := rfl
  have hBridge11 : q11EdgeS002G020082F02AtanArgument = q11EdgeS002G020082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G020082F02AtanReduced_exact : q11AtanPArg082 q11EdgeS002G020082F02AtanMagnitude = q11EdgeS002G020082F02AtanReduced := by
  have hBridge1 : q11EdgeS002G020082F02AtanMagnitude = N3.frac (6150521673341898460661) (221086807675000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (221086807675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 221086807674999999999 rfl
  have hInt5 : (1 : Int) * 221086807675000000000 < (6150521673341898460661 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5929434865666898460660 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G020082F02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (221086807675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (6150521673341898460661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (6150521673341898460661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 221086807675000000000 * (6150521673341898460661 : Int) = (221086807675000000000 : Int) * 1 * (6150521673341898460661 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G020082F02AtanMagnitude) = N3.frac (221086807675000000000) (6150521673341898460661) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G020082F02AtanReduced = N3.frac (221086807675000000000) (6150521673341898460661) := rfl
  have hInt14 : (6150521673341898460661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (6150521673341898460661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (221086807675000000000 : Int) * 6150521673341898460661 = (221086807675000000000 : Int) * 6150521673341898460661 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G020082F02AtanMagnitude) = q11EdgeS002G020082F02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G020082F02AtanIndex_exact : atIdx q11EdgeS002G020082F02AtanReduced = q11EdgeS002G020082F02AtanIndex := by
  have hBridge1 : q11EdgeS002G020082F02AtanReduced = N3.frac (221086807675000000000) (6150521673341898460661) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (6150521673341898460661 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6150521673341898460660 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (221086807675000000000 : Int) * 8 < (1 : Int) * 6150521673341898460661 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4381827211941898460660 rfl
  have hBridge13 : q11EdgeS002G020082F02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G020082F02AtanIndex]
theorem q11EdgeS002G020082F02AtanRatio_exact : (q11EdgeS002G020082F02AtanReduced - (q11EdgeS002G020082F02AtanIndex : Rat) / 4) / (1 + q11EdgeS002G020082F02AtanReduced * ((q11EdgeS002G020082F02AtanIndex : Rat) / 4)) = q11EdgeS002G020082F02AtanRatio := by
  have hBridge1 : q11EdgeS002G020082F02AtanReduced = N3.frac (221086807675000000000) (6150521673341898460661) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G020082F02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G020082F02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G020082F02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G020082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (6150521673341898460661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6150521673341898460661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((221086807675000000000 : Int) * 1 - (0 : Int) * 6150521673341898460661) * (6150521673341898460661 : Int) = (221086807675000000000 : Int) * 6150521673341898460661 * 1 := rfl
  have hBridge16 : (q11EdgeS002G020082F02AtanReduced - ((q11EdgeS002G020082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (221086807675000000000) (6150521673341898460661) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (6150521673341898460661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (221086807675000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 6150521673341898460661 * 1 := rfl
  have hBridge22 : (q11EdgeS002G020082F02AtanReduced * ((q11EdgeS002G020082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G020082F02AtanReduced * ((q11EdgeS002G020082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (6150521673341898460661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6150521673341898460661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (221086807675000000000 : Int) * 1 * (6150521673341898460661 : Int) = (221086807675000000000 : Int) * 6150521673341898460661 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G020082F02AtanReduced - ((q11EdgeS002G020082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G020082F02AtanReduced * ((q11EdgeS002G020082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (221086807675000000000) (6150521673341898460661) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G020082F02AtanRatio = N3.frac (221086807675000000000) (6150521673341898460661) := rfl
  have hInt35 : (6150521673341898460661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (6150521673341898460661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (221086807675000000000 : Int) * 6150521673341898460661 = (221086807675000000000 : Int) * 6150521673341898460661 := rfl
  have hBridge38 : ((q11EdgeS002G020082F02AtanReduced - ((q11EdgeS002G020082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G020082F02AtanReduced * ((q11EdgeS002G020082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G020082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G020082F02AtanDown_exact : rdn q11EdgeS002G020082F02AtanRatio = q11EdgeS002G020082F02AtanDown := by
  have hBridge1 : q11EdgeS002G020082F02AtanRatio = N3.frac (221086807675000000000) (6150521673341898460661) := rfl
  have hInt2 : 0 < (6150521673341898460661 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (39523072789 : Int) * 6150521673341898460661 ≤ (221086807675000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 724766236648243946471 rfl
  have hInt4 : (221086807675000000000 : Int) * 1099511627776 < ((39523072789 : Int)+1) * 6150521673341898460661 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5425755436693654514189 rfl
  have hBridge5 : (rdn q11EdgeS002G020082F02AtanRatio) = N3.frac (39523072789) 1099511627776 := root129_rdn_cert (39523072789 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G020082F02AtanDown = N3.frac (39523072789) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (39523072789 : Int) * 1099511627776 = (39523072789 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G020082F02AtanRatio) = q11EdgeS002G020082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G020082F02AtanUp_exact : rup q11EdgeS002G020082F02AtanRatio = q11EdgeS002G020082F02AtanUp := by
  have hBridge1 : q11EdgeS002G020082F02AtanRatio = N3.frac (221086807675000000000) (6150521673341898460661) := rfl
  have hInt2 : 0 < (6150521673341898460661 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((39523072790 : Int)-1) * 6150521673341898460661 < (221086807675000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 724766236648243946470 rfl
  have hInt4 : (221086807675000000000 : Int) * 1099511627776 ≤ (39523072790 : Int) * 6150521673341898460661 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5425755436693654514190 rfl
  have hBridge5 : (rup q11EdgeS002G020082F02AtanRatio) = N3.frac (39523072790) 1099511627776 := root129_rup_cert (39523072790 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G020082F02AtanUp = N3.frac (19761536395) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (39523072790 : Int) * 549755813888 = (19761536395 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G020082F02AtanRatio) = q11EdgeS002G020082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G020082F02AtanH0 : Rat := ((8943645076138275156529328942006135060301453068121448678213608455551885335394483275886961171397868784082465149381349455104573 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS002G020082F02AtanH1 : Rat := ((2465154148366953011940144857632202457468360757582595512993579500112793019392204391870986466511419227 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS002G020082F02AtanH2 : Rat := ((1223296078922803203711341157200035561353564485209980531234213474795419311693 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS002G020082F02AtanH3 : Rat := ((144543406654639934909053134916088786156982113564815 : Rat) / (693 * 2 ^ 160))
def q11EdgeS002G020082F02AtanH4 : Rat := ((13284125356216759591621247 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G020082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G020082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G020082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G020082F02AtanP1 : Rat := ((1562073282684592238521 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G020082F02AtanP2 : Rat := ((2440072940477018014185117124887193756267441 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G020082F02AtanP3 : Rat := ((3811572748120781171466949014712774094831685125820343907738294761 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G020082F02AtanP4 : Rat := ((5953955954848161096838827080192796676986703003515370407333432066679299506668316688481 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G020082F02AtanP5 : Rat := ((9300515523349142851388687050132558385556534088418249363756992656108650074812023319273161153076149605176601 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G020082F02AtanP6 : Rat := ((14528086814217003947284464185750250113488288894993250438326790840819919980063541099104597859327031486141596117057821608120047121 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G020082F02AtanH6_exact : hsum (-q11EdgeS002G020082F02AtanDown ^ 2) 6 0 = q11EdgeS002G020082F02AtanH6 := by
  have hBridge1 : q11EdgeS002G020082F02AtanDown = N3.frac (39523072789) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (39523072789 : Int) * (39523072789 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1562073282684592238521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G020082F02AtanDown * q11EdgeS002G020082F02AtanDown) = N3.frac (1562073282684592238521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082F02AtanDown ^ 2) = (q11EdgeS002G020082F02AtanDown * q11EdgeS002G020082F02AtanDown) := pow_two q11EdgeS002G020082F02AtanDown
  have hBridge8 : (q11EdgeS002G020082F02AtanDown ^ 2) = N3.frac (1562073282684592238521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G020082F02AtanDown ^ 2)) = N3.frac (-1562073282684592238521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1562073282684592238521) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G020082F02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G020082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G020082F02AtanH5_exact : hsum (-q11EdgeS002G020082F02AtanDown ^ 2) 5 1 = q11EdgeS002G020082F02AtanH5 := by
  have hBridge1 : q11EdgeS002G020082F02AtanDown = N3.frac (39523072789) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (39523072789 : Int) * (39523072789 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1562073282684592238521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G020082F02AtanDown * q11EdgeS002G020082F02AtanDown) = N3.frac (1562073282684592238521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082F02AtanDown ^ 2) = (q11EdgeS002G020082F02AtanDown * q11EdgeS002G020082F02AtanDown) := pow_two q11EdgeS002G020082F02AtanDown
  have hBridge8 : (q11EdgeS002G020082F02AtanDown ^ 2) = N3.frac (1562073282684592238521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G020082F02AtanDown ^ 2)) = N3.frac (-1562073282684592238521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1562073282684592238521) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G020082F02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G020082F02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1562073282684592238521 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G020082F02AtanDown ^ 2)) * q11EdgeS002G020082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G020082F02AtanDown ^ 2)) * q11EdgeS002G020082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G020082F02AtanDown ^ 2)) * q11EdgeS002G020082F02AtanH6)) = q11EdgeS002G020082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G020082F02AtanDown ^ 2) 5 0 q11EdgeS002G020082F02AtanH6 q11EdgeS002G020082F02AtanH5 q11EdgeS002G020082F02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_9fb6b901870d3041 : q11EdgeS002G020082F02AtanH4 = N3.frac (13284125356216759591621247) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G020082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G020082F02AtanH4_exact : hsum (-q11EdgeS002G020082F02AtanDown ^ 2) 4 2 = q11EdgeS002G020082F02AtanH4 := by
  have hBridge1 : q11EdgeS002G020082F02AtanDown = N3.frac (39523072789) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (39523072789 : Int) * (39523072789 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1562073282684592238521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G020082F02AtanDown * q11EdgeS002G020082F02AtanDown) = N3.frac (1562073282684592238521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082F02AtanDown ^ 2) = (q11EdgeS002G020082F02AtanDown * q11EdgeS002G020082F02AtanDown) := pow_two q11EdgeS002G020082F02AtanDown
  have hBridge8 : (q11EdgeS002G020082F02AtanDown ^ 2) = N3.frac (1562073282684592238521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G020082F02AtanDown ^ 2)) = N3.frac (-1562073282684592238521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1562073282684592238521) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G020082F02AtanH4 = N3.frac (13284125356216759591621247) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9fb6b901870d3041
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G020082F02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1562073282684592238521 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-1562073282684592238521 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G020082F02AtanDown ^ 2)) * q11EdgeS002G020082F02AtanH5) = N3.frac (-1562073282684592238521) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-1562073282684592238521 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13284125356216759591621247 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G020082F02AtanDown ^ 2)) * q11EdgeS002G020082F02AtanH5)) = N3.frac (13284125356216759591621247) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13284125356216759591621247 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13284125356216759591621247 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G020082F02AtanDown ^ 2)) * q11EdgeS002G020082F02AtanH5)) = q11EdgeS002G020082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G020082F02AtanDown ^ 2) 4 1 q11EdgeS002G020082F02AtanH5 q11EdgeS002G020082F02AtanH4 q11EdgeS002G020082F02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_fb619757696a1bf3 : q11EdgeS002G020082F02AtanH3 = N3.frac (144543406654639934909053134916088786156982113564815) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G020082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G020082F02AtanH3_exact : hsum (-q11EdgeS002G020082F02AtanDown ^ 2) 3 3 = q11EdgeS002G020082F02AtanH3 := by
  have hBridge1 : q11EdgeS002G020082F02AtanDown = N3.frac (39523072789) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (39523072789 : Int) * (39523072789 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1562073282684592238521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G020082F02AtanDown * q11EdgeS002G020082F02AtanDown) = N3.frac (1562073282684592238521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082F02AtanDown ^ 2) = (q11EdgeS002G020082F02AtanDown * q11EdgeS002G020082F02AtanDown) := pow_two q11EdgeS002G020082F02AtanDown
  have hBridge8 : (q11EdgeS002G020082F02AtanDown ^ 2) = N3.frac (1562073282684592238521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G020082F02AtanDown ^ 2)) = N3.frac (-1562073282684592238521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1562073282684592238521) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G020082F02AtanH3 = N3.frac (144543406654639934909053134916088786156982113564815) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_fb619757696a1bf3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G020082F02AtanH4 = N3.frac (13284125356216759591621247) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9fb6b901870d3041
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1562073282684592238521 : Int) * (13284125356216759591621247 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-20750777302779141873094788974747541279315455687 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G020082F02AtanDown ^ 2)) * q11EdgeS002G020082F02AtanH4) = N3.frac (-20750777302779141873094788974747541279315455687) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-20750777302779141873094788974747541279315455687 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144543406654639934909053134916088786156982113564815 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G020082F02AtanDown ^ 2)) * q11EdgeS002G020082F02AtanH4)) = N3.frac (144543406654639934909053134916088786156982113564815) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144543406654639934909053134916088786156982113564815 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144543406654639934909053134916088786156982113564815 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G020082F02AtanDown ^ 2)) * q11EdgeS002G020082F02AtanH4)) = q11EdgeS002G020082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G020082F02AtanDown ^ 2) 3 2 q11EdgeS002G020082F02AtanH4 q11EdgeS002G020082F02AtanH3 q11EdgeS002G020082F02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_e5d4d41c4b4f8065 : q11EdgeS002G020082F02AtanH2 = N3.frac (1223296078922803203711341157200035561353564485209980531234213474795419311693) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G020082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G020082F02AtanH2_exact : hsum (-q11EdgeS002G020082F02AtanDown ^ 2) 2 4 = q11EdgeS002G020082F02AtanH2 := by
  have hBridge1 : q11EdgeS002G020082F02AtanDown = N3.frac (39523072789) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (39523072789 : Int) * (39523072789 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1562073282684592238521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G020082F02AtanDown * q11EdgeS002G020082F02AtanDown) = N3.frac (1562073282684592238521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082F02AtanDown ^ 2) = (q11EdgeS002G020082F02AtanDown * q11EdgeS002G020082F02AtanDown) := pow_two q11EdgeS002G020082F02AtanDown
  have hBridge8 : (q11EdgeS002G020082F02AtanDown ^ 2) = N3.frac (1562073282684592238521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G020082F02AtanDown ^ 2)) = N3.frac (-1562073282684592238521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1562073282684592238521) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G020082F02AtanH2 = N3.frac (1223296078922803203711341157200035561353564485209980531234213474795419311693) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e5d4d41c4b4f8065
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G020082F02AtanH3 = N3.frac (144543406654639934909053134916088786156982113564815) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_fb619757696a1bf3
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1562073282684592238521 : Int) * (144543406654639934909053134916088786156982113564815 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-225787393723427337976802162961394022976371064964681348811924540073238615 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G020082F02AtanDown ^ 2)) * q11EdgeS002G020082F02AtanH3) = N3.frac (-225787393723427337976802162961394022976371064964681348811924540073238615) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-225787393723427337976802162961394022976371064964681348811924540073238615 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1223296078922803203711341157200035561353564485209980531234213474795419311693 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G020082F02AtanDown ^ 2)) * q11EdgeS002G020082F02AtanH3)) = N3.frac (1223296078922803203711341157200035561353564485209980531234213474795419311693) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1223296078922803203711341157200035561353564485209980531234213474795419311693 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1223296078922803203711341157200035561353564485209980531234213474795419311693 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G020082F02AtanDown ^ 2)) * q11EdgeS002G020082F02AtanH3)) = q11EdgeS002G020082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G020082F02AtanDown ^ 2) 2 3 q11EdgeS002G020082F02AtanH3 q11EdgeS002G020082F02AtanH2 q11EdgeS002G020082F02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_927a4c53ca109678 : q11EdgeS002G020082F02AtanH1 = N3.frac (2465154148366953011940144857632202457468360757582595512993579500112793019392204391870986466511419227) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G020082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G020082F02AtanH1_exact : hsum (-q11EdgeS002G020082F02AtanDown ^ 2) 1 5 = q11EdgeS002G020082F02AtanH1 := by
  have hBridge1 : q11EdgeS002G020082F02AtanDown = N3.frac (39523072789) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (39523072789 : Int) * (39523072789 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1562073282684592238521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G020082F02AtanDown * q11EdgeS002G020082F02AtanDown) = N3.frac (1562073282684592238521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082F02AtanDown ^ 2) = (q11EdgeS002G020082F02AtanDown * q11EdgeS002G020082F02AtanDown) := pow_two q11EdgeS002G020082F02AtanDown
  have hBridge8 : (q11EdgeS002G020082F02AtanDown ^ 2) = N3.frac (1562073282684592238521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G020082F02AtanDown ^ 2)) = N3.frac (-1562073282684592238521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1562073282684592238521) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G020082F02AtanH1 = N3.frac (2465154148366953011940144857632202457468360757582595512993579500112793019392204391870986466511419227) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_927a4c53ca109678
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G020082F02AtanH2 = N3.frac (1223296078922803203711341157200035561353564485209980531234213474795419311693) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e5d4d41c4b4f8065
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1562073282684592238521 : Int) * (1223296078922803203711341157200035561353564485209980531234213474795419311693 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-1910878121698133226105212993630234897762965739338436295253556921870763884435443405534743900326053 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G020082F02AtanDown ^ 2)) * q11EdgeS002G020082F02AtanH2) = N3.frac (-1910878121698133226105212993630234897762965739338436295253556921870763884435443405534743900326053) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-1910878121698133226105212993630234897762965739338436295253556921870763884435443405534743900326053 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2465154148366953011940144857632202457468360757582595512993579500112793019392204391870986466511419227 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G020082F02AtanDown ^ 2)) * q11EdgeS002G020082F02AtanH2)) = N3.frac (2465154148366953011940144857632202457468360757582595512993579500112793019392204391870986466511419227) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2465154148366953011940144857632202457468360757582595512993579500112793019392204391870986466511419227 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2465154148366953011940144857632202457468360757582595512993579500112793019392204391870986466511419227 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G020082F02AtanDown ^ 2)) * q11EdgeS002G020082F02AtanH2)) = q11EdgeS002G020082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G020082F02AtanDown ^ 2) 1 4 q11EdgeS002G020082F02AtanH2 q11EdgeS002G020082F02AtanH1 q11EdgeS002G020082F02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_c120b71f9c37b935 : q11EdgeS002G020082F02AtanH0 = N3.frac (8943645076138275156529328942006135060301453068121448678213608455551885335394483275886961171397868784082465149381349455104573) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G020082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G020082F02AtanH0_exact : hsum (-q11EdgeS002G020082F02AtanDown ^ 2) 0 6 = q11EdgeS002G020082F02AtanH0 := by
  have hBridge1 : q11EdgeS002G020082F02AtanDown = N3.frac (39523072789) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (39523072789 : Int) * (39523072789 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1562073282684592238521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G020082F02AtanDown * q11EdgeS002G020082F02AtanDown) = N3.frac (1562073282684592238521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082F02AtanDown ^ 2) = (q11EdgeS002G020082F02AtanDown * q11EdgeS002G020082F02AtanDown) := pow_two q11EdgeS002G020082F02AtanDown
  have hBridge8 : (q11EdgeS002G020082F02AtanDown ^ 2) = N3.frac (1562073282684592238521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G020082F02AtanDown ^ 2)) = N3.frac (-1562073282684592238521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1562073282684592238521) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G020082F02AtanH0 = N3.frac (8943645076138275156529328942006135060301453068121448678213608455551885335394483275886961171397868784082465149381349455104573) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c120b71f9c37b935
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G020082F02AtanH1 = N3.frac (2465154148366953011940144857632202457468360757582595512993579500112793019392204391870986466511419227) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_927a4c53ca109678
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1562073282684592238521 : Int) * (2465154148366953011940144857632202457468360757582595512993579500112793019392204391870986466511419227 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-3850751432863106628430988984301084250977504031810793744626214861458674893871463504759977717808801842939341504220609443267 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G020082F02AtanDown ^ 2)) * q11EdgeS002G020082F02AtanH1) = N3.frac (-3850751432863106628430988984301084250977504031810793744626214861458674893871463504759977717808801842939341504220609443267) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-3850751432863106628430988984301084250977504031810793744626214861458674893871463504759977717808801842939341504220609443267 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8943645076138275156529328942006135060301453068121448678213608455551885335394483275886961171397868784082465149381349455104573 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G020082F02AtanDown ^ 2)) * q11EdgeS002G020082F02AtanH1)) = N3.frac (8943645076138275156529328942006135060301453068121448678213608455551885335394483275886961171397868784082465149381349455104573) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8943645076138275156529328942006135060301453068121448678213608455551885335394483275886961171397868784082465149381349455104573 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8943645076138275156529328942006135060301453068121448678213608455551885335394483275886961171397868784082465149381349455104573 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G020082F02AtanDown ^ 2)) * q11EdgeS002G020082F02AtanH1)) = q11EdgeS002G020082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G020082F02AtanDown ^ 2) 0 5 q11EdgeS002G020082F02AtanH1 q11EdgeS002G020082F02AtanH0 q11EdgeS002G020082F02AtanH1_exact hBridge33
theorem q11EdgeS002G020082F02AtanP0_exact : (q11EdgeS002G020082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G020082F02AtanP0 := by
  have hBridge1 : q11EdgeS002G020082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G020082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_b1322e4535e4ea16 : q11EdgeS002G020082F02AtanP1 = N3.frac (1562073282684592238521) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G020082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G020082F02AtanP1_exact : (q11EdgeS002G020082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G020082F02AtanP1 := by
  have hBridge1 : q11EdgeS002G020082F02AtanP1 = N3.frac (1562073282684592238521) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b1322e4535e4ea16
  have hBridge2 : q11EdgeS002G020082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G020082F02AtanDown = N3.frac (39523072789) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (39523072789 : Int) * (39523072789 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1562073282684592238521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G020082F02AtanDown * q11EdgeS002G020082F02AtanDown) = N3.frac (1562073282684592238521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G020082F02AtanDown ^ 2) = (q11EdgeS002G020082F02AtanDown * q11EdgeS002G020082F02AtanDown) := pow_two q11EdgeS002G020082F02AtanDown
  have hBridge10 : (q11EdgeS002G020082F02AtanDown ^ 2) = N3.frac (1562073282684592238521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1562073282684592238521 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1562073282684592238521 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G020082F02AtanP0 * (q11EdgeS002G020082F02AtanDown ^ 2)) = N3.frac (1562073282684592238521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1562073282684592238521 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (1562073282684592238521 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G020082F02AtanP0 * (q11EdgeS002G020082F02AtanDown ^ 2)) = q11EdgeS002G020082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G020082F02AtanDown ^ 2) 0 q11EdgeS002G020082F02AtanP0 q11EdgeS002G020082F02AtanP1 q11EdgeS002G020082F02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_a3cc0b973daf1547 : q11EdgeS002G020082F02AtanP2 = N3.frac (2440072940477018014185117124887193756267441) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G020082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G020082F02AtanP2_exact : (q11EdgeS002G020082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G020082F02AtanP2 := by
  have hBridge1 : q11EdgeS002G020082F02AtanP2 = N3.frac (2440072940477018014185117124887193756267441) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a3cc0b973daf1547
  have hBridge2 : q11EdgeS002G020082F02AtanP1 = N3.frac (1562073282684592238521) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b1322e4535e4ea16
  have hBridge3 : q11EdgeS002G020082F02AtanDown = N3.frac (39523072789) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (39523072789 : Int) * (39523072789 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1562073282684592238521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G020082F02AtanDown * q11EdgeS002G020082F02AtanDown) = N3.frac (1562073282684592238521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G020082F02AtanDown ^ 2) = (q11EdgeS002G020082F02AtanDown * q11EdgeS002G020082F02AtanDown) := pow_two q11EdgeS002G020082F02AtanDown
  have hBridge10 : (q11EdgeS002G020082F02AtanDown ^ 2) = N3.frac (1562073282684592238521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1562073282684592238521 : Int) * (1562073282684592238521 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (2440072940477018014185117124887193756267441 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G020082F02AtanP1 * (q11EdgeS002G020082F02AtanDown ^ 2)) = N3.frac (2440072940477018014185117124887193756267441) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2440072940477018014185117124887193756267441 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (2440072940477018014185117124887193756267441 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G020082F02AtanP1 * (q11EdgeS002G020082F02AtanDown ^ 2)) = q11EdgeS002G020082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G020082F02AtanDown ^ 2) 1 q11EdgeS002G020082F02AtanP1 q11EdgeS002G020082F02AtanP2 q11EdgeS002G020082F02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_5967371ddde50314 : q11EdgeS002G020082F02AtanP3 = N3.frac (3811572748120781171466949014712774094831685125820343907738294761) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G020082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G020082F02AtanP3_exact : (q11EdgeS002G020082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G020082F02AtanP3 := by
  have hBridge1 : q11EdgeS002G020082F02AtanP3 = N3.frac (3811572748120781171466949014712774094831685125820343907738294761) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_5967371ddde50314
  have hBridge2 : q11EdgeS002G020082F02AtanP2 = N3.frac (2440072940477018014185117124887193756267441) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a3cc0b973daf1547
  have hBridge3 : q11EdgeS002G020082F02AtanDown = N3.frac (39523072789) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (39523072789 : Int) * (39523072789 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1562073282684592238521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G020082F02AtanDown * q11EdgeS002G020082F02AtanDown) = N3.frac (1562073282684592238521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G020082F02AtanDown ^ 2) = (q11EdgeS002G020082F02AtanDown * q11EdgeS002G020082F02AtanDown) := pow_two q11EdgeS002G020082F02AtanDown
  have hBridge10 : (q11EdgeS002G020082F02AtanDown ^ 2) = N3.frac (1562073282684592238521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2440072940477018014185117124887193756267441 : Int) * (1562073282684592238521 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (3811572748120781171466949014712774094831685125820343907738294761 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G020082F02AtanP2 * (q11EdgeS002G020082F02AtanDown ^ 2)) = N3.frac (3811572748120781171466949014712774094831685125820343907738294761) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3811572748120781171466949014712774094831685125820343907738294761 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (3811572748120781171466949014712774094831685125820343907738294761 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G020082F02AtanP2 * (q11EdgeS002G020082F02AtanDown ^ 2)) = q11EdgeS002G020082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G020082F02AtanDown ^ 2) 2 q11EdgeS002G020082F02AtanP2 q11EdgeS002G020082F02AtanP3 q11EdgeS002G020082F02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_cc579384ce435d64 : q11EdgeS002G020082F02AtanP4 = N3.frac (5953955954848161096838827080192796676986703003515370407333432066679299506668316688481) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G020082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G020082F02AtanP4_exact : (q11EdgeS002G020082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G020082F02AtanP4 := by
  have hBridge1 : q11EdgeS002G020082F02AtanP4 = N3.frac (5953955954848161096838827080192796676986703003515370407333432066679299506668316688481) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_cc579384ce435d64
  have hBridge2 : q11EdgeS002G020082F02AtanP3 = N3.frac (3811572748120781171466949014712774094831685125820343907738294761) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_5967371ddde50314
  have hBridge3 : q11EdgeS002G020082F02AtanDown = N3.frac (39523072789) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (39523072789 : Int) * (39523072789 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1562073282684592238521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G020082F02AtanDown * q11EdgeS002G020082F02AtanDown) = N3.frac (1562073282684592238521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G020082F02AtanDown ^ 2) = (q11EdgeS002G020082F02AtanDown * q11EdgeS002G020082F02AtanDown) := pow_two q11EdgeS002G020082F02AtanDown
  have hBridge10 : (q11EdgeS002G020082F02AtanDown ^ 2) = N3.frac (1562073282684592238521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3811572748120781171466949014712774094831685125820343907738294761 : Int) * (1562073282684592238521 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (5953955954848161096838827080192796676986703003515370407333432066679299506668316688481 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G020082F02AtanP3 * (q11EdgeS002G020082F02AtanDown ^ 2)) = N3.frac (5953955954848161096838827080192796676986703003515370407333432066679299506668316688481) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5953955954848161096838827080192796676986703003515370407333432066679299506668316688481 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (5953955954848161096838827080192796676986703003515370407333432066679299506668316688481 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G020082F02AtanP3 * (q11EdgeS002G020082F02AtanDown ^ 2)) = q11EdgeS002G020082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G020082F02AtanDown ^ 2) 3 q11EdgeS002G020082F02AtanP3 q11EdgeS002G020082F02AtanP4 q11EdgeS002G020082F02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_dec7f3388a29a3f2 : q11EdgeS002G020082F02AtanP5 = N3.frac (9300515523349142851388687050132558385556534088418249363756992656108650074812023319273161153076149605176601) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G020082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G020082F02AtanP5_exact : (q11EdgeS002G020082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G020082F02AtanP5 := by
  have hBridge1 : q11EdgeS002G020082F02AtanP5 = N3.frac (9300515523349142851388687050132558385556534088418249363756992656108650074812023319273161153076149605176601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_dec7f3388a29a3f2
  have hBridge2 : q11EdgeS002G020082F02AtanP4 = N3.frac (5953955954848161096838827080192796676986703003515370407333432066679299506668316688481) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_cc579384ce435d64
  have hBridge3 : q11EdgeS002G020082F02AtanDown = N3.frac (39523072789) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (39523072789 : Int) * (39523072789 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1562073282684592238521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G020082F02AtanDown * q11EdgeS002G020082F02AtanDown) = N3.frac (1562073282684592238521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G020082F02AtanDown ^ 2) = (q11EdgeS002G020082F02AtanDown * q11EdgeS002G020082F02AtanDown) := pow_two q11EdgeS002G020082F02AtanDown
  have hBridge10 : (q11EdgeS002G020082F02AtanDown ^ 2) = N3.frac (1562073282684592238521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5953955954848161096838827080192796676986703003515370407333432066679299506668316688481 : Int) * (1562073282684592238521 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (9300515523349142851388687050132558385556534088418249363756992656108650074812023319273161153076149605176601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G020082F02AtanP4 * (q11EdgeS002G020082F02AtanDown ^ 2)) = N3.frac (9300515523349142851388687050132558385556534088418249363756992656108650074812023319273161153076149605176601) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9300515523349142851388687050132558385556534088418249363756992656108650074812023319273161153076149605176601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (9300515523349142851388687050132558385556534088418249363756992656108650074812023319273161153076149605176601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G020082F02AtanP4 * (q11EdgeS002G020082F02AtanDown ^ 2)) = q11EdgeS002G020082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G020082F02AtanDown ^ 2) 4 q11EdgeS002G020082F02AtanP4 q11EdgeS002G020082F02AtanP5 q11EdgeS002G020082F02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_0bc469a4d0d7d638 : q11EdgeS002G020082F02AtanP6 = N3.frac (14528086814217003947284464185750250113488288894993250438326790840819919980063541099104597859327031486141596117057821608120047121) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G020082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G020082F02AtanP6_exact : (q11EdgeS002G020082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G020082F02AtanP6 := by
  have hBridge1 : q11EdgeS002G020082F02AtanP6 = N3.frac (14528086814217003947284464185750250113488288894993250438326790840819919980063541099104597859327031486141596117057821608120047121) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_0bc469a4d0d7d638
  have hBridge2 : q11EdgeS002G020082F02AtanP5 = N3.frac (9300515523349142851388687050132558385556534088418249363756992656108650074812023319273161153076149605176601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_dec7f3388a29a3f2
  have hBridge3 : q11EdgeS002G020082F02AtanDown = N3.frac (39523072789) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (39523072789 : Int) * (39523072789 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1562073282684592238521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G020082F02AtanDown * q11EdgeS002G020082F02AtanDown) = N3.frac (1562073282684592238521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G020082F02AtanDown ^ 2) = (q11EdgeS002G020082F02AtanDown * q11EdgeS002G020082F02AtanDown) := pow_two q11EdgeS002G020082F02AtanDown
  have hBridge10 : (q11EdgeS002G020082F02AtanDown ^ 2) = N3.frac (1562073282684592238521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9300515523349142851388687050132558385556534088418249363756992656108650074812023319273161153076149605176601 : Int) * (1562073282684592238521 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (14528086814217003947284464185750250113488288894993250438326790840819919980063541099104597859327031486141596117057821608120047121 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G020082F02AtanP5 * (q11EdgeS002G020082F02AtanDown ^ 2)) = N3.frac (14528086814217003947284464185750250113488288894993250438326790840819919980063541099104597859327031486141596117057821608120047121) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14528086814217003947284464185750250113488288894993250438326790840819919980063541099104597859327031486141596117057821608120047121 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (14528086814217003947284464185750250113488288894993250438326790840819919980063541099104597859327031486141596117057821608120047121 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G020082F02AtanP5 * (q11EdgeS002G020082F02AtanDown ^ 2)) = q11EdgeS002G020082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G020082F02AtanDown ^ 2) 5 q11EdgeS002G020082F02AtanP5 q11EdgeS002G020082F02AtanP6 q11EdgeS002G020082F02AtanP5_exact hBridge19
def q11EdgeS002G020082F02AtanSeries : QI := ⟨((5555309553591529924864891122467937145947402887169387518225861288702920143875511819460325204449377387985329336180886183345678248848053562172556351919034759044851 : Rat) / (45045 * 2 ^ 520)), ((5555309553732149092293043796747964878820103747944569431607952262375809669254069344145055720813219448873502633578758613973781206475533228457804087517469330972941 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS002G020082F02AtanShifted : QI := ⟨((5555309553591529924864891122467937145947402887169387518225861288702920143875511819460325204449377387985329336180886183345678248848053562172556351919034759044851 : Rat) / (45045 * 2 ^ 520)), ((5555309553732149092293043796747964878820103747944569431607952262375809669254069344145055720813219448873502633578758613973781206475533228457804087517469330972941 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS002G020082F02AtanPositive : QI := ⟨((4526315474870487045214468225909765541933293641568570495453442385623070762279695660719149783732230212132481265285424984918007352673025268331111685953998796572285603178606936807 : Rat) / (859165191650390625 * 2 ^ 520)), ((4526315474873169142996626404254138978277461354056968767148805339885046575302194583848846868122950781801400352598731039637941506010390472272665815277425093998117083066777812249 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS002G020082F02AtanValue : QI := ⟨((1687602763011 : Rat) / 1099511627776), ((1687602763013 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_4b975f52b8c63aaf : q11EdgeS002G020082F02AtanSeries.lo = N3.frac (5555309553591529924864891122467937145947402887169387518225861288702920143875511819460325204449377387985329336180886183345678248848053562172556351919034759044851) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G020082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_cfed99de2ece87bd : q11EdgeS002G020082F02AtanSeries.hi = N3.frac (5555309553732149092293043796747964878820103747944569431607952262375809669254069344145055720813219448873502633578758613973781206475533228457804087517469330972941) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G020082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G020082F02AtanSeries_exact : atser q11EdgeS002G020082F02AtanRatio = q11EdgeS002G020082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G020082F02AtanRatio q11EdgeS002G020082F02AtanDown q11EdgeS002G020082F02AtanUp q11EdgeS002G020082F02AtanH0 q11EdgeS002G020082F02AtanP6 q11EdgeS002G020082F02AtanSeries
    q11EdgeS002G020082F02AtanDown_exact q11EdgeS002G020082F02AtanUp_exact q11EdgeS002G020082F02AtanH0_exact q11EdgeS002G020082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G020082F02AtanDown = N3.frac (39523072789) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G020082F02AtanUp = N3.frac (19761536395) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G020082F02AtanH0 = N3.frac (8943645076138275156529328942006135060301453068121448678213608455551885335394483275886961171397868784082465149381349455104573) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c120b71f9c37b935
  have hBridge7 : q11EdgeS002G020082F02AtanP6 = N3.frac (14528086814217003947284464185750250113488288894993250438326790840819919980063541099104597859327031486141596117057821608120047121) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_0bc469a4d0d7d638
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (39523072789 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 39523072789 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G020082F02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (39523072789 : Int) * (8943645076138275156529328942006135060301453068121448678213608455551885335394483275886961171397868784082465149381349455104573 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (353480335343194496040419036388232835672859233893831391601164285479123035276977840541923534913174672832762194677554832833143526285764097 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G020082F02AtanDown * q11EdgeS002G020082F02AtanH0) = N3.frac (353480335343194496040419036388232835672859233893831391601164285479123035276977840541923534913174672832762194677554832833143526285764097) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (39523072789 : Int) * (14528086814217003947284464185750250113488288894993250438326790840819919980063541099104597859327031486141596117057821608120047121 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (574194632643209767050024196902270751810353152695878614737695909770504209813206763705004083918755847982069148095116047939505655813392890469 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G020082F02AtanDown * q11EdgeS002G020082F02AtanP6) = N3.frac (574194632643209767050024196902270751810353152695878614737695909770504209813206763705004083918755847982069148095116047939505655813392890469) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (574194632643209767050024196902270751810353152695878614737695909770504209813206763705004083918755847982069148095116047939505655813392890469 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (574194632643209767050024196902270751810353152695878614737695909770504209813206763705004083918755847982069148095116047939505655813392890469 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G020082F02AtanDown * q11EdgeS002G020082F02AtanP6) / (13 : Rat)) = N3.frac (574194632643209767050024196902270751810353152695878614737695909770504209813206763705004083918755847982069148095116047939505655813392890469) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((353480335343194496040419036388232835672859233893831391601164285479123035276977840541923534913174672832762194677554832833143526285764097 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (574194632643209767050024196902270751810353152695878614737695909770504209813206763705004083918755847982069148095116047939505655813392890469 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (5555309553591529924864891122467937145947402887169387518225861288702920143875511819460325204449377387985329336180886183345678248848053562172556351919034759044851 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G020082F02AtanDown * q11EdgeS002G020082F02AtanH0) - ((q11EdgeS002G020082F02AtanDown * q11EdgeS002G020082F02AtanP6) / (13 : Rat))) = N3.frac (5555309553591529924864891122467937145947402887169387518225861288702920143875511819460325204449377387985329336180886183345678248848053562172556351919034759044851) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((353480335343194496040419036388232835672859233893831391601164285479123035276977840541923534913174672832762194677554832833143526285764097 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (574194632643209767050024196902270751810353152695878614737695909770504209813206763705004083918755847982069148095116047939505655813392890469 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (5555309553591529928844059926685380831604070571702123828271608636885358944007744474169919378454900260461007637737864209861417445147207774393330546705847489995021 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G020082F02AtanDown * q11EdgeS002G020082F02AtanH0) + ((q11EdgeS002G020082F02AtanDown * q11EdgeS002G020082F02AtanP6) / (13 : Rat))) = N3.frac (5555309553591529928844059926685380831604070571702123828271608636885358944007744474169919378454900260461007637737864209861417445147207774393330546705847489995021) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((19761536395 : Int) * 1099511627776 - (39523072789 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G020082F02AtanUp - q11EdgeS002G020082F02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((5555309553591529928844059926685380831604070571702123828271608636885358944007744474169919378454900260461007637737864209861417445147207774393330546705847489995021 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (5555309553732149092293043796747964878820103747944569431607952262375809669254069344145055720813219448873502633578758613973781206475533228457804087517469330972941 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G020082F02AtanDown * q11EdgeS002G020082F02AtanH0) + ((q11EdgeS002G020082F02AtanDown * q11EdgeS002G020082F02AtanP6) / (13 : Rat))) + (q11EdgeS002G020082F02AtanUp - q11EdgeS002G020082F02AtanDown)) = N3.frac (5555309553732149092293043796747964878820103747944569431607952262375809669254069344145055720813219448873502633578758613973781206475533228457804087517469330972941) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G020082F02AtanSeries.lo = N3.frac (5555309553591529924864891122467937145947402887169387518225861288702920143875511819460325204449377387985329336180886183345678248848053562172556351919034759044851) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4b975f52b8c63aaf
  have hBridge52 : q11EdgeS002G020082F02AtanSeries.hi = N3.frac (5555309553732149092293043796747964878820103747944569431607952262375809669254069344145055720813219448873502633578758613973781206475533228457804087517469330972941) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cfed99de2ece87bd
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (5555309553591529924864891122467937145947402887169387518225861288702920143875511819460325204449377387985329336180886183345678248848053562172556351919034759044851 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (5555309553591529924864891122467937145947402887169387518225861288702920143875511819460325204449377387985329336180886183345678248848053562172556351919034759044851 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G020082F02AtanDown * q11EdgeS002G020082F02AtanH0) - ((q11EdgeS002G020082F02AtanDown * q11EdgeS002G020082F02AtanP6) / (13 : Rat))) = q11EdgeS002G020082F02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (5555309553732149092293043796747964878820103747944569431607952262375809669254069344145055720813219448873502633578758613973781206475533228457804087517469330972941 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (5555309553732149092293043796747964878820103747944569431607952262375809669254069344145055720813219448873502633578758613973781206475533228457804087517469330972941 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G020082F02AtanDown * q11EdgeS002G020082F02AtanH0) + ((q11EdgeS002G020082F02AtanDown * q11EdgeS002G020082F02AtanP6) / (13 : Rat))) + (q11EdgeS002G020082F02AtanUp - q11EdgeS002G020082F02AtanDown)) = q11EdgeS002G020082F02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_a27c68a05fff2eb8 : q11EdgeS002G020082F02AtanShifted.lo = N3.frac (5555309553591529924864891122467937145947402887169387518225861288702920143875511819460325204449377387985329336180886183345678248848053562172556351919034759044851) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G020082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7f75bc7ade8cbf77 : q11EdgeS002G020082F02AtanShifted.hi = N3.frac (5555309553732149092293043796747964878820103747944569431607952262375809669254069344145055720813219448873502633578758613973781206475533228457804087517469330972941) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G020082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G020082F02AtanShifted_exact : atanS q11EdgeS002G020082F02AtanReduced = q11EdgeS002G020082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G020082F02AtanReduced q11EdgeS002G020082F02AtanRatio q11EdgeS002G020082F02AtanIndex q11EdgeS002G020082F02AtanSeries q11EdgeS002G020082F02AtanShifted
    q11EdgeS002G020082F02AtanIndex_exact q11EdgeS002G020082F02AtanRatio_exact q11EdgeS002G020082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G020082F02AtanSeries.lo = N3.frac (5555309553591529924864891122467937145947402887169387518225861288702920143875511819460325204449377387985329336180886183345678248848053562172556351919034759044851) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4b975f52b8c63aaf
  have hBridge5 : q11EdgeS002G020082F02AtanSeries.hi = N3.frac (5555309553732149092293043796747964878820103747944569431607952262375809669254069344145055720813219448873502633578758613973781206475533228457804087517469330972941) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cfed99de2ece87bd
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (5555309553591529924864891122467937145947402887169387518225861288702920143875511819460325204449377387985329336180886183345678248848053562172556351919034759044851 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (5555309553591529924864891122467937145947402887169387518225861288702920143875511819460325204449377387985329336180886183345678248848053562172556351919034759044851 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G020082F02AtanSeries.lo) = N3.frac (5555309553591529924864891122467937145947402887169387518225861288702920143875511819460325204449377387985329336180886183345678248848053562172556351919034759044851) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (5555309553732149092293043796747964878820103747944569431607952262375809669254069344145055720813219448873502633578758613973781206475533228457804087517469330972941 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (5555309553732149092293043796747964878820103747944569431607952262375809669254069344145055720813219448873502633578758613973781206475533228457804087517469330972941 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G020082F02AtanSeries.hi) = N3.frac (5555309553732149092293043796747964878820103747944569431607952262375809669254069344145055720813219448873502633578758613973781206475533228457804087517469330972941) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G020082F02AtanShifted.lo = N3.frac (5555309553591529924864891122467937145947402887169387518225861288702920143875511819460325204449377387985329336180886183345678248848053562172556351919034759044851) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a27c68a05fff2eb8
  have hBridge17 : q11EdgeS002G020082F02AtanShifted.hi = N3.frac (5555309553732149092293043796747964878820103747944569431607952262375809669254069344145055720813219448873502633578758613973781206475533228457804087517469330972941) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7f75bc7ade8cbf77
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (5555309553591529924864891122467937145947402887169387518225861288702920143875511819460325204449377387985329336180886183345678248848053562172556351919034759044851 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (5555309553591529924864891122467937145947402887169387518225861288702920143875511819460325204449377387985329336180886183345678248848053562172556351919034759044851 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G020082F02AtanSeries.lo) = q11EdgeS002G020082F02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (5555309553732149092293043796747964878820103747944569431607952262375809669254069344145055720813219448873502633578758613973781206475533228457804087517469330972941 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (5555309553732149092293043796747964878820103747944569431607952262375809669254069344145055720813219448873502633578758613973781206475533228457804087517469330972941 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G020082F02AtanSeries.hi) = q11EdgeS002G020082F02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G020082F02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_4d0e662b60581090 : q11EdgeS002G020082F02AtanPositive.lo = N3.frac (4526315474870487045214468225909765541933293641568570495453442385623070762279695660719149783732230212132481265285424984918007352673025268331111685953998796572285603178606936807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G020082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_535e09167055eb28 : q11EdgeS002G020082F02AtanPositive.hi = N3.frac (4526315474873169142996626404254138978277461354056968767148805339885046575302194583848846868122950781801400352598731039637941506010390472272665815277425093998117083066777812249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G020082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G020082F02AtanPositive_exact : atanP q11EdgeS002G020082F02AtanMagnitude = q11EdgeS002G020082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G020082F02AtanMagnitude q11EdgeS002G020082F02AtanReduced q11EdgeS002G020082F02AtanShifted q11EdgeS002G020082F02AtanPositive
    q11EdgeS002G020082F02AtanReduced_exact q11EdgeS002G020082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G020082F02AtanMagnitude = N3.frac (6150521673341898460661) (221086807675000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (221086807675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 221086807674999999999 rfl
  have hInt7 : (1 : Int) * 221086807675000000000 < (6150521673341898460661 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5929434865666898460660 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G020082F02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G020082F02AtanShifted.lo = N3.frac (5555309553591529924864891122467937145947402887169387518225861288702920143875511819460325204449377387985329336180886183345678248848053562172556351919034759044851) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a27c68a05fff2eb8
  have hBridge24 : q11EdgeS002G020082F02AtanShifted.hi = N3.frac (5555309553732149092293043796747964878820103747944569431607952262375809669254069344145055720813219448873502633578758613973781206475533228457804087517469330972941) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7f75bc7ade8cbf77
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (5555309553732149092293043796747964878820103747944569431607952262375809669254069344145055720813219448873502633578758613973781206475533228457804087517469330972941 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4526315474870487045214468225909765541933293641568570495453442385623070762279695660719149783732230212132481265285424984918007352673025268331111685953998796572285603178606936807 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G020082F02AtanShifted.hi) = N3.frac (4526315474870487045214468225909765541933293641568570495453442385623070762279695660719149783732230212132481265285424984918007352673025268331111685953998796572285603178606936807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (5555309553591529924864891122467937145947402887169387518225861288702920143875511819460325204449377387985329336180886183345678248848053562172556351919034759044851 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4526315474873169142996626404254138978277461354056968767148805339885046575302194583848846868122950781801400352598731039637941506010390472272665815277425093998117083066777812249 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G020082F02AtanShifted.lo) = N3.frac (4526315474873169142996626404254138978277461354056968767148805339885046575302194583848846868122950781801400352598731039637941506010390472272665815277425093998117083066777812249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G020082F02AtanPositive.lo = N3.frac (4526315474870487045214468225909765541933293641568570495453442385623070762279695660719149783732230212132481265285424984918007352673025268331111685953998796572285603178606936807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4d0e662b60581090
  have hBridge46 : q11EdgeS002G020082F02AtanPositive.hi = N3.frac (4526315474873169142996626404254138978277461354056968767148805339885046575302194583848846868122950781801400352598731039637941506010390472272665815277425093998117083066777812249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_535e09167055eb28
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4526315474870487045214468225909765541933293641568570495453442385623070762279695660719149783732230212132481265285424984918007352673025268331111685953998796572285603178606936807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4526315474870487045214468225909765541933293641568570495453442385623070762279695660719149783732230212132481265285424984918007352673025268331111685953998796572285603178606936807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G020082F02AtanShifted.hi) = q11EdgeS002G020082F02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4526315474873169142996626404254138978277461354056968767148805339885046575302194583848846868122950781801400352598731039637941506010390472272665815277425093998117083066777812249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4526315474873169142996626404254138978277461354056968767148805339885046575302194583848846868122950781801400352598731039637941506010390472272665815277425093998117083066777812249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G020082F02AtanShifted.lo) = q11EdgeS002G020082F02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G020082F02AtanValue_exact : atanI q11EdgeS002G020082F02AtanArgument = q11EdgeS002G020082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G020082F02AtanArgument q11EdgeS002G020082F02AtanMagnitude q11EdgeS002G020082F02AtanPositive q11EdgeS002G020082F02AtanValue
    q11EdgeS002G020082F02AtanMagnitude_exact q11EdgeS002G020082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G020082F02AtanArgument = N3.frac (6150521673341898460661) (221086807675000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (221086807675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 221086807674999999999 rfl
  have hInt7 : (0 : Int) * 221086807675000000000 ≤ (6150521673341898460661 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6150521673341898460661 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G020082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G020082F02AtanPositive.lo = N3.frac (4526315474870487045214468225909765541933293641568570495453442385623070762279695660719149783732230212132481265285424984918007352673025268331111685953998796572285603178606936807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4d0e662b60581090
  have hBridge10 : q11EdgeS002G020082F02AtanPositive.hi = N3.frac (4526315474873169142996626404254138978277461354056968767148805339885046575302194583848846868122950781801400352598731039637941506010390472272665815277425093998117083066777812249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_535e09167055eb28
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1687602763011 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4526315474870487045214468225909765541933293641568570495453442385623070762279695660719149783732230212132481265285424984918007352673025268331111685953998796572285603178606936807 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1870486320482471649255253587918694253337697797176792992358087797910832338640820283474215038816543800201155450579422014903147917112992147864454158340376377280112748749737951232 rfl
  have hInt13 : (4526315474870487045214468225909765541933293641568570495453442385623070762279695660719149783732230212132481265285424984918007352673025268331111685953998796572285603178606936807 : Int) * 1099511627776 < ((1687602763011 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1078511278171162561439629009953289822894275022103404076487409395606974598540151023020122987359863254976078363151096853069055909309196002737289512164892461119887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS002G020082F02AtanPositive.lo) = N3.frac (1687602763011) 1099511627776 := root129_rdn_cert (1687602763011 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1687602763013 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4526315474873169142996626404254138978277461354056968767148805339885046575302194583848846868122950781801400352598731039637941506010390472272665815277425093998117083066777812249 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1870486420143975560293320675637270299166872204650224955225853522701834883000186601222291758879375831313332366040231878433742359451195896877572340075796620985878453218101428223 rfl
  have hInt17 : (4526315474873169142996626404254138978277461354056968767148805339885046575302194583848846868122950781801400352598731039637941506010390472272665815277425093998117083066777812249 : Int) * 1099511627776 ≤ (1687602763013 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1078511178509658650401561922234713777065100614629972113619643670815972054180784705272046267297031223863901447690286989538461466970992253724171330429472217414121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS002G020082F02AtanPositive.hi) = N3.frac (1687602763013) 1099511627776 := root129_rup_cert (1687602763013 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G020082F02AtanValue.lo = N3.frac (1687602763011) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G020082F02AtanValue.hi = N3.frac (1687602763013) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1687602763011 : Int) * 1099511627776 = (1687602763011 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G020082F02AtanPositive.lo) = q11EdgeS002G020082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1687602763013 : Int) * 1099511627776 = (1687602763013 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G020082F02AtanPositive.hi) = q11EdgeS002G020082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G020082F02 : EV := ⟨⟨((3459455919459 : Rat) / 1099511627776), ((864863979897 : Rat) / 274877906944)⟩, ⟨((218265617651 : Rat) / 137438953472), ((873062470617 : Rat) / 549755813888)⟩, ⟨((1687602763011 : Rat) / 1099511627776), ((1687602763013 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G020082F02AtU_exact : edge q11EdgeS002G020082F02U q11EdgeS002G020082Y = q11EdgeS002G020082F02 := by
  refine q11Edge082_exact q11EdgeS002G020082F02U q11EdgeS002G020082Y q11EdgeS002G020082F02LogArgument q11EdgeS002G020082F02AtanArgument q11EdgeS002G020082F02LogValue q11EdgeS002G020082F02AtanValue q11EdgeS002G020082F02
    q11EdgeS002G020082F02LogArgument_exact q11EdgeS002G020082F02AtanArgument_exact q11EdgeS002G020082F02LogValue_exact q11EdgeS002G020082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G020082F02U = N3.frac (6150521673341898460661) (1257456665819175445000) := rfl
  have hBridge5 : q11EdgeS002G020082Y = N3.frac (44217361535000000) (251491333163835089) := rfl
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
  have hInt17 : 0 < (1257456665819175445000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1257456665819175444999 rfl
  have hInt18 : (0 : Int) * 1257456665819175445000 ≤ (6150521673341898460661 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6150521673341898460661 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G020082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (251491333163835089 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 251491333163835088 rfl
  have hInt22 : (0 : Int) * 251491333163835089 ≤ (44217361535000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 44217361535000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G020082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G020082F02LogValue.lo = N3.frac (218265617651) (68719476736) := rfl
  have hBridge25 : q11EdgeS002G020082F02LogValue.hi = N3.frac (873062470617) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (218265617651 : Int) * (137438953472 : Int) = (218265617651 : Int) * 2 * 68719476736 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G020082F02LogValue.lo) = N3.frac (218265617651) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (873062470617 : Int) * (549755813888 : Int) = (873062470617 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G020082F02LogValue.hi) = N3.frac (873062470617) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G020082F02AtanValue.lo = N3.frac (1687602763011) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G020082F02AtanValue.hi = N3.frac (1687602763013) (1099511627776) := rfl
  have hInt38 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((218265617651 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (80826664179 : Int) * 137438953472 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G020082F02LogValue.lo) - (1 : Rat)) = N3.frac (80826664179) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1257456665819175445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (172823528186577906750759895040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (6150521673341898460661 : Int) * (80826664179 : Int) * (172823528186577906750759895040000 : Int) = (497126149816866763530163689362319 : Int) * 1257456665819175445000 * 137438953472 := rfl
  have hBridge47 : (q11EdgeS002G020082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G020082F02LogValue.lo) - (1 : Rat))) = N3.frac (497126149816866763530163689362319) (172823528186577906750759895040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (251491333163835089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4320588204664447668768997376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (44217361535000000 : Int) * (1687602763011 : Int) * (4320588204664447668768997376 : Int) = (1165958460930036127841953125 : Int) * 251491333163835089 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G020082Y * q11EdgeS002G020082F02AtanValue.lo) = N3.frac (1165958460930036127841953125) (4320588204664447668768997376) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (172823528186577906750759895040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4320588204664447668768997376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (172823528186577906750759895040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((497126149816866763530163689362319 : Int) * 4320588204664447668768997376 + (1165958460930036127841953125 : Int) * 172823528186577906750759895040000) * (172823528186577906750759895040000 : Int) = (543764488254068208643841814362319 : Int) * 172823528186577906750759895040000 * 4320588204664447668768997376 := rfl
  have hBridge57 : ((q11EdgeS002G020082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G020082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G020082Y * q11EdgeS002G020082F02AtanValue.lo)) = N3.frac (543764488254068208643841814362319) (172823528186577906750759895040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((873062470617 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (323306656729 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G020082F02LogValue.hi) - (1 : Rat)) = N3.frac (323306656729) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1257456665819175445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (691294112746311627003039580160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (6150521673341898460661 : Int) * (323306656729 : Int) * (691294112746311627003039580160000 : Int) = (1988504599347423835874099437437869 : Int) * 1257456665819175445000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS002G020082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G020082F02LogValue.hi) - (1 : Rat))) = N3.frac (1988504599347423835874099437437869) (691294112746311627003039580160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (251491333163835089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4320588204664447668768997376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (44217361535000000 : Int) * (1687602763013 : Int) * (4320588204664447668768997376 : Int) = (1165958460931417920389921875 : Int) * 251491333163835089 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G020082Y * q11EdgeS002G020082F02AtanValue.hi) = N3.frac (1165958460931417920389921875) (4320588204664447668768997376) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (691294112746311627003039580160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4320588204664447668768997376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (691294112746311627003039580160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((1988504599347423835874099437437869 : Int) * 4320588204664447668768997376 + (1165958460931417920389921875 : Int) * 691294112746311627003039580160000) * (691294112746311627003039580160000 : Int) = (2175057953096450703136486937437869 : Int) * 691294112746311627003039580160000 * 4320588204664447668768997376 := rfl
  have hBridge77 : ((q11EdgeS002G020082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G020082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G020082Y * q11EdgeS002G020082F02AtanValue.hi)) = N3.frac (2175057953096450703136486937437869) (691294112746311627003039580160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (172823528186577906750759895040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (3459455919459 : Int) * 172823528186577906750759895040000 ≤ (543764488254068208643841814362319 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 167893038937270905221045544812544 rfl
  have hInt80 : (543764488254068208643841814362319 : Int) * 1099511627776 < ((3459455919459 : Int)+1) * 172823528186577906750759895040000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4930489249307001529714350227455 rfl
  have hBridge81 : (rdn ((q11EdgeS002G020082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G020082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G020082Y * q11EdgeS002G020082F02AtanValue.lo))) = N3.frac (3459455919459) 1099511627776 := root129_rdn_cert (3459455919459 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (691294112746311627003039580160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((3459455919588 : Int)-1) * 691294112746311627003039580160000 < (2175057953096450703136486937437869 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 342424497468069653901218460729343 rfl
  have hInt84 : (2175057953096450703136486937437869 : Int) * 1099511627776 ≤ (3459455919588 : Int) * 691294112746311627003039580160000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 348869615278241973101821119430656 rfl
  have hBridge85 : (rup ((q11EdgeS002G020082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G020082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G020082Y * q11EdgeS002G020082F02AtanValue.hi))) = N3.frac (3459455919588) 1099511627776 := root129_rup_cert (3459455919588 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G020082F02.g.lo = N3.frac (3459455919459) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3459455919459 : Int) * 1099511627776 = (3459455919459 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G020082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G020082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G020082Y * q11EdgeS002G020082F02AtanValue.lo))) = q11EdgeS002G020082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G020082F02.g.hi = N3.frac (864863979897) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3459455919588 : Int) * 274877906944 = (864863979897 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G020082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G020082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G020082Y * q11EdgeS002G020082F02AtanValue.hi))) = q11EdgeS002G020082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G020082F02.l.lo = N3.frac (218265617651) (137438953472) := rfl
  have hInt97 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (218265617651 : Int) * 137438953472 = (218265617651 : Int) * 137438953472 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G020082F02LogValue.lo) = q11EdgeS002G020082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G020082F02.l.hi = N3.frac (873062470617) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (873062470617 : Int) * 549755813888 = (873062470617 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G020082F02LogValue.hi) = q11EdgeS002G020082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G020082F02.a.lo = N3.frac (1687602763011) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1687602763011 : Int) * 1099511627776 = (1687602763011 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G020082F02AtanValue.lo = q11EdgeS002G020082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G020082F02.a.hi = N3.frac (1687602763013) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1687602763013 : Int) * 1099511627776 = (1687602763013 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G020082F02AtanValue.hi = q11EdgeS002G020082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G020082F02_exact : edge (q11EdgeS002G020082X + frequencyEdge 2) q11EdgeS002G020082Y = q11EdgeS002G020082F02 := by
  rw [q11EdgeS002G020082F02U_exact]
  exact q11EdgeS002G020082F02AtU_exact

end Li2Lean.P0.Q11Data
end
