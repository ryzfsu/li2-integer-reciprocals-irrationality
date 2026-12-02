/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G033.Coordinates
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
def q11EdgeS003G033082E2U : Rat := ((391159439372348063561 : Rat) / 1304339391976398445000)
def q11EdgeS003G033082E2LogArgument : Rat := ((509207213839378497229782284995626496000721 : Rat) / 1701301249461360788202647913398418025000000)
def q11EdgeS003G033082E2AtanArgument : Rat := ((391159439372348063561 : Rat) / 596826194825000000000)
theorem q11EdgeS003G033082E2U_exact : q11EdgeS003G033082X - 2 = q11EdgeS003G033082E2U := by
  have hBridge1 : q11EdgeS003G033082X = N3.frac (2999838223325144953561) (1304339391976398445000) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (1304339391976398445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1304339391976398445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((2999838223325144953561 : Int) * 1 - (2 : Int) * 1304339391976398445000) * (1304339391976398445000 : Int) = (391159439372348063561 : Int) * 1304339391976398445000 * 1 := rfl
  have hBridge7 : (q11EdgeS003G033082X - (2 : Rat)) = N3.frac (391159439372348063561) (1304339391976398445000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G033082E2U = N3.frac (391159439372348063561) (1304339391976398445000) := rfl
  have hInt9 : (1304339391976398445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1304339391976398445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (391159439372348063561 : Int) * 1304339391976398445000 = (391159439372348063561 : Int) * 1304339391976398445000 := rfl
  have hBridge12 : (q11EdgeS003G033082X - (2 : Rat)) = q11EdgeS003G033082E2U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G033082E2LogArgument_exact : q11EdgeS003G033082E2U ^ 2 + q11EdgeS003G033082Y ^ 2 = q11EdgeS003G033082E2LogArgument := by
  have hBridge1 : q11EdgeS003G033082E2U = N3.frac (391159439372348063561) (1304339391976398445000) := rfl
  have hInt2 : (1304339391976398445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1304339391976398445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1701301249461360788202647913398418025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (391159439372348063561 : Int) * (391159439372348063561 : Int) * (1701301249461360788202647913398418025000000 : Int) = (153005707010089640449157284995626496000721 : Int) * 1304339391976398445000 * 1304339391976398445000 := rfl
  have hBridge6 : (q11EdgeS003G033082E2U * q11EdgeS003G033082E2U) = N3.frac (153005707010089640449157284995626496000721) (1701301249461360788202647913398418025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G033082E2U ^ 2) = (q11EdgeS003G033082E2U * q11EdgeS003G033082E2U) := pow_two q11EdgeS003G033082E2U
  have hBridge8 : (q11EdgeS003G033082E2U ^ 2) = N3.frac (153005707010089640449157284995626496000721) (1701301249461360788202647913398418025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G033082Y = N3.frac (119365238965000000) (260867878395279689) := rfl
  have hInt10 : (260867878395279689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (260867878395279689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (68052049978454431528105916535936721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (119365238965000000 : Int) * (119365238965000000 : Int) * (68052049978454431528105916535936721 : Int) = (14248060273171554271225000000000000 : Int) * 260867878395279689 * 260867878395279689 := rfl
  have hBridge14 : (q11EdgeS003G033082Y * q11EdgeS003G033082Y) = N3.frac (14248060273171554271225000000000000) (68052049978454431528105916535936721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G033082Y ^ 2) = (q11EdgeS003G033082Y * q11EdgeS003G033082Y) := pow_two q11EdgeS003G033082Y
  have hBridge16 : (q11EdgeS003G033082Y ^ 2) = N3.frac (14248060273171554271225000000000000) (68052049978454431528105916535936721) := hBridge15.trans hBridge14
  have hInt17 : (1701301249461360788202647913398418025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (68052049978454431528105916535936721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1701301249461360788202647913398418025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((153005707010089640449157284995626496000721 : Int) * 68052049978454431528105916535936721 + (14248060273171554271225000000000000 : Int) * 1701301249461360788202647913398418025000000) * (1701301249461360788202647913398418025000000 : Int) = (509207213839378497229782284995626496000721 : Int) * 1701301249461360788202647913398418025000000 * 68052049978454431528105916535936721 := rfl
  have hBridge21 : ((q11EdgeS003G033082E2U ^ 2) + (q11EdgeS003G033082Y ^ 2)) = N3.frac (509207213839378497229782284995626496000721) (1701301249461360788202647913398418025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G033082E2LogArgument = N3.frac (509207213839378497229782284995626496000721) (1701301249461360788202647913398418025000000) := rfl
  have hInt23 : (1701301249461360788202647913398418025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1701301249461360788202647913398418025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (509207213839378497229782284995626496000721 : Int) * 1701301249461360788202647913398418025000000 = (509207213839378497229782284995626496000721 : Int) * 1701301249461360788202647913398418025000000 := rfl
  have hBridge26 : ((q11EdgeS003G033082E2U ^ 2) + (q11EdgeS003G033082Y ^ 2)) = q11EdgeS003G033082E2LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G033082E2AtanArgument_exact : q11EdgeS003G033082E2U / q11EdgeS003G033082Y = q11EdgeS003G033082E2AtanArgument := by
  have hBridge1 : q11EdgeS003G033082E2U = N3.frac (391159439372348063561) (1304339391976398445000) := rfl
  have hBridge2 : q11EdgeS003G033082Y = N3.frac (119365238965000000) (260867878395279689) := rfl
  have hInt3 : (1304339391976398445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (260867878395279689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (596826194825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (119365238965000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (391159439372348063561 : Int) * 260867878395279689 * (596826194825000000000 : Int) = (391159439372348063561 : Int) * 1304339391976398445000 * (119365238965000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G033082E2U / q11EdgeS003G033082Y) = N3.frac (391159439372348063561) (596826194825000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G033082E2AtanArgument = N3.frac (391159439372348063561) (596826194825000000000) := rfl
  have hInt10 : (596826194825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (596826194825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (391159439372348063561 : Int) * 596826194825000000000 = (391159439372348063561 : Int) * 596826194825000000000 := rfl
  have hBridge13 : (q11EdgeS003G033082E2U / q11EdgeS003G033082Y) = q11EdgeS003G033082E2AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G033082E2LogK : Int := -2
def q11EdgeS003G033082E2LogDown : Rat := ((658177677517 : Rat) / 549755813888)
def q11EdgeS003G033082E2LogUp : Rat := ((1316355355035 : Rat) / 1099511627776)
def q11EdgeS003G033082E2LogY : Rat := ((108421863629 : Rat) / 1207933491405)
theorem q11EdgeS003G033082E2LogK_exact : logRed q11EdgeS003G033082E2LogArgument = q11EdgeS003G033082E2LogK := by
  have hBridge1 : q11EdgeS003G033082E2LogArgument = N3.frac (509207213839378497229782284995626496000721) (1701301249461360788202647913398418025000000) := rfl
  have hInt2 : (1701301249461360788202647913398418025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-534862754548572060962763703371957754370319 : Int) * 509207213839378497229782284995626496000721 + (160086858877205202144187612293360371218525 : Int) * 1701301249461360788202647913398418025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G033082E2LogArgument.num = (509207213839378497229782284995626496000721 : Int) ∧ q11EdgeS003G033082E2LogArgument.den = (1701301249461360788202647913398418025000000 : Nat) := N3.canonical hInt2 (-534862754548572060962763703371957754370319) (160086858877205202144187612293360371218525) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 138 ≤ 509207213839378497229782284995626496000721 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (509207213839378497229782284995626496000721 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 509207213839378497229782284995626496000721 = 138 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1701301249461360788202647913398418025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1701301249461360788202647913398418025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1701301249461360788202647913398418025000000 = 140 := N3.log2 hInt8 hInt9
  have hInt11 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt12 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge13 : ((2 : Rat) ^ 2) = 4 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 4) = N3.frac (1) (4) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-2 : Int) = ((1 : Rat) / 4) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 2 = ((1 : Rat) / 4); rw [hBridge13]
  have hBridge16 : pow2z (-2 : Int) = ((1 : Rat) / 4) := hBridge15
  have hBridge17 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge16.trans hBridge14
  have hInt18 : (1701301249461360788202647913398418025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (425325312365340197050661978349604506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (509207213839378497229782284995626496000721 : Int) * 4 * (425325312365340197050661978349604506250000 : Int) = (509207213839378497229782284995626496000721 : Int) * 1701301249461360788202647913398418025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS003G033082E2LogArgument / pow2z (-2 : Int)) = N3.frac (509207213839378497229782284995626496000721) (425325312365340197050661978349604506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hBridge24 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge25 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4 : Int) * 1 * (3 : Int) = (4 : Int) * 1 * (3 : Int) := rfl
  have hBridge31 : ((4 : Rat) / (3 : Rat)) = N3.frac (4) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge24 hBridge25).trans (N3.div hInt26 hInt29 hInt27 hInt28 hInt30)
  have hBridge32 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge33 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt34 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (2 : Int) * 1 * (3 : Int) = (2 : Int) * 1 * (3 : Int) := rfl
  have hBridge39 : ((2 : Rat) / (3 : Rat)) = N3.frac (2) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge33).trans (N3.div hInt34 hInt37 hInt35 hInt36 hInt38)
  have hInt40 : 0 < (425325312365340197050661978349604506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 425325312365340197050661978349604506249999 rfl
  have hInt41 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt42 : (509207213839378497229782284995626496000721 : Int) * 3 ≤ (4 : Int) * 425325312365340197050661978349604506250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 173679607943225296513301058411538536997837 rfl
  have hBridge43 : (q11EdgeS003G033082E2LogArgument / pow2z (-2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge23, hBridge31] using N3.le hInt40 hInt41 hInt42
  have hInt44 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt45 : 0 < (425325312365340197050661978349604506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 425325312365340197050661978349604506249999 rfl
  have hInt46 : (2 : Int) * 425325312365340197050661978349604506250000 ≤ (509207213839378497229782284995626496000721 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 676971016787455097588022898287670475502163 rfl
  have hBridge47 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G033082E2LogArgument / pow2z (-2 : Int)) := by simpa only [hBridge39, hBridge23] using N3.le hInt44 hInt45 hInt46
  have hInt48 : (138 : Int) - 140 = -2 := rfl
  have he : (Nat.log2 q11EdgeS003G033082E2LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G033082E2LogArgument.den : Int) = -2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 509207213839378497229782284995626496000721 : Int) - (Nat.log2 1701301249461360788202647913398418025000000 : Int)) = -2
    rw [hBridge7, hBridge10]
    exact hInt48
  exact root129_logRed_middle q11EdgeS003G033082E2LogArgument (-2) he hBridge43 hBridge47
theorem q11EdgeS003G033082E2LogDown_exact : rdn (q11EdgeS003G033082E2LogArgument / pow2z q11EdgeS003G033082E2LogK) = q11EdgeS003G033082E2LogDown := by
  have hInt1 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt2 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge3 : ((2 : Rat) ^ 2) = 4 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 4) = N3.frac (1) (4) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-2 : Int) = ((1 : Rat) / 4) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 2 = ((1 : Rat) / 4); rw [hBridge3]
  have hBridge6 : pow2z (-2 : Int) = ((1 : Rat) / 4) := hBridge5
  have hBridge7 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS003G033082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS003G033082E2LogK]
  have hBridge9 : pow2z q11EdgeS003G033082E2LogK = N3.frac (1) (4) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS003G033082E2LogArgument = N3.frac (509207213839378497229782284995626496000721) (1701301249461360788202647913398418025000000) := rfl
  have hInt11 : (1701301249461360788202647913398418025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (425325312365340197050661978349604506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (509207213839378497229782284995626496000721 : Int) * 4 * (425325312365340197050661978349604506250000 : Int) = (509207213839378497229782284995626496000721 : Int) * 1701301249461360788202647913398418025000000 * (1 : Int) := rfl
  have hBridge16 : (q11EdgeS003G033082E2LogArgument / pow2z q11EdgeS003G033082E2LogK) = N3.frac (509207213839378497229782284995626496000721) (425325312365340197050661978349604506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (425325312365340197050661978349604506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt18 : (1316355355034 : Int) * 425325312365340197050661978349604506250000 ≤ (509207213839378497229782284995626496000721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 192420692474958686511568460462878817126496 rfl
  have hInt19 : (509207213839378497229782284995626496000721 : Int) * 1099511627776 < ((1316355355034 : Int)+1) * 425325312365340197050661978349604506250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 232904619890381510539093517886725689123503 rfl
  have hBridge20 : (rdn (q11EdgeS003G033082E2LogArgument / pow2z q11EdgeS003G033082E2LogK)) = N3.frac (1316355355034) 1099511627776 := root129_rdn_cert (1316355355034 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS003G033082E2LogDown = N3.frac (658177677517) (549755813888) := rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1316355355034 : Int) * 549755813888 = (658177677517 : Int) * 1099511627776 := rfl
  have hBridge25 : (rdn (q11EdgeS003G033082E2LogArgument / pow2z q11EdgeS003G033082E2LogK)) = q11EdgeS003G033082E2LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS003G033082E2LogUp_exact : rup (q11EdgeS003G033082E2LogArgument / pow2z q11EdgeS003G033082E2LogK) = q11EdgeS003G033082E2LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge2 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge8 : ((1 : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hInt9 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt10 : (-(-2 : Int)).toNat = 2 := by decide +kernel
  have hInt11 : (2 : Nat) ^ 2 = 4 := rfl
  have hBridge12 : (2 : Rat) ^ 2 = 4 := by exact_mod_cast hInt11
  have hBridge13 : pow2z (-2 : Int) = ((1 : Rat) / (4 : Rat)) := by rw [root129_pow2z_neg _ hInt9, hInt10, hBridge12]
  have hBridge14 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge13.trans hBridge8
  have hBridge15 : pow2z q11EdgeS003G033082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS003G033082E2LogK]
  have hBridge16 : pow2z q11EdgeS003G033082E2LogK = N3.frac (1) (4) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS003G033082E2LogArgument = N3.frac (509207213839378497229782284995626496000721) (1701301249461360788202647913398418025000000) := rfl
  have hInt18 : (1701301249461360788202647913398418025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (425325312365340197050661978349604506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (509207213839378497229782284995626496000721 : Int) * 4 * (425325312365340197050661978349604506250000 : Int) = (509207213839378497229782284995626496000721 : Int) * 1701301249461360788202647913398418025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS003G033082E2LogArgument / pow2z q11EdgeS003G033082E2LogK) = N3.frac (509207213839378497229782284995626496000721) (425325312365340197050661978349604506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (425325312365340197050661978349604506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt25 : ((1316355355035 : Int)-1) * 425325312365340197050661978349604506250000 < (509207213839378497229782284995626496000721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 192420692474958686511568460462878817126495 rfl
  have hInt26 : (509207213839378497229782284995626496000721 : Int) * 1099511627776 ≤ (1316355355035 : Int) * 425325312365340197050661978349604506250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 232904619890381510539093517886725689123504 rfl
  have hBridge27 : (rup (q11EdgeS003G033082E2LogArgument / pow2z q11EdgeS003G033082E2LogK)) = N3.frac (1316355355035) 1099511627776 := root129_rup_cert (1316355355035 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS003G033082E2LogUp = N3.frac (1316355355035) (1099511627776) := rfl
  have hInt29 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1316355355035 : Int) * 1099511627776 = (1316355355035 : Int) * 1099511627776 := rfl
  have hBridge32 : (rup (q11EdgeS003G033082E2LogArgument / pow2z q11EdgeS003G033082E2LogK)) = q11EdgeS003G033082E2LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS003G033082E2LogY_exact : logCoordinate q11EdgeS003G033082E2LogDown = q11EdgeS003G033082E2LogY := by
  have hBridge1 : q11EdgeS003G033082E2LogDown = N3.frac (658177677517) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((658177677517 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (108421863629 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS003G033082E2LogDown - (1 : Rat)) = N3.frac (108421863629) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((658177677517 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1207933491405 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS003G033082E2LogDown + (1 : Rat)) = N3.frac (1207933491405) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1207933491405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1207933491405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (108421863629 : Int) * 549755813888 * (1207933491405 : Int) = (108421863629 : Int) * 549755813888 * (1207933491405 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G033082E2LogDown - (1 : Rat)) / (q11EdgeS003G033082E2LogDown + (1 : Rat))) = N3.frac (108421863629) (1207933491405) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G033082E2LogDown = ((q11EdgeS003G033082E2LogDown - (1 : Rat)) / (q11EdgeS003G033082E2LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G033082E2LogDown = N3.frac (108421863629) (1207933491405) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G033082E2LogY = N3.frac (108421863629) (1207933491405) := rfl
  have hInt23 : (1207933491405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1207933491405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (108421863629 : Int) * 1207933491405 = (108421863629 : Int) * 1207933491405 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G033082E2LogDown = q11EdgeS003G033082E2LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G033082E2LogH0 : Rat := ((170204128963709418721917434719805594743240246289748341696037551112417916282027259327219615444626028536983104889089580588244 : Rat) / 169746058260101621582263974509111751104702946603461922923016526567014486374315859893846561504996967113046719828814052734375)
def q11EdgeS003G033082E2LogH1 : Rat := ((38967162354512633305193142699417537039198347503193338461359072387799991147126473266970081075723109 : Rat) / 116335872842714963084849607592131190231560817012475236406325057288488260196409058056241233718359375)
def q11EdgeS003G033082E2LogH2 : Rat := ((16038558385009813594866149852826592944863999272403027114341394800345534624 : Rat) / 79731072690584446848843522739179609583257565056391034586085876187694984375)
def q11EdgeS003G033082E2LogH3 : Rat := ((7855507121446010717032234522175195401882771531789 : Rat) / 54643884100873393647637660439792017500880205649375)
def q11EdgeS003G033082E2LogH4 : Rat := ((598367934105617576113372 : Rat) / 5350045505412201765871425)
def q11EdgeS003G033082E2LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G033082E2LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G033082E2LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G033082E2LogP1 : Rat := ((11755300512785473049641 : Rat) / 1459103319657873208874025)
def q11EdgeS003G033082E2LogP2 : Rat := ((138187090145894405629831065344096332850228881 : Rat) / 2128982497436625726531337419732156526008319700625)
def q11EdgeS003G033082E2LogP3 : Rat := ((1624430771652364896316200263318585563991085277735640960863924881721 : Rat) / 3106405429503290136967929457370634139607437599599650698159189981338765625)
def q11EdgeS003G033082E2LogP4 : Rat := ((19095671882989546743817121817082724286962350158904118096332179508952033348018134086512161 : Rat) / 4532566474391492068240893802290825593437434429057476743103573660590451695963989274918489625390625)
def q11EdgeS003G033082E2LogP5 : Rat := ((224475361478090158557117041123709275191738512563345555212185053695299398654859449306316793761829592825703184201 : Rat) / 6613482789354608633075219786069289004079335581953061932065578957156408560038280255604411487207674043365456616707041015625)
def q11EdgeS003G033082E2LogP6 : Rat := ((2638775331891097664418100465011672652577002968840746992090483455789317849970047550766569715393492312562097702894611985576643839921841 : Rat) / 9649754692447520468931960292499521106312408927854517074887887822730659982167264193184239178271435303390696914621605763137949047929168398681640625)
theorem q11EdgeS003G033082E2LogH6_exact : hsum (q11EdgeS003G033082E2LogY ^ 2) 6 0 = q11EdgeS003G033082E2LogH6 := by
  have hBridge1 : q11EdgeS003G033082E2LogY = N3.frac (108421863629) (1207933491405) := rfl
  have hInt2 : (1207933491405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1207933491405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1459103319657873208874025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (108421863629 : Int) * (108421863629 : Int) * (1459103319657873208874025 : Int) = (11755300512785473049641 : Int) * 1207933491405 * 1207933491405 := rfl
  have hBridge6 : (q11EdgeS003G033082E2LogY * q11EdgeS003G033082E2LogY) = N3.frac (11755300512785473049641) (1459103319657873208874025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G033082E2LogY ^ 2) = (q11EdgeS003G033082E2LogY * q11EdgeS003G033082E2LogY) := pow_two q11EdgeS003G033082E2LogY
  have hBridge8 : (q11EdgeS003G033082E2LogY ^ 2) = N3.frac (11755300512785473049641) (1459103319657873208874025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G033082E2LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G033082E2LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G033082E2LogH5_exact : hsum (q11EdgeS003G033082E2LogY ^ 2) 5 1 = q11EdgeS003G033082E2LogH5 := by
  have hBridge1 : q11EdgeS003G033082E2LogY = N3.frac (108421863629) (1207933491405) := rfl
  have hInt2 : (1207933491405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1207933491405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1459103319657873208874025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (108421863629 : Int) * (108421863629 : Int) * (1459103319657873208874025 : Int) = (11755300512785473049641 : Int) * 1207933491405 * 1207933491405 := rfl
  have hBridge6 : (q11EdgeS003G033082E2LogY * q11EdgeS003G033082E2LogY) = N3.frac (11755300512785473049641) (1459103319657873208874025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G033082E2LogY ^ 2) = (q11EdgeS003G033082E2LogY * q11EdgeS003G033082E2LogY) := pow_two q11EdgeS003G033082E2LogY
  have hBridge8 : (q11EdgeS003G033082E2LogY ^ 2) = N3.frac (11755300512785473049641) (1459103319657873208874025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G033082E2LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G033082E2LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1459103319657873208874025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (11755300512785473049641 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1459103319657873208874025 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G033082E2LogY ^ 2) * q11EdgeS003G033082E2LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G033082E2LogY ^ 2) * q11EdgeS003G033082E2LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G033082E2LogY ^ 2) * q11EdgeS003G033082E2LogH6)) = q11EdgeS003G033082E2LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G033082E2LogY ^ 2) 5 0 q11EdgeS003G033082E2LogH6 q11EdgeS003G033082E2LogH5 q11EdgeS003G033082E2LogH6_exact hBridge32
theorem q11EdgeS003G033082E2LogH4_exact : hsum (q11EdgeS003G033082E2LogY ^ 2) 4 2 = q11EdgeS003G033082E2LogH4 := by
  have hBridge1 : q11EdgeS003G033082E2LogY = N3.frac (108421863629) (1207933491405) := rfl
  have hInt2 : (1207933491405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1207933491405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1459103319657873208874025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (108421863629 : Int) * (108421863629 : Int) * (1459103319657873208874025 : Int) = (11755300512785473049641 : Int) * 1207933491405 * 1207933491405 := rfl
  have hBridge6 : (q11EdgeS003G033082E2LogY * q11EdgeS003G033082E2LogY) = N3.frac (11755300512785473049641) (1459103319657873208874025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G033082E2LogY ^ 2) = (q11EdgeS003G033082E2LogY * q11EdgeS003G033082E2LogY) := pow_two q11EdgeS003G033082E2LogY
  have hBridge8 : (q11EdgeS003G033082E2LogY ^ 2) = N3.frac (11755300512785473049641) (1459103319657873208874025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G033082E2LogH4 = N3.frac (598367934105617576113372) (5350045505412201765871425) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G033082E2LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1459103319657873208874025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (16050136516236605297614275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (11755300512785473049641 : Int) * (1 : Int) * (16050136516236605297614275 : Int) = (11755300512785473049641 : Int) * 1459103319657873208874025 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G033082E2LogY ^ 2) * q11EdgeS003G033082E2LogH5) = N3.frac (11755300512785473049641) (16050136516236605297614275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (16050136516236605297614275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5350045505412201765871425 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 16050136516236605297614275 + (11755300512785473049641 : Int) * 9) * (5350045505412201765871425 : Int) = (598367934105617576113372 : Int) * 9 * 16050136516236605297614275 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G033082E2LogY ^ 2) * q11EdgeS003G033082E2LogH5)) = N3.frac (598367934105617576113372) (5350045505412201765871425) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5350045505412201765871425 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5350045505412201765871425 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (598367934105617576113372 : Int) * 5350045505412201765871425 = (598367934105617576113372 : Int) * 5350045505412201765871425 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G033082E2LogY ^ 2) * q11EdgeS003G033082E2LogH5)) = q11EdgeS003G033082E2LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G033082E2LogY ^ 2) 4 1 q11EdgeS003G033082E2LogH5 q11EdgeS003G033082E2LogH4 q11EdgeS003G033082E2LogH5_exact hBridge32
theorem q11EdgeS003G033082E2LogH3_exact : hsum (q11EdgeS003G033082E2LogY ^ 2) 3 3 = q11EdgeS003G033082E2LogH3 := by
  have hBridge1 : q11EdgeS003G033082E2LogY = N3.frac (108421863629) (1207933491405) := rfl
  have hInt2 : (1207933491405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1207933491405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1459103319657873208874025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (108421863629 : Int) * (108421863629 : Int) * (1459103319657873208874025 : Int) = (11755300512785473049641 : Int) * 1207933491405 * 1207933491405 := rfl
  have hBridge6 : (q11EdgeS003G033082E2LogY * q11EdgeS003G033082E2LogY) = N3.frac (11755300512785473049641) (1459103319657873208874025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G033082E2LogY ^ 2) = (q11EdgeS003G033082E2LogY * q11EdgeS003G033082E2LogY) := pow_two q11EdgeS003G033082E2LogY
  have hBridge8 : (q11EdgeS003G033082E2LogY ^ 2) = N3.frac (11755300512785473049641) (1459103319657873208874025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G033082E2LogH3 = N3.frac (7855507121446010717032234522175195401882771531789) (54643884100873393647637660439792017500880205649375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G033082E2LogH4 = N3.frac (598367934105617576113372) (5350045505412201765871425) := rfl
  have hInt19 : (1459103319657873208874025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5350045505412201765871425 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7806269157267627663948237205684573928697172235625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (11755300512785473049641 : Int) * (598367934105617576113372 : Int) * (7806269157267627663948237205684573928697172235625 : Int) = (7033994882626150440571045212945924740799899452 : Int) * 1459103319657873208874025 * 5350045505412201765871425 := rfl
  have hBridge23 : ((q11EdgeS003G033082E2LogY ^ 2) * q11EdgeS003G033082E2LogH4) = N3.frac (7033994882626150440571045212945924740799899452) (7806269157267627663948237205684573928697172235625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7806269157267627663948237205684573928697172235625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (54643884100873393647637660439792017500880205649375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7806269157267627663948237205684573928697172235625 + (7033994882626150440571045212945924740799899452 : Int) * 7) * (54643884100873393647637660439792017500880205649375 : Int) = (7855507121446010717032234522175195401882771531789 : Int) * 7 * 7806269157267627663948237205684573928697172235625 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G033082E2LogY ^ 2) * q11EdgeS003G033082E2LogH4)) = N3.frac (7855507121446010717032234522175195401882771531789) (54643884100873393647637660439792017500880205649375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (54643884100873393647637660439792017500880205649375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (54643884100873393647637660439792017500880205649375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7855507121446010717032234522175195401882771531789 : Int) * 54643884100873393647637660439792017500880205649375 = (7855507121446010717032234522175195401882771531789 : Int) * 54643884100873393647637660439792017500880205649375 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G033082E2LogY ^ 2) * q11EdgeS003G033082E2LogH4)) = q11EdgeS003G033082E2LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G033082E2LogY ^ 2) 3 2 q11EdgeS003G033082E2LogH4 q11EdgeS003G033082E2LogH3 q11EdgeS003G033082E2LogH4_exact hBridge32
theorem q11EdgeS003G033082E2LogH2_exact : hsum (q11EdgeS003G033082E2LogY ^ 2) 2 4 = q11EdgeS003G033082E2LogH2 := by
  have hBridge1 : q11EdgeS003G033082E2LogY = N3.frac (108421863629) (1207933491405) := rfl
  have hInt2 : (1207933491405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1207933491405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1459103319657873208874025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (108421863629 : Int) * (108421863629 : Int) * (1459103319657873208874025 : Int) = (11755300512785473049641 : Int) * 1207933491405 * 1207933491405 := rfl
  have hBridge6 : (q11EdgeS003G033082E2LogY * q11EdgeS003G033082E2LogY) = N3.frac (11755300512785473049641) (1459103319657873208874025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G033082E2LogY ^ 2) = (q11EdgeS003G033082E2LogY * q11EdgeS003G033082E2LogY) := pow_two q11EdgeS003G033082E2LogY
  have hBridge8 : (q11EdgeS003G033082E2LogY ^ 2) = N3.frac (11755300512785473049641) (1459103319657873208874025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G033082E2LogH2 = N3.frac (16038558385009813594866149852826592944863999272403027114341394800345534624) (79731072690584446848843522739179609583257565056391034586085876187694984375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G033082E2LogH3 = N3.frac (7855507121446010717032234522175195401882771531789) (54643884100873393647637660439792017500880205649375) := rfl
  have hInt19 : (1459103319657873208874025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (54643884100873393647637660439792017500880205649375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (79731072690584446848843522739179609583257565056391034586085876187694984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (11755300512785473049641 : Int) * (7855507121446010717032234522175195401882771531789 : Int) * (79731072690584446848843522739179609583257565056391034586085876187694984375 : Int) = (92343846892924225097445304990671028212486261124820197124219562806537749 : Int) * 1459103319657873208874025 * 54643884100873393647637660439792017500880205649375 := rfl
  have hBridge23 : ((q11EdgeS003G033082E2LogY ^ 2) * q11EdgeS003G033082E2LogH3) = N3.frac (92343846892924225097445304990671028212486261124820197124219562806537749) (79731072690584446848843522739179609583257565056391034586085876187694984375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (79731072690584446848843522739179609583257565056391034586085876187694984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (79731072690584446848843522739179609583257565056391034586085876187694984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 79731072690584446848843522739179609583257565056391034586085876187694984375 + (92343846892924225097445304990671028212486261124820197124219562806537749 : Int) * 5) * (79731072690584446848843522739179609583257565056391034586085876187694984375 : Int) = (16038558385009813594866149852826592944863999272403027114341394800345534624 : Int) * 5 * 79731072690584446848843522739179609583257565056391034586085876187694984375 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G033082E2LogY ^ 2) * q11EdgeS003G033082E2LogH3)) = N3.frac (16038558385009813594866149852826592944863999272403027114341394800345534624) (79731072690584446848843522739179609583257565056391034586085876187694984375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (79731072690584446848843522739179609583257565056391034586085876187694984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (79731072690584446848843522739179609583257565056391034586085876187694984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (16038558385009813594866149852826592944863999272403027114341394800345534624 : Int) * 79731072690584446848843522739179609583257565056391034586085876187694984375 = (16038558385009813594866149852826592944863999272403027114341394800345534624 : Int) * 79731072690584446848843522739179609583257565056391034586085876187694984375 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G033082E2LogY ^ 2) * q11EdgeS003G033082E2LogH3)) = q11EdgeS003G033082E2LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G033082E2LogY ^ 2) 2 3 q11EdgeS003G033082E2LogH3 q11EdgeS003G033082E2LogH2 q11EdgeS003G033082E2LogH3_exact hBridge32
theorem q11EdgeS003G033082E2LogH1_exact : hsum (q11EdgeS003G033082E2LogY ^ 2) 1 5 = q11EdgeS003G033082E2LogH1 := by
  have hBridge1 : q11EdgeS003G033082E2LogY = N3.frac (108421863629) (1207933491405) := rfl
  have hInt2 : (1207933491405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1207933491405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1459103319657873208874025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (108421863629 : Int) * (108421863629 : Int) * (1459103319657873208874025 : Int) = (11755300512785473049641 : Int) * 1207933491405 * 1207933491405 := rfl
  have hBridge6 : (q11EdgeS003G033082E2LogY * q11EdgeS003G033082E2LogY) = N3.frac (11755300512785473049641) (1459103319657873208874025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G033082E2LogY ^ 2) = (q11EdgeS003G033082E2LogY * q11EdgeS003G033082E2LogY) := pow_two q11EdgeS003G033082E2LogY
  have hBridge8 : (q11EdgeS003G033082E2LogY ^ 2) = N3.frac (11755300512785473049641) (1459103319657873208874025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G033082E2LogH1 = N3.frac (38967162354512633305193142699417537039198347503193338461359072387799991147126473266970081075723109) (116335872842714963084849607592131190231560817012475236406325057288488260196409058056241233718359375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G033082E2LogH2 = N3.frac (16038558385009813594866149852826592944863999272403027114341394800345534624) (79731072690584446848843522739179609583257565056391034586085876187694984375) := rfl
  have hInt19 : (1459103319657873208874025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (79731072690584446848843522739179609583257565056391034586085876187694984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (116335872842714963084849607592131190231560817012475236406325057288488260196409058056241233718359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (11755300512785473049641 : Int) * (16038558385009813594866149852826592944863999272403027114341394800345534624 : Int) * (116335872842714963084849607592131190231560817012475236406325057288488260196409058056241233718359375 : Int) = (188538073607645610243273502040473628678075165701592992584053291637237748323453914889669836269984 : Int) * 1459103319657873208874025 * 79731072690584446848843522739179609583257565056391034586085876187694984375 := rfl
  have hBridge23 : ((q11EdgeS003G033082E2LogY ^ 2) * q11EdgeS003G033082E2LogH2) = N3.frac (188538073607645610243273502040473628678075165701592992584053291637237748323453914889669836269984) (116335872842714963084849607592131190231560817012475236406325057288488260196409058056241233718359375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (116335872842714963084849607592131190231560817012475236406325057288488260196409058056241233718359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (116335872842714963084849607592131190231560817012475236406325057288488260196409058056241233718359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 116335872842714963084849607592131190231560817012475236406325057288488260196409058056241233718359375 + (188538073607645610243273502040473628678075165701592992584053291637237748323453914889669836269984 : Int) * 3) * (116335872842714963084849607592131190231560817012475236406325057288488260196409058056241233718359375 : Int) = (38967162354512633305193142699417537039198347503193338461359072387799991147126473266970081075723109 : Int) * 3 * 116335872842714963084849607592131190231560817012475236406325057288488260196409058056241233718359375 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G033082E2LogY ^ 2) * q11EdgeS003G033082E2LogH2)) = N3.frac (38967162354512633305193142699417537039198347503193338461359072387799991147126473266970081075723109) (116335872842714963084849607592131190231560817012475236406325057288488260196409058056241233718359375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (116335872842714963084849607592131190231560817012475236406325057288488260196409058056241233718359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (116335872842714963084849607592131190231560817012475236406325057288488260196409058056241233718359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (38967162354512633305193142699417537039198347503193338461359072387799991147126473266970081075723109 : Int) * 116335872842714963084849607592131190231560817012475236406325057288488260196409058056241233718359375 = (38967162354512633305193142699417537039198347503193338461359072387799991147126473266970081075723109 : Int) * 116335872842714963084849607592131190231560817012475236406325057288488260196409058056241233718359375 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G033082E2LogY ^ 2) * q11EdgeS003G033082E2LogH2)) = q11EdgeS003G033082E2LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G033082E2LogY ^ 2) 1 4 q11EdgeS003G033082E2LogH2 q11EdgeS003G033082E2LogH1 q11EdgeS003G033082E2LogH2_exact hBridge32
theorem q11EdgeS003G033082E2LogH0_exact : hsum (q11EdgeS003G033082E2LogY ^ 2) 0 6 = q11EdgeS003G033082E2LogH0 := by
  have hBridge1 : q11EdgeS003G033082E2LogY = N3.frac (108421863629) (1207933491405) := rfl
  have hInt2 : (1207933491405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1207933491405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1459103319657873208874025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (108421863629 : Int) * (108421863629 : Int) * (1459103319657873208874025 : Int) = (11755300512785473049641 : Int) * 1207933491405 * 1207933491405 := rfl
  have hBridge6 : (q11EdgeS003G033082E2LogY * q11EdgeS003G033082E2LogY) = N3.frac (11755300512785473049641) (1459103319657873208874025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G033082E2LogY ^ 2) = (q11EdgeS003G033082E2LogY * q11EdgeS003G033082E2LogY) := pow_two q11EdgeS003G033082E2LogY
  have hBridge8 : (q11EdgeS003G033082E2LogY ^ 2) = N3.frac (11755300512785473049641) (1459103319657873208874025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G033082E2LogH0 = N3.frac (170204128963709418721917434719805594743240246289748341696037551112417916282027259327219615444626028536983104889089580588244) (169746058260101621582263974509111751104702946603461922923016526567014486374315859893846561504996967113046719828814052734375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G033082E2LogH1 = N3.frac (38967162354512633305193142699417537039198347503193338461359072387799991147126473266970081075723109) (116335872842714963084849607592131190231560817012475236406325057288488260196409058056241233718359375) := rfl
  have hInt19 : (1459103319657873208874025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (116335872842714963084849607592131190231560817012475236406325057288488260196409058056241233718359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (169746058260101621582263974509111751104702946603461922923016526567014486374315859893846561504996967113046719828814052734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (11755300512785473049641 : Int) * (38967162354512633305193142699417537039198347503193338461359072387799991147126473266970081075723109 : Int) * (169746058260101621582263974509111751104702946603461922923016526567014486374315859893846561504996967113046719828814052734375 : Int) = (458070703607797139653460210693843638537299686286418773021024545403429907711399433373053939629061423936385060275527853869 : Int) * 1459103319657873208874025 * 116335872842714963084849607592131190231560817012475236406325057288488260196409058056241233718359375 := rfl
  have hBridge23 : ((q11EdgeS003G033082E2LogY ^ 2) * q11EdgeS003G033082E2LogH1) = N3.frac (458070703607797139653460210693843638537299686286418773021024545403429907711399433373053939629061423936385060275527853869) (169746058260101621582263974509111751104702946603461922923016526567014486374315859893846561504996967113046719828814052734375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (169746058260101621582263974509111751104702946603461922923016526567014486374315859893846561504996967113046719828814052734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (169746058260101621582263974509111751104702946603461922923016526567014486374315859893846561504996967113046719828814052734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 169746058260101621582263974509111751104702946603461922923016526567014486374315859893846561504996967113046719828814052734375 + (458070703607797139653460210693843638537299686286418773021024545403429907711399433373053939629061423936385060275527853869 : Int) * 1) * (169746058260101621582263974509111751104702946603461922923016526567014486374315859893846561504996967113046719828814052734375 : Int) = (170204128963709418721917434719805594743240246289748341696037551112417916282027259327219615444626028536983104889089580588244 : Int) * 1 * 169746058260101621582263974509111751104702946603461922923016526567014486374315859893846561504996967113046719828814052734375 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G033082E2LogY ^ 2) * q11EdgeS003G033082E2LogH1)) = N3.frac (170204128963709418721917434719805594743240246289748341696037551112417916282027259327219615444626028536983104889089580588244) (169746058260101621582263974509111751104702946603461922923016526567014486374315859893846561504996967113046719828814052734375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (169746058260101621582263974509111751104702946603461922923016526567014486374315859893846561504996967113046719828814052734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (169746058260101621582263974509111751104702946603461922923016526567014486374315859893846561504996967113046719828814052734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (170204128963709418721917434719805594743240246289748341696037551112417916282027259327219615444626028536983104889089580588244 : Int) * 169746058260101621582263974509111751104702946603461922923016526567014486374315859893846561504996967113046719828814052734375 = (170204128963709418721917434719805594743240246289748341696037551112417916282027259327219615444626028536983104889089580588244 : Int) * 169746058260101621582263974509111751104702946603461922923016526567014486374315859893846561504996967113046719828814052734375 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G033082E2LogY ^ 2) * q11EdgeS003G033082E2LogH1)) = q11EdgeS003G033082E2LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G033082E2LogY ^ 2) 0 5 q11EdgeS003G033082E2LogH1 q11EdgeS003G033082E2LogH0 q11EdgeS003G033082E2LogH1_exact hBridge32
theorem q11EdgeS003G033082E2LogP0_exact : (q11EdgeS003G033082E2LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G033082E2LogP0 := by
  have hBridge1 : q11EdgeS003G033082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G033082E2LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G033082E2LogP1_exact : (q11EdgeS003G033082E2LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G033082E2LogP1 := by
  have hBridge1 : q11EdgeS003G033082E2LogP1 = N3.frac (11755300512785473049641) (1459103319657873208874025) := rfl
  have hBridge2 : q11EdgeS003G033082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G033082E2LogY = N3.frac (108421863629) (1207933491405) := rfl
  have hInt4 : (1207933491405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1207933491405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1459103319657873208874025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (108421863629 : Int) * (108421863629 : Int) * (1459103319657873208874025 : Int) = (11755300512785473049641 : Int) * 1207933491405 * 1207933491405 := rfl
  have hBridge8 : (q11EdgeS003G033082E2LogY * q11EdgeS003G033082E2LogY) = N3.frac (11755300512785473049641) (1459103319657873208874025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G033082E2LogY ^ 2) = (q11EdgeS003G033082E2LogY * q11EdgeS003G033082E2LogY) := pow_two q11EdgeS003G033082E2LogY
  have hBridge10 : (q11EdgeS003G033082E2LogY ^ 2) = N3.frac (11755300512785473049641) (1459103319657873208874025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1459103319657873208874025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1459103319657873208874025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (11755300512785473049641 : Int) * (1459103319657873208874025 : Int) = (11755300512785473049641 : Int) * 1 * 1459103319657873208874025 := rfl
  have hBridge15 : (q11EdgeS003G033082E2LogP0 * (q11EdgeS003G033082E2LogY ^ 2)) = N3.frac (11755300512785473049641) (1459103319657873208874025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1459103319657873208874025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1459103319657873208874025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (11755300512785473049641 : Int) * 1459103319657873208874025 = (11755300512785473049641 : Int) * 1459103319657873208874025 := rfl
  have hBridge19 : (q11EdgeS003G033082E2LogP0 * (q11EdgeS003G033082E2LogY ^ 2)) = q11EdgeS003G033082E2LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G033082E2LogY ^ 2) 0 q11EdgeS003G033082E2LogP0 q11EdgeS003G033082E2LogP1 q11EdgeS003G033082E2LogP0_exact hBridge19
theorem q11EdgeS003G033082E2LogP2_exact : (q11EdgeS003G033082E2LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G033082E2LogP2 := by
  have hBridge1 : q11EdgeS003G033082E2LogP2 = N3.frac (138187090145894405629831065344096332850228881) (2128982497436625726531337419732156526008319700625) := rfl
  have hBridge2 : q11EdgeS003G033082E2LogP1 = N3.frac (11755300512785473049641) (1459103319657873208874025) := rfl
  have hBridge3 : q11EdgeS003G033082E2LogY = N3.frac (108421863629) (1207933491405) := rfl
  have hInt4 : (1207933491405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1207933491405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1459103319657873208874025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (108421863629 : Int) * (108421863629 : Int) * (1459103319657873208874025 : Int) = (11755300512785473049641 : Int) * 1207933491405 * 1207933491405 := rfl
  have hBridge8 : (q11EdgeS003G033082E2LogY * q11EdgeS003G033082E2LogY) = N3.frac (11755300512785473049641) (1459103319657873208874025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G033082E2LogY ^ 2) = (q11EdgeS003G033082E2LogY * q11EdgeS003G033082E2LogY) := pow_two q11EdgeS003G033082E2LogY
  have hBridge10 : (q11EdgeS003G033082E2LogY ^ 2) = N3.frac (11755300512785473049641) (1459103319657873208874025) := hBridge9.trans hBridge8
  have hInt11 : (1459103319657873208874025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1459103319657873208874025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2128982497436625726531337419732156526008319700625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11755300512785473049641 : Int) * (11755300512785473049641 : Int) * (2128982497436625726531337419732156526008319700625 : Int) = (138187090145894405629831065344096332850228881 : Int) * 1459103319657873208874025 * 1459103319657873208874025 := rfl
  have hBridge15 : (q11EdgeS003G033082E2LogP1 * (q11EdgeS003G033082E2LogY ^ 2)) = N3.frac (138187090145894405629831065344096332850228881) (2128982497436625726531337419732156526008319700625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2128982497436625726531337419732156526008319700625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2128982497436625726531337419732156526008319700625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (138187090145894405629831065344096332850228881 : Int) * 2128982497436625726531337419732156526008319700625 = (138187090145894405629831065344096332850228881 : Int) * 2128982497436625726531337419732156526008319700625 := rfl
  have hBridge19 : (q11EdgeS003G033082E2LogP1 * (q11EdgeS003G033082E2LogY ^ 2)) = q11EdgeS003G033082E2LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G033082E2LogY ^ 2) 1 q11EdgeS003G033082E2LogP1 q11EdgeS003G033082E2LogP2 q11EdgeS003G033082E2LogP1_exact hBridge19
theorem q11EdgeS003G033082E2LogP3_exact : (q11EdgeS003G033082E2LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G033082E2LogP3 := by
  have hBridge1 : q11EdgeS003G033082E2LogP3 = N3.frac (1624430771652364896316200263318585563991085277735640960863924881721) (3106405429503290136967929457370634139607437599599650698159189981338765625) := rfl
  have hBridge2 : q11EdgeS003G033082E2LogP2 = N3.frac (138187090145894405629831065344096332850228881) (2128982497436625726531337419732156526008319700625) := rfl
  have hBridge3 : q11EdgeS003G033082E2LogY = N3.frac (108421863629) (1207933491405) := rfl
  have hInt4 : (1207933491405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1207933491405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1459103319657873208874025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (108421863629 : Int) * (108421863629 : Int) * (1459103319657873208874025 : Int) = (11755300512785473049641 : Int) * 1207933491405 * 1207933491405 := rfl
  have hBridge8 : (q11EdgeS003G033082E2LogY * q11EdgeS003G033082E2LogY) = N3.frac (11755300512785473049641) (1459103319657873208874025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G033082E2LogY ^ 2) = (q11EdgeS003G033082E2LogY * q11EdgeS003G033082E2LogY) := pow_two q11EdgeS003G033082E2LogY
  have hBridge10 : (q11EdgeS003G033082E2LogY ^ 2) = N3.frac (11755300512785473049641) (1459103319657873208874025) := hBridge9.trans hBridge8
  have hInt11 : (2128982497436625726531337419732156526008319700625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1459103319657873208874025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3106405429503290136967929457370634139607437599599650698159189981338765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (138187090145894405629831065344096332850228881 : Int) * (11755300512785473049641 : Int) * (3106405429503290136967929457370634139607437599599650698159189981338765625 : Int) = (1624430771652364896316200263318585563991085277735640960863924881721 : Int) * 2128982497436625726531337419732156526008319700625 * 1459103319657873208874025 := rfl
  have hBridge15 : (q11EdgeS003G033082E2LogP2 * (q11EdgeS003G033082E2LogY ^ 2)) = N3.frac (1624430771652364896316200263318585563991085277735640960863924881721) (3106405429503290136967929457370634139607437599599650698159189981338765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3106405429503290136967929457370634139607437599599650698159189981338765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3106405429503290136967929457370634139607437599599650698159189981338765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1624430771652364896316200263318585563991085277735640960863924881721 : Int) * 3106405429503290136967929457370634139607437599599650698159189981338765625 = (1624430771652364896316200263318585563991085277735640960863924881721 : Int) * 3106405429503290136967929457370634139607437599599650698159189981338765625 := rfl
  have hBridge19 : (q11EdgeS003G033082E2LogP2 * (q11EdgeS003G033082E2LogY ^ 2)) = q11EdgeS003G033082E2LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G033082E2LogY ^ 2) 2 q11EdgeS003G033082E2LogP2 q11EdgeS003G033082E2LogP3 q11EdgeS003G033082E2LogP2_exact hBridge19
theorem q11EdgeS003G033082E2LogP4_exact : (q11EdgeS003G033082E2LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G033082E2LogP4 := by
  have hBridge1 : q11EdgeS003G033082E2LogP4 = N3.frac (19095671882989546743817121817082724286962350158904118096332179508952033348018134086512161) (4532566474391492068240893802290825593437434429057476743103573660590451695963989274918489625390625) := rfl
  have hBridge2 : q11EdgeS003G033082E2LogP3 = N3.frac (1624430771652364896316200263318585563991085277735640960863924881721) (3106405429503290136967929457370634139607437599599650698159189981338765625) := rfl
  have hBridge3 : q11EdgeS003G033082E2LogY = N3.frac (108421863629) (1207933491405) := rfl
  have hInt4 : (1207933491405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1207933491405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1459103319657873208874025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (108421863629 : Int) * (108421863629 : Int) * (1459103319657873208874025 : Int) = (11755300512785473049641 : Int) * 1207933491405 * 1207933491405 := rfl
  have hBridge8 : (q11EdgeS003G033082E2LogY * q11EdgeS003G033082E2LogY) = N3.frac (11755300512785473049641) (1459103319657873208874025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G033082E2LogY ^ 2) = (q11EdgeS003G033082E2LogY * q11EdgeS003G033082E2LogY) := pow_two q11EdgeS003G033082E2LogY
  have hBridge10 : (q11EdgeS003G033082E2LogY ^ 2) = N3.frac (11755300512785473049641) (1459103319657873208874025) := hBridge9.trans hBridge8
  have hInt11 : (3106405429503290136967929457370634139607437599599650698159189981338765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1459103319657873208874025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4532566474391492068240893802290825593437434429057476743103573660590451695963989274918489625390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1624430771652364896316200263318585563991085277735640960863924881721 : Int) * (11755300512785473049641 : Int) * (4532566474391492068240893802290825593437434429057476743103573660590451695963989274918489625390625 : Int) = (19095671882989546743817121817082724286962350158904118096332179508952033348018134086512161 : Int) * 3106405429503290136967929457370634139607437599599650698159189981338765625 * 1459103319657873208874025 := rfl
  have hBridge15 : (q11EdgeS003G033082E2LogP3 * (q11EdgeS003G033082E2LogY ^ 2)) = N3.frac (19095671882989546743817121817082724286962350158904118096332179508952033348018134086512161) (4532566474391492068240893802290825593437434429057476743103573660590451695963989274918489625390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4532566474391492068240893802290825593437434429057476743103573660590451695963989274918489625390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4532566474391492068240893802290825593437434429057476743103573660590451695963989274918489625390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (19095671882989546743817121817082724286962350158904118096332179508952033348018134086512161 : Int) * 4532566474391492068240893802290825593437434429057476743103573660590451695963989274918489625390625 = (19095671882989546743817121817082724286962350158904118096332179508952033348018134086512161 : Int) * 4532566474391492068240893802290825593437434429057476743103573660590451695963989274918489625390625 := rfl
  have hBridge19 : (q11EdgeS003G033082E2LogP3 * (q11EdgeS003G033082E2LogY ^ 2)) = q11EdgeS003G033082E2LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G033082E2LogY ^ 2) 3 q11EdgeS003G033082E2LogP3 q11EdgeS003G033082E2LogP4 q11EdgeS003G033082E2LogP3_exact hBridge19
theorem q11EdgeS003G033082E2LogP5_exact : (q11EdgeS003G033082E2LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G033082E2LogP5 := by
  have hBridge1 : q11EdgeS003G033082E2LogP5 = N3.frac (224475361478090158557117041123709275191738512563345555212185053695299398654859449306316793761829592825703184201) (6613482789354608633075219786069289004079335581953061932065578957156408560038280255604411487207674043365456616707041015625) := rfl
  have hBridge2 : q11EdgeS003G033082E2LogP4 = N3.frac (19095671882989546743817121817082724286962350158904118096332179508952033348018134086512161) (4532566474391492068240893802290825593437434429057476743103573660590451695963989274918489625390625) := rfl
  have hBridge3 : q11EdgeS003G033082E2LogY = N3.frac (108421863629) (1207933491405) := rfl
  have hInt4 : (1207933491405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1207933491405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1459103319657873208874025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (108421863629 : Int) * (108421863629 : Int) * (1459103319657873208874025 : Int) = (11755300512785473049641 : Int) * 1207933491405 * 1207933491405 := rfl
  have hBridge8 : (q11EdgeS003G033082E2LogY * q11EdgeS003G033082E2LogY) = N3.frac (11755300512785473049641) (1459103319657873208874025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G033082E2LogY ^ 2) = (q11EdgeS003G033082E2LogY * q11EdgeS003G033082E2LogY) := pow_two q11EdgeS003G033082E2LogY
  have hBridge10 : (q11EdgeS003G033082E2LogY ^ 2) = N3.frac (11755300512785473049641) (1459103319657873208874025) := hBridge9.trans hBridge8
  have hInt11 : (4532566474391492068240893802290825593437434429057476743103573660590451695963989274918489625390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1459103319657873208874025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6613482789354608633075219786069289004079335581953061932065578957156408560038280255604411487207674043365456616707041015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19095671882989546743817121817082724286962350158904118096332179508952033348018134086512161 : Int) * (11755300512785473049641 : Int) * (6613482789354608633075219786069289004079335581953061932065578957156408560038280255604411487207674043365456616707041015625 : Int) = (224475361478090158557117041123709275191738512563345555212185053695299398654859449306316793761829592825703184201 : Int) * 4532566474391492068240893802290825593437434429057476743103573660590451695963989274918489625390625 * 1459103319657873208874025 := rfl
  have hBridge15 : (q11EdgeS003G033082E2LogP4 * (q11EdgeS003G033082E2LogY ^ 2)) = N3.frac (224475361478090158557117041123709275191738512563345555212185053695299398654859449306316793761829592825703184201) (6613482789354608633075219786069289004079335581953061932065578957156408560038280255604411487207674043365456616707041015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6613482789354608633075219786069289004079335581953061932065578957156408560038280255604411487207674043365456616707041015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6613482789354608633075219786069289004079335581953061932065578957156408560038280255604411487207674043365456616707041015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (224475361478090158557117041123709275191738512563345555212185053695299398654859449306316793761829592825703184201 : Int) * 6613482789354608633075219786069289004079335581953061932065578957156408560038280255604411487207674043365456616707041015625 = (224475361478090158557117041123709275191738512563345555212185053695299398654859449306316793761829592825703184201 : Int) * 6613482789354608633075219786069289004079335581953061932065578957156408560038280255604411487207674043365456616707041015625 := rfl
  have hBridge19 : (q11EdgeS003G033082E2LogP4 * (q11EdgeS003G033082E2LogY ^ 2)) = q11EdgeS003G033082E2LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G033082E2LogY ^ 2) 4 q11EdgeS003G033082E2LogP4 q11EdgeS003G033082E2LogP5 q11EdgeS003G033082E2LogP4_exact hBridge19
theorem q11EdgeS003G033082E2LogP6_exact : (q11EdgeS003G033082E2LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G033082E2LogP6 := by
  have hBridge1 : q11EdgeS003G033082E2LogP6 = N3.frac (2638775331891097664418100465011672652577002968840746992090483455789317849970047550766569715393492312562097702894611985576643839921841) (9649754692447520468931960292499521106312408927854517074887887822730659982167264193184239178271435303390696914621605763137949047929168398681640625) := rfl
  have hBridge2 : q11EdgeS003G033082E2LogP5 = N3.frac (224475361478090158557117041123709275191738512563345555212185053695299398654859449306316793761829592825703184201) (6613482789354608633075219786069289004079335581953061932065578957156408560038280255604411487207674043365456616707041015625) := rfl
  have hBridge3 : q11EdgeS003G033082E2LogY = N3.frac (108421863629) (1207933491405) := rfl
  have hInt4 : (1207933491405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1207933491405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1459103319657873208874025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (108421863629 : Int) * (108421863629 : Int) * (1459103319657873208874025 : Int) = (11755300512785473049641 : Int) * 1207933491405 * 1207933491405 := rfl
  have hBridge8 : (q11EdgeS003G033082E2LogY * q11EdgeS003G033082E2LogY) = N3.frac (11755300512785473049641) (1459103319657873208874025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G033082E2LogY ^ 2) = (q11EdgeS003G033082E2LogY * q11EdgeS003G033082E2LogY) := pow_two q11EdgeS003G033082E2LogY
  have hBridge10 : (q11EdgeS003G033082E2LogY ^ 2) = N3.frac (11755300512785473049641) (1459103319657873208874025) := hBridge9.trans hBridge8
  have hInt11 : (6613482789354608633075219786069289004079335581953061932065578957156408560038280255604411487207674043365456616707041015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1459103319657873208874025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (9649754692447520468931960292499521106312408927854517074887887822730659982167264193184239178271435303390696914621605763137949047929168398681640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (224475361478090158557117041123709275191738512563345555212185053695299398654859449306316793761829592825703184201 : Int) * (11755300512785473049641 : Int) * (9649754692447520468931960292499521106312408927854517074887887822730659982167264193184239178271435303390696914621605763137949047929168398681640625 : Int) = (2638775331891097664418100465011672652577002968840746992090483455789317849970047550766569715393492312562097702894611985576643839921841 : Int) * 6613482789354608633075219786069289004079335581953061932065578957156408560038280255604411487207674043365456616707041015625 * 1459103319657873208874025 := rfl
  have hBridge15 : (q11EdgeS003G033082E2LogP5 * (q11EdgeS003G033082E2LogY ^ 2)) = N3.frac (2638775331891097664418100465011672652577002968840746992090483455789317849970047550766569715393492312562097702894611985576643839921841) (9649754692447520468931960292499521106312408927854517074887887822730659982167264193184239178271435303390696914621605763137949047929168398681640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9649754692447520468931960292499521106312408927854517074887887822730659982167264193184239178271435303390696914621605763137949047929168398681640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (9649754692447520468931960292499521106312408927854517074887887822730659982167264193184239178271435303390696914621605763137949047929168398681640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2638775331891097664418100465011672652577002968840746992090483455789317849970047550766569715393492312562097702894611985576643839921841 : Int) * 9649754692447520468931960292499521106312408927854517074887887822730659982167264193184239178271435303390696914621605763137949047929168398681640625 = (2638775331891097664418100465011672652577002968840746992090483455789317849970047550766569715393492312562097702894611985576643839921841 : Int) * 9649754692447520468931960292499521106312408927854517074887887822730659982167264193184239178271435303390696914621605763137949047929168398681640625 := rfl
  have hBridge19 : (q11EdgeS003G033082E2LogP5 * (q11EdgeS003G033082E2LogY ^ 2)) = q11EdgeS003G033082E2LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G033082E2LogY ^ 2) 5 q11EdgeS003G033082E2LogP5 q11EdgeS003G033082E2LogP6 q11EdgeS003G033082E2LogP5_exact hBridge19
def q11EdgeS003G033082E2LogPositive : QI := ⟨((-1326333888657 : Rat) / 1099511627776), ((-1326333888655 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G033082E2LogPositive_exact : logPos q11EdgeS003G033082E2LogArgument q11EdgeS003G033082E2LogK = q11EdgeS003G033082E2LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G033082E2LogArgument q11EdgeS003G033082E2LogK q11EdgeS003G033082E2LogDown q11EdgeS003G033082E2LogUp q11EdgeS003G033082E2LogY q11EdgeS003G033082E2LogH0 q11EdgeS003G033082E2LogP6 q11EdgeS003G033082E2LogPositive
    q11EdgeS003G033082E2LogDown_exact q11EdgeS003G033082E2LogUp_exact q11EdgeS003G033082E2LogY_exact q11EdgeS003G033082E2LogH0_exact q11EdgeS003G033082E2LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G033082E2LogDown = N3.frac (658177677517) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G033082E2LogUp = N3.frac (1316355355035) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G033082E2LogY = N3.frac (108421863629) (1207933491405) := rfl
  have hBridge7 : q11EdgeS003G033082E2LogH0 = N3.frac (170204128963709418721917434719805594743240246289748341696037551112417916282027259327219615444626028536983104889089580588244) (169746058260101621582263974509111751104702946603461922923016526567014486374315859893846561504996967113046719828814052734375) := rfl
  have hBridge8 : q11EdgeS003G033082E2LogP6 = N3.frac (2638775331891097664418100465011672652577002968840746992090483455789317849970047550766569715393492312562097702894611985576643839921841) (9649754692447520468931960292499521106312408927854517074887887822730659982167264193184239178271435303390696914621605763137949047929168398681640625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (658177677517 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 658177677516 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G033082E2LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1207933491405 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1207933491404 rfl
  have hInt15 : (0 : Int) * 1207933491405 ≤ (108421863629 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 108421863629 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G033082E2LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1207933491405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (169746058260101621582263974509111751104702946603461922923016526567014486374315859893846561504996967113046719828814052734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (205041948806361091367966223153143278497217196006111046616374355970609747233340156359838889714085057838798487609702202639961380810546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (108421863629 : Int) * (170204128963709418721917434719805594743240246289748341696037551112417916282027259327219615444626028536983104889089580588244 : Int) * (205041948806361091367966223153143278497217196006111046616374355970609747233340156359838889714085057838798487609702202639961380810546875 : Int) = (18453848859596031686650591580588272018642833252811467924096677936373692567586298214436423433471065466940644581361873676503396568577476 : Int) * 1207933491405 * 169746058260101621582263974509111751104702946603461922923016526567014486374315859893846561504996967113046719828814052734375 := rfl
  have hBridge21 : (q11EdgeS003G033082E2LogY * q11EdgeS003G033082E2LogH0) = N3.frac (18453848859596031686650591580588272018642833252811467924096677936373692567586298214436423433471065466940644581361873676503396568577476) (205041948806361091367966223153143278497217196006111046616374355970609747233340156359838889714085057838798487609702202639961380810546875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (205041948806361091367966223153143278497217196006111046616374355970609747233340156359838889714085057838798487609702202639961380810546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (205041948806361091367966223153143278497217196006111046616374355970609747233340156359838889714085057838798487609702202639961380810546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (18453848859596031686650591580588272018642833252811467924096677936373692567586298214436423433471065466940644581361873676503396568577476 : Int) * (205041948806361091367966223153143278497217196006111046616374355970609747233340156359838889714085057838798487609702202639961380810546875 : Int) = (36907697719192063373301183161176544037285666505622935848193355872747385135172596428872846866942130933881289162723747353006793137154952 : Int) * 1 * 205041948806361091367966223153143278497217196006111046616374355970609747233340156359838889714085057838798487609702202639961380810546875 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G033082E2LogY * q11EdgeS003G033082E2LogH0)) = N3.frac (36907697719192063373301183161176544037285666505622935848193355872747385135172596428872846866942130933881289162723747353006793137154952) (205041948806361091367966223153143278497217196006111046616374355970609747233340156359838889714085057838798487609702202639961380810546875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1207933491405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (9649754692447520468931960292499521106312408927854517074887887822730659982167264193184239178271435303390696914621605763137949047929168398681640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (11656261876849915384772185627509771564238436300899399566169514186657029833199218475570078435028003058805299958875037443914692242116076068957707159229736328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (108421863629 : Int) * (2638775331891097664418100465011672652577002968840746992090483455789317849970047550766569715393492312562097702894611985576643839921841 : Int) * (11656261876849915384772185627509771564238436300899399566169514186657029833199218475570078435028003058805299958875037443914692242116076068957707159229736328125 : Int) = (286100939181865805650659694256717058230892511309179606594926338872270070484387977283858476094514565586667600737413779259059793339508750920620989 : Int) * 1207933491405 * 9649754692447520468931960292499521106312408927854517074887887822730659982167264193184239178271435303390696914621605763137949047929168398681640625 := rfl
  have hBridge31 : (q11EdgeS003G033082E2LogY * q11EdgeS003G033082E2LogP6) = N3.frac (286100939181865805650659694256717058230892511309179606594926338872270070484387977283858476094514565586667600737413779259059793339508750920620989) (11656261876849915384772185627509771564238436300899399566169514186657029833199218475570078435028003058805299958875037443914692242116076068957707159229736328125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1207933491405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1207933491405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1459103319657873208874025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (108421863629 : Int) * (108421863629 : Int) * (1459103319657873208874025 : Int) = (11755300512785473049641 : Int) * 1207933491405 * 1207933491405 := rfl
  have hBridge36 : (q11EdgeS003G033082E2LogY * q11EdgeS003G033082E2LogY) = N3.frac (11755300512785473049641) (1459103319657873208874025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G033082E2LogY ^ 2) = (q11EdgeS003G033082E2LogY * q11EdgeS003G033082E2LogY) := pow_two q11EdgeS003G033082E2LogY
  have hBridge38 : (q11EdgeS003G033082E2LogY ^ 2) = N3.frac (11755300512785473049641) (1459103319657873208874025) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1459103319657873208874025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1459103319657873208874025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1459103319657873208874025 - (11755300512785473049641 : Int) * 1) * (1459103319657873208874025 : Int) = (1447348019145087735824384 : Int) * 1 * 1459103319657873208874025 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G033082E2LogY ^ 2)) = N3.frac (1447348019145087735824384) (1459103319657873208874025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (11656261876849915384772185627509771564238436300899399566169514186657029833199218475570078435028003058805299958875037443914692242116076068957707159229736328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1459103319657873208874025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (11562352926488384894471614262458570541929721648092046122848844515616124343659152906287508590422542043944138997895977617440856510434911364479503564800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1447348019145087735824384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (286100939181865805650659694256717058230892511309179606594926338872270070484387977283858476094514565586667600737413779259059793339508750920620989 : Int) * 1459103319657873208874025 * (11562352926488384894471614262458570541929721648092046122848844515616124343659152906287508590422542043944138997895977617440856510434911364479503564800000000000 : Int) = (286100939181865805650659694256717058230892511309179606594926338872270070484387977283858476094514565586667600737413779259059793339508750920620989 : Int) * 11656261876849915384772185627509771564238436300899399566169514186657029833199218475570078435028003058805299958875037443914692242116076068957707159229736328125 * (1447348019145087735824384 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G033082E2LogY * q11EdgeS003G033082E2LogP6) / ((1 : Rat) - (q11EdgeS003G033082E2LogY ^ 2))) = N3.frac (286100939181865805650659694256717058230892511309179606594926338872270070484387977283858476094514565586667600737413779259059793339508750920620989) (11562352926488384894471614262458570541929721648092046122848844515616124343659152906287508590422542043944138997895977617440856510434911364479503564800000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (11562352926488384894471614262458570541929721648092046122848844515616124343659152906287508590422542043944138997895977617440856510434911364479503564800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (5781176463244192447235807131229285270964860824046023061424422257808062171829576453143754295211271021972069498947988808720428255217455682239751782400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (286100939181865805650659694256717058230892511309179606594926338872270070484387977283858476094514565586667600737413779259059793339508750920620989 : Int) * (5781176463244192447235807131229285270964860824046023061424422257808062171829576453143754295211271021972069498947988808720428255217455682239751782400000000000 : Int) = (286100939181865805650659694256717058230892511309179606594926338872270070484387977283858476094514565586667600737413779259059793339508750920620989 : Int) * 1 * 11562352926488384894471614262458570541929721648092046122848844515616124343659152906287508590422542043944138997895977617440856510434911364479503564800000000000 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G033082E2LogY * q11EdgeS003G033082E2LogP6) / ((1 : Rat) - (q11EdgeS003G033082E2LogY ^ 2)))) = N3.frac (286100939181865805650659694256717058230892511309179606594926338872270070484387977283858476094514565586667600737413779259059793339508750920620989) (5781176463244192447235807131229285270964860824046023061424422257808062171829576453143754295211271021972069498947988808720428255217455682239751782400000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (-2 : Rat) = N3.frac (-2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-2 : Int)
  have hBridge60 : (q11EdgeS003G033082E2LogK : Rat) = (-2 : Rat) := by simp only [q11EdgeS003G033082E2LogK, Int.cast_ofNat, Int.cast_neg]
  have hBridge61 : (q11EdgeS003G033082E2LogK : Rat) = N3.frac (-2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (-2 : Int) * 1 < (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hBridge65 : (q11EdgeS003G033082E2LogK : Rat) < (0 : Rat) := by simpa only [hBridge61, hBridge1] using N3.lt hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1316355355035 : Int) * 549755813888 - (658177677517 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS003G033082E2LogUp - q11EdgeS003G033082E2LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1316355355034 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (658177677517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1316355355034 : Int) = (1 : Int) * 1099511627776 * (658177677517 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G033082E2LogUp - q11EdgeS003G033082E2LogDown) / q11EdgeS003G033082E2LogDown) = N3.frac (1) (1316355355034) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (205041948806361091367966223153143278497217196006111046616374355970609747233340156359838889714085057838798487609702202639961380810546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (5781176463244192447235807131229285270964860824046023061424422257808062171829576453143754295211271021972069498947988808720428255217455682239751782400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (445150587669802818437157149104654965864294283451543775729680513851220787230877386892069080731267868691849351418995138271472975651744087532460887244800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((36907697719192063373301183161176544037285666505622935848193355872747385135172596428872846866942130933881289162723747353006793137154952 : Int) * 5781176463244192447235807131229285270964860824046023061424422257808062171829576453143754295211271021972069498947988808720428255217455682239751782400000000000 - (286100939181865805650659694256717058230892511309179606594926338872270070484387977283858476094514565586667600737413779259059793339508750920620989 : Int) * 205041948806361091367966223153143278497217196006111046616374355970609747233340156359838889714085057838798487609702202639961380810546875) * (445150587669802818437157149104654965864294283451543775729680513851220787230877386892069080731267868691849351418995138271472975651744087532460887244800000000000 : Int) = (80127424777595428478340420713013179450405891050489579589249155831620810903994338937546847895200281123547867871942642165134174178827357196389752551120214108199 : Int) * 205041948806361091367966223153143278497217196006111046616374355970609747233340156359838889714085057838798487609702202639961380810546875 * 5781176463244192447235807131229285270964860824046023061424422257808062171829576453143754295211271021972069498947988808720428255217455682239751782400000000000 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G033082E2LogY * q11EdgeS003G033082E2LogH0)) - ((2 : Rat) * ((q11EdgeS003G033082E2LogY * q11EdgeS003G033082E2LogP6) / ((1 : Rat) - (q11EdgeS003G033082E2LogY ^ 2))))) = N3.frac (80127424777595428478340420713013179450405891050489579589249155831620810903994338937546847895200281123547867871942642165134174178827357196389752551120214108199) (445150587669802818437157149104654965864294283451543775729680513851220787230877386892069080731267868691849351418995138271472975651744087532460887244800000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (-2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (-346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G033082E2LogK : Rat) * L2.hi) = N3.frac (-346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (445150587669802818437157149104654965864294283451543775729680513851220787230877386892069080731267868691849351418995138271472975651744087532460887244800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (4347173707712918148800362784225146151018498861831482184860161268078328000301536981367862116516287780193841322451124397182353277849063354809188352000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((80127424777595428478340420713013179450405891050489579589249155831620810903994338937546847895200281123547867871942642165134174178827357196389752551120214108199 : Int) * 250000000000000000000 + (-346573590279972654709 : Int) * 445150587669802818437157149104654965864294283451543775729680513851220787230877386892069080731267868691849351418995138271472975651744087532460887244800000000000) * (4347173707712918148800362784225146151018498861831482184860161268078328000301536981367862116516287780193841322451124397182353277849063354809188352000000000000000000000 : Int) = (-5243968015217360626307999014591151558209486059850115924696077911559417516194776537192586045573621859900241043496740965214186142419121617002823622718493559319782138897 : Int) * 445150587669802818437157149104654965864294283451543775729680513851220787230877386892069080731267868691849351418995138271472975651744087532460887244800000000000 * 250000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G033082E2LogY * q11EdgeS003G033082E2LogH0)) - ((2 : Rat) * ((q11EdgeS003G033082E2LogY * q11EdgeS003G033082E2LogP6) / ((1 : Rat) - (q11EdgeS003G033082E2LogY ^ 2))))) + ((q11EdgeS003G033082E2LogK : Rat) * L2.hi)) = N3.frac (-5243968015217360626307999014591151558209486059850115924696077911559417516194776537192586045573621859900241043496740965214186142419121617002823622718493559319782138897) (4347173707712918148800362784225146151018498861831482184860161268078328000301536981367862116516287780193841322451124397182353277849063354809188352000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (205041948806361091367966223153143278497217196006111046616374355970609747233340156359838889714085057838798487609702202639961380810546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (5781176463244192447235807131229285270964860824046023061424422257808062171829576453143754295211271021972069498947988808720428255217455682239751782400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (89030117533960563687431429820930993172858856690308755145936102770244157446175477378413816146253573738369870283799027654294595130348817506492177448960000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((36907697719192063373301183161176544037285666505622935848193355872747385135172596428872846866942130933881289162723747353006793137154952 : Int) * 5781176463244192447235807131229285270964860824046023061424422257808062171829576453143754295211271021972069498947988808720428255217455682239751782400000000000 + (286100939181865805650659694256717058230892511309179606594926338872270070484387977283858476094514565586667600737413779259059793339508750920620989 : Int) * 205041948806361091367966223153143278497217196006111046616374355970609747233340156359838889714085057838798487609702202639961380810546875) * (89030117533960563687431429820930993172858856690308755145936102770244157446175477378413816146253573738369870283799027654294595130348817506492177448960000000000 : Int) = (16025484955527897604594885609416676208664285095491427407198153898207285912036133705680288728740399065773284623008597795129547180166650480912807379752397948101 : Int) * 205041948806361091367966223153143278497217196006111046616374355970609747233340156359838889714085057838798487609702202639961380810546875 * 5781176463244192447235807131229285270964860824046023061424422257808062171829576453143754295211271021972069498947988808720428255217455682239751782400000000000 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G033082E2LogY * q11EdgeS003G033082E2LogH0)) + ((2 : Rat) * ((q11EdgeS003G033082E2LogY * q11EdgeS003G033082E2LogP6) / ((1 : Rat) - (q11EdgeS003G033082E2LogY ^ 2))))) = N3.frac (16025484955527897604594885609416676208664285095491427407198153898207285912036133705680288728740399065773284623008597795129547180166650480912807379752397948101) (89030117533960563687431429820930993172858856690308755145936102770244157446175477378413816146253573738369870283799027654294595130348817506492177448960000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (89030117533960563687431429820930993172858856690308755145936102770244157446175477378413816146253573738369870283799027654294595130348817506492177448960000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1316355355034 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (89030117533960563687431429820930993172858856690308755145936102770244157446175477378413816146253573738369870283799027654294595130348817506492177448960000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((16025484955527897604594885609416676208664285095491427407198153898207285912036133705680288728740399065773284623008597795129547180166650480912807379752397948101 : Int) * 1316355355034 + (1 : Int) * 89030117533960563687431429820930993172858856690308755145936102770244157446175477378413816146253573738369870283799027654294595130348817506492177448960000000000) * (89030117533960563687431429820930993172858856690308755145936102770244157446175477378413816146253573738369870283799027654294595130348817506492177448960000000000 : Int) = (16025484955595531406663219212554643530044794923132855980678223179079861347580722341959023253085412910700077284562254725245484371025233443597041681192397948101 : Int) * 89030117533960563687431429820930993172858856690308755145936102770244157446175477378413816146253573738369870283799027654294595130348817506492177448960000000000 * 1316355355034 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G033082E2LogY * q11EdgeS003G033082E2LogH0)) + ((2 : Rat) * ((q11EdgeS003G033082E2LogY * q11EdgeS003G033082E2LogP6) / ((1 : Rat) - (q11EdgeS003G033082E2LogY ^ 2))))) + ((q11EdgeS003G033082E2LogUp - q11EdgeS003G033082E2LogDown) / q11EdgeS003G033082E2LogDown)) = N3.frac (16025484955595531406663219212554643530044794923132855980678223179079861347580722341959023253085412910700077284562254725245484371025233443597041681192397948101) (89030117533960563687431429820930993172858856690308755145936102770244157446175477378413816146253573738369870283799027654294595130348817506492177448960000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (-2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (-693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G033082E2LogK : Rat) * L2.lo) = N3.frac (-693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (89030117533960563687431429820930993172858856690308755145936102770244157446175477378413816146253573738369870283799027654294595130348817506492177448960000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (4347173707712918148800362784225146151018498861831482184860161268078328000301536981367862116516287780193841322451124397182353277849063354809188352000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((16025484955595531406663219212554643530044794923132855980678223179079861347580722341959023253085412910700077284562254725245484371025233443597041681192397948101 : Int) * 500000000000000000000 + (-693147180559945309417 : Int) * 89030117533960563687431429820930993172858856690308755145936102770244157446175477378413816146253573738369870283799027654294595130348817506492177448960000000000) * (4347173707712918148800362784225146151018498861831482184860161268078328000301536981367862116516287780193841322451124397182353277849063354809188352000000000000000000000 : Int) = (-5243968015213627925567120337588225348866786861965506449638748335087917678447035972739942393770022854004375255290381910541559712935363801591315792580356217450925480943 : Int) * 89030117533960563687431429820930993172858856690308755145936102770244157446175477378413816146253573738369870283799027654294595130348817506492177448960000000000 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G033082E2LogY * q11EdgeS003G033082E2LogH0)) + ((2 : Rat) * ((q11EdgeS003G033082E2LogY * q11EdgeS003G033082E2LogP6) / ((1 : Rat) - (q11EdgeS003G033082E2LogY ^ 2))))) + ((q11EdgeS003G033082E2LogUp - q11EdgeS003G033082E2LogDown) / q11EdgeS003G033082E2LogDown)) + ((q11EdgeS003G033082E2LogK : Rat) * L2.lo)) = N3.frac (-5243968015213627925567120337588225348866786861965506449638748335087917678447035972739942393770022854004375255290381910541559712935363801591315792580356217450925480943) (4347173707712918148800362784225146151018498861831482184860161268078328000301536981367862116516287780193841322451124397182353277849063354809188352000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (4347173707712918148800362784225146151018498861831482184860161268078328000301536981367862116516287780193841322451124397182353277849063354809188352000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (-1326333888657 : Int) * 4347173707712918148800362784225146151018498861831482184860161268078328000301536981367862116516287780193841322451124397182353277849063354809188352000000000000000000000 ≤ (-5243968015217360626307999014591151558209486059850115924696077911559417516194776537192586045573621859900241043496740965214186142419121617002823622718493559319782138897 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1423321405216085511160486191290942885496800326712163828851298532938621194337027838046506555777375739148782923244399009588008550345069338673175637734325143668604796928 rfl
  have hInt114 : (-5243968015217360626307999014591151558209486059850115924696077911559417516194776537192586045573621859900241043496740965214186142419121617002823622718493559319782138897 : Int) * 1099511627776 < ((-1326333888657 : Int)+1) * 4347173707712918148800362784225146151018498861831482184860161268078328000301536981367862116516287780193841322451124397182353277849063354809188352000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2923852302496832637639876592934203265521698535119318356008862735139706805964509143321355560738912041045058399206725387594344727503994016136012714265674856331395203071 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G033082E2LogY * q11EdgeS003G033082E2LogH0)) - ((2 : Rat) * ((q11EdgeS003G033082E2LogY * q11EdgeS003G033082E2LogP6) / ((1 : Rat) - (q11EdgeS003G033082E2LogY ^ 2))))) + ((q11EdgeS003G033082E2LogK : Rat) * L2.hi))) = N3.frac (-1326333888657) 1099511627776 := root129_rdn_cert (-1326333888657 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (4347173707712918148800362784225146151018498861831482184860161268078328000301536981367862116516287780193841322451124397182353277849063354809188352000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((-1326333888655 : Int)-1) * 4347173707712918148800362784225146151018498861831482184860161268078328000301536981367862116516287780193841322451124397182353277849063354809188352000000000000000000000 < (-5243968015213627925567120337588225348866786861965506449638748335087917678447035972739942393770022854004375255290381910541559712935363801591315792580356217450925480943 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1180295565107362698376856956670330822114801203237995189878594338998410881506754917726745666999901898558049198209338883251090248964719581617086980610707050686402527231 rfl
  have hInt118 : (-5243968015213627925567120337588225348866786861965506449638748335087917678447035972739942393770022854004375255290381910541559712935363801591315792580356217450925480943 : Int) * 1099511627776 ≤ (-1326333888655 : Int) * 4347173707712918148800362784225146151018498861831482184860161268078328000301536981367862116516287780193841322451124397182353277849063354809188352000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3166878142605555450423505827554815328903697658593486994981566929079917118794782063641116449516385881635792124241785513931263028884343773192101371389292949313597472768 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G033082E2LogY * q11EdgeS003G033082E2LogH0)) + ((2 : Rat) * ((q11EdgeS003G033082E2LogY * q11EdgeS003G033082E2LogP6) / ((1 : Rat) - (q11EdgeS003G033082E2LogY ^ 2))))) + ((q11EdgeS003G033082E2LogUp - q11EdgeS003G033082E2LogDown) / q11EdgeS003G033082E2LogDown)) + ((q11EdgeS003G033082E2LogK : Rat) * L2.lo))) = N3.frac (-1326333888655) 1099511627776 := root129_rup_cert (-1326333888655 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G033082E2LogPositive.lo = N3.frac (-1326333888657) (1099511627776) := rfl
  have hBridge121 : q11EdgeS003G033082E2LogPositive.hi = N3.frac (-1326333888655) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (-1326333888657 : Int) * 1099511627776 = (-1326333888657 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G033082E2LogY * q11EdgeS003G033082E2LogH0)) - ((2 : Rat) * ((q11EdgeS003G033082E2LogY * q11EdgeS003G033082E2LogP6) / ((1 : Rat) - (q11EdgeS003G033082E2LogY ^ 2))))) + ((q11EdgeS003G033082E2LogK : Rat) * L2.hi))) = q11EdgeS003G033082E2LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (-1326333888655 : Int) * 1099511627776 = (-1326333888655 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G033082E2LogY * q11EdgeS003G033082E2LogH0)) + ((2 : Rat) * ((q11EdgeS003G033082E2LogY * q11EdgeS003G033082E2LogP6) / ((1 : Rat) - (q11EdgeS003G033082E2LogY ^ 2))))) + ((q11EdgeS003G033082E2LogUp - q11EdgeS003G033082E2LogDown) / q11EdgeS003G033082E2LogDown)) + ((q11EdgeS003G033082E2LogK : Rat) * L2.lo))) = q11EdgeS003G033082E2LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge65), abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G033082E2LogValue : QI := ⟨((-1326333888657 : Rat) / 1099511627776), ((-1326333888655 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G033082E2LogValue_exact : logI q11EdgeS003G033082E2LogArgument = q11EdgeS003G033082E2LogValue := by
  refine q11LogI082_exact q11EdgeS003G033082E2LogArgument q11EdgeS003G033082E2LogK q11EdgeS003G033082E2LogPositive q11EdgeS003G033082E2LogValue q11EdgeS003G033082E2LogK_exact q11EdgeS003G033082E2LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G033082E2LogArgument = N3.frac (509207213839378497229782284995626496000721) (1701301249461360788202647913398418025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1701301249461360788202647913398418025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1701301249461360788202647913398418024999999 rfl
  have hInt7 : (0 : Int) * 1701301249461360788202647913398418025000000 < (509207213839378497229782284995626496000721 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 509207213839378497229782284995626496000720 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G033082E2LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G033082E2LogPositive.lo = N3.frac (-1326333888657) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G033082E2LogPositive.hi = N3.frac (-1326333888655) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G033082E2LogValue.lo = N3.frac (-1326333888657) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G033082E2LogValue.hi = N3.frac (-1326333888655) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (-1326333888657 : Int) * 1099511627776 = (-1326333888657 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G033082E2LogPositive.lo = q11EdgeS003G033082E2LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (-1326333888655 : Int) * 1099511627776 = (-1326333888655 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G033082E2LogPositive.hi = q11EdgeS003G033082E2LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G033082E2AtanMagnitude : Rat := ((391159439372348063561 : Rat) / 596826194825000000000)
def q11EdgeS003G033082E2AtanReduced : Rat := ((391159439372348063561 : Rat) / 596826194825000000000)
def q11EdgeS003G033082E2AtanRatio : Rat := ((-225840826985607745756 : Rat) / 3560783097417044190683)
def q11EdgeS003G033082E2AtanDown : Rat := ((-69735956531 : Rat) / 1099511627776)
def q11EdgeS003G033082E2AtanUp : Rat := ((-34867978265 : Rat) / 549755813888)
def q11EdgeS003G033082E2AtanIndex : Nat := 3
theorem q11EdgeS003G033082E2AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G033082E2AtanArgument = q11EdgeS003G033082E2AtanMagnitude := by
  have hBridge1 : q11EdgeS003G033082E2AtanArgument = N3.frac (391159439372348063561) (596826194825000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (596826194825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 596826194824999999999 rfl
  have hInt5 : (0 : Int) * 596826194825000000000 ≤ (391159439372348063561 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 391159439372348063561 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G033082E2AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G033082E2AtanMagnitude = N3.frac (391159439372348063561) (596826194825000000000) := rfl
  have hInt8 : (596826194825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (596826194825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (391159439372348063561 : Int) * 596826194825000000000 = (391159439372348063561 : Int) * 596826194825000000000 := rfl
  have hBridge11 : q11EdgeS003G033082E2AtanArgument = q11EdgeS003G033082E2AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G033082E2AtanReduced_exact : q11AtanPArg082 q11EdgeS003G033082E2AtanMagnitude = q11EdgeS003G033082E2AtanReduced := by
  have hBridge1 : q11EdgeS003G033082E2AtanMagnitude = N3.frac (391159439372348063561) (596826194825000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (596826194825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 596826194824999999999 rfl
  have hInt4 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt5 : (391159439372348063561 : Int) * 1 ≤ (1 : Int) * 596826194825000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 205666755452651936439 rfl
  have hBridge6 : q11EdgeS003G033082E2AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G033082E2AtanReduced = N3.frac (391159439372348063561) (596826194825000000000) := rfl
  have hInt8 : (596826194825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (596826194825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (391159439372348063561 : Int) * 596826194825000000000 = (391159439372348063561 : Int) * 596826194825000000000 := rfl
  have hBridge11 : q11EdgeS003G033082E2AtanMagnitude = q11EdgeS003G033082E2AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G033082E2AtanIndex_exact : atIdx q11EdgeS003G033082E2AtanReduced = q11EdgeS003G033082E2AtanIndex := by
  have hBridge1 : q11EdgeS003G033082E2AtanReduced = N3.frac (391159439372348063561) (596826194825000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (596826194825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 596826194824999999999 rfl
  have hInt12 : (1 : Int) * 596826194825000000000 ≤ (391159439372348063561 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2532449320153784508488 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G033082E2AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (596826194825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 596826194824999999999 rfl
  have hInt24 : (3 : Int) * 596826194825000000000 ≤ (391159439372348063561 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1338796930503784508488 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS003G033082E2AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt35 : 0 < (596826194825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 596826194824999999999 rfl
  have hInt36 : (5 : Int) * 596826194825000000000 ≤ (391159439372348063561 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 145144540853784508488 rfl
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS003G033082E2AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS003G033082E2AtanIndex]
theorem q11EdgeS003G033082E2AtanRatio_exact : (q11EdgeS003G033082E2AtanReduced - (q11EdgeS003G033082E2AtanIndex : Rat) / 4) / (1 + q11EdgeS003G033082E2AtanReduced * ((q11EdgeS003G033082E2AtanIndex : Rat) / 4)) = q11EdgeS003G033082E2AtanRatio := by
  have hBridge1 : q11EdgeS003G033082E2AtanReduced = N3.frac (391159439372348063561) (596826194825000000000) := rfl
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS003G033082E2AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS003G033082E2AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS003G033082E2AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G033082E2AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (596826194825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (596826194825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((391159439372348063561 : Int) * 4 - (3 : Int) * 596826194825000000000) * (596826194825000000000 : Int) = (-56460206746401936439 : Int) * 596826194825000000000 * 4 := rfl
  have hBridge16 : (q11EdgeS003G033082E2AtanReduced - ((q11EdgeS003G033082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (-56460206746401936439) (596826194825000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (596826194825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2387304779300000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (391159439372348063561 : Int) * (3 : Int) * (2387304779300000000000 : Int) = (1173478318117044190683 : Int) * 596826194825000000000 * 4 := rfl
  have hBridge22 : (q11EdgeS003G033082E2AtanReduced * ((q11EdgeS003G033082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (1173478318117044190683) (2387304779300000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2387304779300000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2387304779300000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 2387304779300000000000 + (1173478318117044190683 : Int) * 1) * (2387304779300000000000 : Int) = (3560783097417044190683 : Int) * 1 * 2387304779300000000000 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G033082E2AtanReduced * ((q11EdgeS003G033082E2AtanIndex : Rat) / (4 : Rat)))) = N3.frac (3560783097417044190683) (2387304779300000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (596826194825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2387304779300000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3560783097417044190683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3560783097417044190683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-56460206746401936439 : Int) * 2387304779300000000000 * (3560783097417044190683 : Int) = (-225840826985607745756 : Int) * 596826194825000000000 * (3560783097417044190683 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G033082E2AtanReduced - ((q11EdgeS003G033082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G033082E2AtanReduced * ((q11EdgeS003G033082E2AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-225840826985607745756) (3560783097417044190683) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G033082E2AtanRatio = N3.frac (-225840826985607745756) (3560783097417044190683) := rfl
  have hInt35 : (3560783097417044190683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3560783097417044190683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-225840826985607745756 : Int) * 3560783097417044190683 = (-225840826985607745756 : Int) * 3560783097417044190683 := rfl
  have hBridge38 : ((q11EdgeS003G033082E2AtanReduced - ((q11EdgeS003G033082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G033082E2AtanReduced * ((q11EdgeS003G033082E2AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G033082E2AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G033082E2AtanDown_exact : rdn q11EdgeS003G033082E2AtanRatio = q11EdgeS003G033082E2AtanDown := by
  have hBridge1 : q11EdgeS003G033082E2AtanRatio = N3.frac (-225840826985607745756) (3560783097417044190683) := rfl
  have hInt2 : 0 < (3560783097417044190683 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-69735956531 : Int) * 3560783097417044190683 ≤ (-225840826985607745756 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 570972199162247482017 rfl
  have hInt4 : (-225840826985607745756 : Int) * 1099511627776 < ((-69735956531 : Int)+1) * 3560783097417044190683 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2989810898254796708665 rfl
  have hBridge5 : (rdn q11EdgeS003G033082E2AtanRatio) = N3.frac (-69735956531) 1099511627776 := root129_rdn_cert (-69735956531 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G033082E2AtanDown = N3.frac (-69735956531) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-69735956531 : Int) * 1099511627776 = (-69735956531 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G033082E2AtanRatio) = q11EdgeS003G033082E2AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G033082E2AtanUp_exact : rup q11EdgeS003G033082E2AtanRatio = q11EdgeS003G033082E2AtanUp := by
  have hBridge1 : q11EdgeS003G033082E2AtanRatio = N3.frac (-225840826985607745756) (3560783097417044190683) := rfl
  have hInt2 : 0 < (3560783097417044190683 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-69735956530 : Int)-1) * 3560783097417044190683 < (-225840826985607745756 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 570972199162247482016 rfl
  have hInt4 : (-225840826985607745756 : Int) * 1099511627776 ≤ (-69735956530 : Int) * 3560783097417044190683 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2989810898254796708666 rfl
  have hBridge5 : (rup q11EdgeS003G033082E2AtanRatio) = N3.frac (-69735956530) 1099511627776 := root129_rup_cert (-69735956530 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G033082E2AtanUp = N3.frac (-34867978265) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-69735956530 : Int) * 549755813888 = (-34867978265 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G033082E2AtanRatio) = q11EdgeS003G033082E2AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G033082E2AtanH0 : Rat := ((8935527109111065525163221584005263572516065704492395738391568977737114740980091800257566277010104436025717422282105630900013 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS003G033082E2AtanH1 : Rat := ((2461127576663827185140249358468205523626818141664238353908519143393822076762160558871333949820734107 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS003G033082E2AtanH2 : Rat := ((1220917807339186994029632923623371703352150622085942419172771713514694684893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS003G033082E2AtanH3 : Rat := ((144237458902684353147106189395110287940189108332975 : Rat) / (693 * 2 ^ 160))
def q11EdgeS003G033082E2AtanH4 : Rat := ((13254416083061279227782287 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G033082E2AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G033082E2AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G033082E2AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G033082E2AtanP1 : Rat := ((4863103633293521553961 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G033082E2AtanP2 : Rat := ((23649776948152650159949244183265680234789521 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G033082E2AtanP3 : Rat := ((115011316203142524912080002486432144711580795299664936537678842681 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G033082E2AtanP4 : Rat := ((559311949697372479171775597942172073385440609729155099748262318064370501004679171409441 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G033082E2AtanP5 : Rat := ((2719991974717775466638608175178459013751445139275341169486628804621539626801599499562823799723502004906345801 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G033082E2AtanP6 : Rat := ((13227602854779234292669096194150710637892829614019774274134431498193610912496020866286095821526266977382911040210404698779547267761 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G033082E2AtanH6_exact : hsum (-q11EdgeS003G033082E2AtanDown ^ 2) 6 0 = q11EdgeS003G033082E2AtanH6 := by
  have hBridge1 : q11EdgeS003G033082E2AtanDown = N3.frac (-69735956531) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-69735956531 : Int) * (-69735956531 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4863103633293521553961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G033082E2AtanDown * q11EdgeS003G033082E2AtanDown) = N3.frac (4863103633293521553961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G033082E2AtanDown ^ 2) = (q11EdgeS003G033082E2AtanDown * q11EdgeS003G033082E2AtanDown) := pow_two q11EdgeS003G033082E2AtanDown
  have hBridge8 : (q11EdgeS003G033082E2AtanDown ^ 2) = N3.frac (4863103633293521553961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G033082E2AtanDown ^ 2)) = N3.frac (-4863103633293521553961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4863103633293521553961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G033082E2AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G033082E2AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G033082E2AtanH5_exact : hsum (-q11EdgeS003G033082E2AtanDown ^ 2) 5 1 = q11EdgeS003G033082E2AtanH5 := by
  have hBridge1 : q11EdgeS003G033082E2AtanDown = N3.frac (-69735956531) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-69735956531 : Int) * (-69735956531 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4863103633293521553961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G033082E2AtanDown * q11EdgeS003G033082E2AtanDown) = N3.frac (4863103633293521553961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G033082E2AtanDown ^ 2) = (q11EdgeS003G033082E2AtanDown * q11EdgeS003G033082E2AtanDown) := pow_two q11EdgeS003G033082E2AtanDown
  have hBridge8 : (q11EdgeS003G033082E2AtanDown ^ 2) = N3.frac (4863103633293521553961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G033082E2AtanDown ^ 2)) = N3.frac (-4863103633293521553961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4863103633293521553961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G033082E2AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G033082E2AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-4863103633293521553961 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G033082E2AtanDown ^ 2)) * q11EdgeS003G033082E2AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G033082E2AtanDown ^ 2)) * q11EdgeS003G033082E2AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G033082E2AtanDown ^ 2)) * q11EdgeS003G033082E2AtanH6)) = q11EdgeS003G033082E2AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G033082E2AtanDown ^ 2) 5 0 q11EdgeS003G033082E2AtanH6 q11EdgeS003G033082E2AtanH5 q11EdgeS003G033082E2AtanH6_exact hBridge33
private theorem root158SharedFracBridge_ed9c92621519f727 : q11EdgeS003G033082E2AtanH4 = N3.frac (13254416083061279227782287) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G033082E2AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G033082E2AtanH4_exact : hsum (-q11EdgeS003G033082E2AtanDown ^ 2) 4 2 = q11EdgeS003G033082E2AtanH4 := by
  have hBridge1 : q11EdgeS003G033082E2AtanDown = N3.frac (-69735956531) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-69735956531 : Int) * (-69735956531 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4863103633293521553961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G033082E2AtanDown * q11EdgeS003G033082E2AtanDown) = N3.frac (4863103633293521553961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G033082E2AtanDown ^ 2) = (q11EdgeS003G033082E2AtanDown * q11EdgeS003G033082E2AtanDown) := pow_two q11EdgeS003G033082E2AtanDown
  have hBridge8 : (q11EdgeS003G033082E2AtanDown ^ 2) = N3.frac (4863103633293521553961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G033082E2AtanDown ^ 2)) = N3.frac (-4863103633293521553961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4863103633293521553961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G033082E2AtanH4 = N3.frac (13254416083061279227782287) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ed9c92621519f727
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G033082E2AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-4863103633293521553961 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-4863103633293521553961 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G033082E2AtanDown ^ 2)) * q11EdgeS003G033082E2AtanH5) = N3.frac (-4863103633293521553961) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-4863103633293521553961 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13254416083061279227782287 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G033082E2AtanDown ^ 2)) * q11EdgeS003G033082E2AtanH5)) = N3.frac (13254416083061279227782287) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13254416083061279227782287 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13254416083061279227782287 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G033082E2AtanDown ^ 2)) * q11EdgeS003G033082E2AtanH5)) = q11EdgeS003G033082E2AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G033082E2AtanDown ^ 2) 4 1 q11EdgeS003G033082E2AtanH5 q11EdgeS003G033082E2AtanH4 q11EdgeS003G033082E2AtanH5_exact hBridge33
private theorem root158SharedFracBridge_8e55d9bf77d23475 : q11EdgeS003G033082E2AtanH3 = N3.frac (144237458902684353147106189395110287940189108332975) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G033082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G033082E2AtanH3_exact : hsum (-q11EdgeS003G033082E2AtanDown ^ 2) 3 3 = q11EdgeS003G033082E2AtanH3 := by
  have hBridge1 : q11EdgeS003G033082E2AtanDown = N3.frac (-69735956531) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-69735956531 : Int) * (-69735956531 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4863103633293521553961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G033082E2AtanDown * q11EdgeS003G033082E2AtanDown) = N3.frac (4863103633293521553961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G033082E2AtanDown ^ 2) = (q11EdgeS003G033082E2AtanDown * q11EdgeS003G033082E2AtanDown) := pow_two q11EdgeS003G033082E2AtanDown
  have hBridge8 : (q11EdgeS003G033082E2AtanDown ^ 2) = N3.frac (4863103633293521553961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G033082E2AtanDown ^ 2)) = N3.frac (-4863103633293521553961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4863103633293521553961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G033082E2AtanH3 = N3.frac (144237458902684353147106189395110287940189108332975) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8e55d9bf77d23475
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G033082E2AtanH4 = N3.frac (13254416083061279227782287) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ed9c92621519f727
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-4863103633293521553961 : Int) * (13254416083061279227782287 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-64457599010719393579801291971675857964030488807 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G033082E2AtanDown ^ 2)) * q11EdgeS003G033082E2AtanH4) = N3.frac (-64457599010719393579801291971675857964030488807) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-64457599010719393579801291971675857964030488807 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144237458902684353147106189395110287940189108332975 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G033082E2AtanDown ^ 2)) * q11EdgeS003G033082E2AtanH4)) = N3.frac (144237458902684353147106189395110287940189108332975) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144237458902684353147106189395110287940189108332975 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144237458902684353147106189395110287940189108332975 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G033082E2AtanDown ^ 2)) * q11EdgeS003G033082E2AtanH4)) = q11EdgeS003G033082E2AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G033082E2AtanDown ^ 2) 3 2 q11EdgeS003G033082E2AtanH4 q11EdgeS003G033082E2AtanH3 q11EdgeS003G033082E2AtanH4_exact hBridge33
private theorem root158SharedFracBridge_1de1f1c2750e1fb2 : q11EdgeS003G033082E2AtanH2 = N3.frac (1220917807339186994029632923623371703352150622085942419172771713514694684893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G033082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G033082E2AtanH2_exact : hsum (-q11EdgeS003G033082E2AtanDown ^ 2) 2 4 = q11EdgeS003G033082E2AtanH2 := by
  have hBridge1 : q11EdgeS003G033082E2AtanDown = N3.frac (-69735956531) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-69735956531 : Int) * (-69735956531 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4863103633293521553961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G033082E2AtanDown * q11EdgeS003G033082E2AtanDown) = N3.frac (4863103633293521553961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G033082E2AtanDown ^ 2) = (q11EdgeS003G033082E2AtanDown * q11EdgeS003G033082E2AtanDown) := pow_two q11EdgeS003G033082E2AtanDown
  have hBridge8 : (q11EdgeS003G033082E2AtanDown ^ 2) = N3.frac (4863103633293521553961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G033082E2AtanDown ^ 2)) = N3.frac (-4863103633293521553961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4863103633293521553961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G033082E2AtanH2 = N3.frac (1220917807339186994029632923623371703352150622085942419172771713514694684893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1de1f1c2750e1fb2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G033082E2AtanH3 = N3.frac (144237458902684353147106189395110287940189108332975) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8e55d9bf77d23475
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-4863103633293521553961 : Int) * (144237458902684353147106189395110287940189108332975 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-701441710446669274318448878294165623259143689772303761100276796218163975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G033082E2AtanDown ^ 2)) * q11EdgeS003G033082E2AtanH3) = N3.frac (-701441710446669274318448878294165623259143689772303761100276796218163975) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-701441710446669274318448878294165623259143689772303761100276796218163975 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1220917807339186994029632923623371703352150622085942419172771713514694684893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G033082E2AtanDown ^ 2)) * q11EdgeS003G033082E2AtanH3)) = N3.frac (1220917807339186994029632923623371703352150622085942419172771713514694684893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1220917807339186994029632923623371703352150622085942419172771713514694684893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1220917807339186994029632923623371703352150622085942419172771713514694684893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G033082E2AtanDown ^ 2)) * q11EdgeS003G033082E2AtanH3)) = q11EdgeS003G033082E2AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G033082E2AtanDown ^ 2) 2 3 q11EdgeS003G033082E2AtanH3 q11EdgeS003G033082E2AtanH2 q11EdgeS003G033082E2AtanH3_exact hBridge33
private theorem root158SharedFracBridge_88dcb50db143196e : q11EdgeS003G033082E2AtanH1 = N3.frac (2461127576663827185140249358468205523626818141664238353908519143393822076762160558871333949820734107) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G033082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G033082E2AtanH1_exact : hsum (-q11EdgeS003G033082E2AtanDown ^ 2) 1 5 = q11EdgeS003G033082E2AtanH1 := by
  have hBridge1 : q11EdgeS003G033082E2AtanDown = N3.frac (-69735956531) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-69735956531 : Int) * (-69735956531 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4863103633293521553961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G033082E2AtanDown * q11EdgeS003G033082E2AtanDown) = N3.frac (4863103633293521553961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G033082E2AtanDown ^ 2) = (q11EdgeS003G033082E2AtanDown * q11EdgeS003G033082E2AtanDown) := pow_two q11EdgeS003G033082E2AtanDown
  have hBridge8 : (q11EdgeS003G033082E2AtanDown ^ 2) = N3.frac (4863103633293521553961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G033082E2AtanDown ^ 2)) = N3.frac (-4863103633293521553961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4863103633293521553961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G033082E2AtanH1 = N3.frac (2461127576663827185140249358468205523626818141664238353908519143393822076762160558871333949820734107) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_88dcb50db143196e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G033082E2AtanH2 = N3.frac (1220917807339186994029632923623371703352150622085942419172771713514694684893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1de1f1c2750e1fb2
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-4863103633293521553961 : Int) * (1220917807339186994029632923623371703352150622085942419172771713514694684893 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-5937449824823960026000712157627168739305581657695595380313913640841706514479276405187260591011173 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G033082E2AtanDown ^ 2)) * q11EdgeS003G033082E2AtanH2) = N3.frac (-5937449824823960026000712157627168739305581657695595380313913640841706514479276405187260591011173) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-5937449824823960026000712157627168739305581657695595380313913640841706514479276405187260591011173 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2461127576663827185140249358468205523626818141664238353908519143393822076762160558871333949820734107 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G033082E2AtanDown ^ 2)) * q11EdgeS003G033082E2AtanH2)) = N3.frac (2461127576663827185140249358468205523626818141664238353908519143393822076762160558871333949820734107) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2461127576663827185140249358468205523626818141664238353908519143393822076762160558871333949820734107 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2461127576663827185140249358468205523626818141664238353908519143393822076762160558871333949820734107 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G033082E2AtanDown ^ 2)) * q11EdgeS003G033082E2AtanH2)) = q11EdgeS003G033082E2AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G033082E2AtanDown ^ 2) 1 4 q11EdgeS003G033082E2AtanH2 q11EdgeS003G033082E2AtanH1 q11EdgeS003G033082E2AtanH2_exact hBridge33
private theorem root158SharedFracBridge_b3e00d0aedbf9df8 : q11EdgeS003G033082E2AtanH0 = N3.frac (8935527109111065525163221584005263572516065704492395738391568977737114740980091800257566277010104436025717422282105630900013) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G033082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G033082E2AtanH0_exact : hsum (-q11EdgeS003G033082E2AtanDown ^ 2) 0 6 = q11EdgeS003G033082E2AtanH0 := by
  have hBridge1 : q11EdgeS003G033082E2AtanDown = N3.frac (-69735956531) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-69735956531 : Int) * (-69735956531 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4863103633293521553961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G033082E2AtanDown * q11EdgeS003G033082E2AtanDown) = N3.frac (4863103633293521553961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G033082E2AtanDown ^ 2) = (q11EdgeS003G033082E2AtanDown * q11EdgeS003G033082E2AtanDown) := pow_two q11EdgeS003G033082E2AtanDown
  have hBridge8 : (q11EdgeS003G033082E2AtanDown ^ 2) = N3.frac (4863103633293521553961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G033082E2AtanDown ^ 2)) = N3.frac (-4863103633293521553961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4863103633293521553961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G033082E2AtanH0 = N3.frac (8935527109111065525163221584005263572516065704492395738391568977737114740980091800257566277010104436025717422282105630900013) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b3e00d0aedbf9df8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G033082E2AtanH1 = N3.frac (2461127576663827185140249358468205523626818141664238353908519143393822076762160558871333949820734107) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_88dcb50db143196e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-4863103633293521553961 : Int) * (2461127576663827185140249358468205523626818141664238353908519143393822076762160558871333949820734107 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-11968718460072737994538346985172572036364867660863733566665692676229269308262939134154872105573149899687068603464433647827 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G033082E2AtanDown ^ 2)) * q11EdgeS003G033082E2AtanH1) = N3.frac (-11968718460072737994538346985172572036364867660863733566665692676229269308262939134154872105573149899687068603464433647827) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-11968718460072737994538346985172572036364867660863733566665692676229269308262939134154872105573149899687068603464433647827 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8935527109111065525163221584005263572516065704492395738391568977737114740980091800257566277010104436025717422282105630900013 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G033082E2AtanDown ^ 2)) * q11EdgeS003G033082E2AtanH1)) = N3.frac (8935527109111065525163221584005263572516065704492395738391568977737114740980091800257566277010104436025717422282105630900013) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8935527109111065525163221584005263572516065704492395738391568977737114740980091800257566277010104436025717422282105630900013 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8935527109111065525163221584005263572516065704492395738391568977737114740980091800257566277010104436025717422282105630900013 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G033082E2AtanDown ^ 2)) * q11EdgeS003G033082E2AtanH1)) = q11EdgeS003G033082E2AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G033082E2AtanDown ^ 2) 0 5 q11EdgeS003G033082E2AtanH1 q11EdgeS003G033082E2AtanH0 q11EdgeS003G033082E2AtanH1_exact hBridge33
theorem q11EdgeS003G033082E2AtanP0_exact : (q11EdgeS003G033082E2AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G033082E2AtanP0 := by
  have hBridge1 : q11EdgeS003G033082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G033082E2AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_dda17a5bc6f36c12 : q11EdgeS003G033082E2AtanP1 = N3.frac (4863103633293521553961) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G033082E2AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G033082E2AtanP1_exact : (q11EdgeS003G033082E2AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G033082E2AtanP1 := by
  have hBridge1 : q11EdgeS003G033082E2AtanP1 = N3.frac (4863103633293521553961) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_dda17a5bc6f36c12
  have hBridge2 : q11EdgeS003G033082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G033082E2AtanDown = N3.frac (-69735956531) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-69735956531 : Int) * (-69735956531 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4863103633293521553961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G033082E2AtanDown * q11EdgeS003G033082E2AtanDown) = N3.frac (4863103633293521553961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G033082E2AtanDown ^ 2) = (q11EdgeS003G033082E2AtanDown * q11EdgeS003G033082E2AtanDown) := pow_two q11EdgeS003G033082E2AtanDown
  have hBridge10 : (q11EdgeS003G033082E2AtanDown ^ 2) = N3.frac (4863103633293521553961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (4863103633293521553961 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4863103633293521553961 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G033082E2AtanP0 * (q11EdgeS003G033082E2AtanDown ^ 2)) = N3.frac (4863103633293521553961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4863103633293521553961 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (4863103633293521553961 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G033082E2AtanP0 * (q11EdgeS003G033082E2AtanDown ^ 2)) = q11EdgeS003G033082E2AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G033082E2AtanDown ^ 2) 0 q11EdgeS003G033082E2AtanP0 q11EdgeS003G033082E2AtanP1 q11EdgeS003G033082E2AtanP0_exact hBridge19
private theorem root158SharedFracBridge_ef26db43ba24c634 : q11EdgeS003G033082E2AtanP2 = N3.frac (23649776948152650159949244183265680234789521) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G033082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G033082E2AtanP2_exact : (q11EdgeS003G033082E2AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G033082E2AtanP2 := by
  have hBridge1 : q11EdgeS003G033082E2AtanP2 = N3.frac (23649776948152650159949244183265680234789521) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ef26db43ba24c634
  have hBridge2 : q11EdgeS003G033082E2AtanP1 = N3.frac (4863103633293521553961) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_dda17a5bc6f36c12
  have hBridge3 : q11EdgeS003G033082E2AtanDown = N3.frac (-69735956531) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-69735956531 : Int) * (-69735956531 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4863103633293521553961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G033082E2AtanDown * q11EdgeS003G033082E2AtanDown) = N3.frac (4863103633293521553961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G033082E2AtanDown ^ 2) = (q11EdgeS003G033082E2AtanDown * q11EdgeS003G033082E2AtanDown) := pow_two q11EdgeS003G033082E2AtanDown
  have hBridge10 : (q11EdgeS003G033082E2AtanDown ^ 2) = N3.frac (4863103633293521553961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4863103633293521553961 : Int) * (4863103633293521553961 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (23649776948152650159949244183265680234789521 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G033082E2AtanP1 * (q11EdgeS003G033082E2AtanDown ^ 2)) = N3.frac (23649776948152650159949244183265680234789521) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (23649776948152650159949244183265680234789521 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (23649776948152650159949244183265680234789521 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G033082E2AtanP1 * (q11EdgeS003G033082E2AtanDown ^ 2)) = q11EdgeS003G033082E2AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G033082E2AtanDown ^ 2) 1 q11EdgeS003G033082E2AtanP1 q11EdgeS003G033082E2AtanP2 q11EdgeS003G033082E2AtanP1_exact hBridge19
private theorem root158SharedFracBridge_7c243ada99b13a97 : q11EdgeS003G033082E2AtanP3 = N3.frac (115011316203142524912080002486432144711580795299664936537678842681) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G033082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G033082E2AtanP3_exact : (q11EdgeS003G033082E2AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G033082E2AtanP3 := by
  have hBridge1 : q11EdgeS003G033082E2AtanP3 = N3.frac (115011316203142524912080002486432144711580795299664936537678842681) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7c243ada99b13a97
  have hBridge2 : q11EdgeS003G033082E2AtanP2 = N3.frac (23649776948152650159949244183265680234789521) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ef26db43ba24c634
  have hBridge3 : q11EdgeS003G033082E2AtanDown = N3.frac (-69735956531) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-69735956531 : Int) * (-69735956531 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4863103633293521553961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G033082E2AtanDown * q11EdgeS003G033082E2AtanDown) = N3.frac (4863103633293521553961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G033082E2AtanDown ^ 2) = (q11EdgeS003G033082E2AtanDown * q11EdgeS003G033082E2AtanDown) := pow_two q11EdgeS003G033082E2AtanDown
  have hBridge10 : (q11EdgeS003G033082E2AtanDown ^ 2) = N3.frac (4863103633293521553961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (23649776948152650159949244183265680234789521 : Int) * (4863103633293521553961 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (115011316203142524912080002486432144711580795299664936537678842681 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G033082E2AtanP2 * (q11EdgeS003G033082E2AtanDown ^ 2)) = N3.frac (115011316203142524912080002486432144711580795299664936537678842681) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (115011316203142524912080002486432144711580795299664936537678842681 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (115011316203142524912080002486432144711580795299664936537678842681 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G033082E2AtanP2 * (q11EdgeS003G033082E2AtanDown ^ 2)) = q11EdgeS003G033082E2AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G033082E2AtanDown ^ 2) 2 q11EdgeS003G033082E2AtanP2 q11EdgeS003G033082E2AtanP3 q11EdgeS003G033082E2AtanP2_exact hBridge19
private theorem root158SharedFracBridge_170aa3edc24f1933 : q11EdgeS003G033082E2AtanP4 = N3.frac (559311949697372479171775597942172073385440609729155099748262318064370501004679171409441) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G033082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G033082E2AtanP4_exact : (q11EdgeS003G033082E2AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G033082E2AtanP4 := by
  have hBridge1 : q11EdgeS003G033082E2AtanP4 = N3.frac (559311949697372479171775597942172073385440609729155099748262318064370501004679171409441) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_170aa3edc24f1933
  have hBridge2 : q11EdgeS003G033082E2AtanP3 = N3.frac (115011316203142524912080002486432144711580795299664936537678842681) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7c243ada99b13a97
  have hBridge3 : q11EdgeS003G033082E2AtanDown = N3.frac (-69735956531) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-69735956531 : Int) * (-69735956531 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4863103633293521553961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G033082E2AtanDown * q11EdgeS003G033082E2AtanDown) = N3.frac (4863103633293521553961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G033082E2AtanDown ^ 2) = (q11EdgeS003G033082E2AtanDown * q11EdgeS003G033082E2AtanDown) := pow_two q11EdgeS003G033082E2AtanDown
  have hBridge10 : (q11EdgeS003G033082E2AtanDown ^ 2) = N3.frac (4863103633293521553961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (115011316203142524912080002486432144711580795299664936537678842681 : Int) * (4863103633293521553961 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (559311949697372479171775597942172073385440609729155099748262318064370501004679171409441 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G033082E2AtanP3 * (q11EdgeS003G033082E2AtanDown ^ 2)) = N3.frac (559311949697372479171775597942172073385440609729155099748262318064370501004679171409441) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (559311949697372479171775597942172073385440609729155099748262318064370501004679171409441 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (559311949697372479171775597942172073385440609729155099748262318064370501004679171409441 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G033082E2AtanP3 * (q11EdgeS003G033082E2AtanDown ^ 2)) = q11EdgeS003G033082E2AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G033082E2AtanDown ^ 2) 3 q11EdgeS003G033082E2AtanP3 q11EdgeS003G033082E2AtanP4 q11EdgeS003G033082E2AtanP3_exact hBridge19
private theorem root158SharedFracBridge_f716675d16a7a28b : q11EdgeS003G033082E2AtanP5 = N3.frac (2719991974717775466638608175178459013751445139275341169486628804621539626801599499562823799723502004906345801) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G033082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G033082E2AtanP5_exact : (q11EdgeS003G033082E2AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G033082E2AtanP5 := by
  have hBridge1 : q11EdgeS003G033082E2AtanP5 = N3.frac (2719991974717775466638608175178459013751445139275341169486628804621539626801599499562823799723502004906345801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f716675d16a7a28b
  have hBridge2 : q11EdgeS003G033082E2AtanP4 = N3.frac (559311949697372479171775597942172073385440609729155099748262318064370501004679171409441) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_170aa3edc24f1933
  have hBridge3 : q11EdgeS003G033082E2AtanDown = N3.frac (-69735956531) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-69735956531 : Int) * (-69735956531 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4863103633293521553961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G033082E2AtanDown * q11EdgeS003G033082E2AtanDown) = N3.frac (4863103633293521553961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G033082E2AtanDown ^ 2) = (q11EdgeS003G033082E2AtanDown * q11EdgeS003G033082E2AtanDown) := pow_two q11EdgeS003G033082E2AtanDown
  have hBridge10 : (q11EdgeS003G033082E2AtanDown ^ 2) = N3.frac (4863103633293521553961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (559311949697372479171775597942172073385440609729155099748262318064370501004679171409441 : Int) * (4863103633293521553961 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (2719991974717775466638608175178459013751445139275341169486628804621539626801599499562823799723502004906345801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G033082E2AtanP4 * (q11EdgeS003G033082E2AtanDown ^ 2)) = N3.frac (2719991974717775466638608175178459013751445139275341169486628804621539626801599499562823799723502004906345801) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2719991974717775466638608175178459013751445139275341169486628804621539626801599499562823799723502004906345801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (2719991974717775466638608175178459013751445139275341169486628804621539626801599499562823799723502004906345801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G033082E2AtanP4 * (q11EdgeS003G033082E2AtanDown ^ 2)) = q11EdgeS003G033082E2AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G033082E2AtanDown ^ 2) 4 q11EdgeS003G033082E2AtanP4 q11EdgeS003G033082E2AtanP5 q11EdgeS003G033082E2AtanP4_exact hBridge19
private theorem root158SharedFracBridge_701ed556502297c7 : q11EdgeS003G033082E2AtanP6 = N3.frac (13227602854779234292669096194150710637892829614019774274134431498193610912496020866286095821526266977382911040210404698779547267761) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G033082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G033082E2AtanP6_exact : (q11EdgeS003G033082E2AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G033082E2AtanP6 := by
  have hBridge1 : q11EdgeS003G033082E2AtanP6 = N3.frac (13227602854779234292669096194150710637892829614019774274134431498193610912496020866286095821526266977382911040210404698779547267761) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_701ed556502297c7
  have hBridge2 : q11EdgeS003G033082E2AtanP5 = N3.frac (2719991974717775466638608175178459013751445139275341169486628804621539626801599499562823799723502004906345801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f716675d16a7a28b
  have hBridge3 : q11EdgeS003G033082E2AtanDown = N3.frac (-69735956531) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-69735956531 : Int) * (-69735956531 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4863103633293521553961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G033082E2AtanDown * q11EdgeS003G033082E2AtanDown) = N3.frac (4863103633293521553961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G033082E2AtanDown ^ 2) = (q11EdgeS003G033082E2AtanDown * q11EdgeS003G033082E2AtanDown) := pow_two q11EdgeS003G033082E2AtanDown
  have hBridge10 : (q11EdgeS003G033082E2AtanDown ^ 2) = N3.frac (4863103633293521553961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2719991974717775466638608175178459013751445139275341169486628804621539626801599499562823799723502004906345801 : Int) * (4863103633293521553961 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (13227602854779234292669096194150710637892829614019774274134431498193610912496020866286095821526266977382911040210404698779547267761 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G033082E2AtanP5 * (q11EdgeS003G033082E2AtanDown ^ 2)) = N3.frac (13227602854779234292669096194150710637892829614019774274134431498193610912496020866286095821526266977382911040210404698779547267761) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13227602854779234292669096194150710637892829614019774274134431498193610912496020866286095821526266977382911040210404698779547267761 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (13227602854779234292669096194150710637892829614019774274134431498193610912496020866286095821526266977382911040210404698779547267761 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G033082E2AtanP5 * (q11EdgeS003G033082E2AtanDown ^ 2)) = q11EdgeS003G033082E2AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G033082E2AtanDown ^ 2) 5 q11EdgeS003G033082E2AtanP5 q11EdgeS003G033082E2AtanP6 q11EdgeS003G033082E2AtanP5_exact hBridge19
def q11EdgeS003G033082E2AtanSeries : QI := ⟨((-9793094480068868015792391590801025242150189152862118889084225044079351376356590482584458320108260546906423105439282220718568651182924746133570268824170852412379 : Rat) / (45045 * 2 ^ 520)), ((-9793094479928242459837411527540256726130350531523823283252104937472566049697672836211212560604133374846666685378925910941374904349867377769103604077017090593829 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS003G033082E2AtanShifted : QI := ⟨((8554473854433583575648599198424499163562519809782406282828428699702794835450357538652142556309874362672670972955651277758122079877409615333735511708951343220016165746484857109 : Rat) / (4295825958251953125 * 2 ^ 520)), ((8554473854446994673757805633490823414100918407698590353851232098135933007861513663685783623419192226184108080954227815843265159921810020835063764951623059903291264409069795051 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS003G033082E2AtanPositive : QI := ⟨((8554473854433583575648599198424499163562519809782406282828428699702794835450357538652142556309874362672670972955651277758122079877409615333735511708951343220016165746484857109 : Rat) / (4295825958251953125 * 2 ^ 520)), ((8554473854446994673757805633490823414100918407698590353851232098135933007861513663685783623419192226184108080954227815843265159921810020835063764951623059903291264409069795051 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS003G033082E2AtanValue : QI := ⟨((39868392385 : Rat) / 68719476736), ((318947139081 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_18a06e27b39afbd5 : q11EdgeS003G033082E2AtanSeries.lo = N3.frac (-9793094480068868015792391590801025242150189152862118889084225044079351376356590482584458320108260546906423105439282220718568651182924746133570268824170852412379) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G033082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_41519a33cf766757 : q11EdgeS003G033082E2AtanSeries.hi = N3.frac (-9793094479928242459837411527540256726130350531523823283252104937472566049697672836211212560604133374846666685378925910941374904349867377769103604077017090593829) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G033082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G033082E2AtanSeries_exact : atser q11EdgeS003G033082E2AtanRatio = q11EdgeS003G033082E2AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G033082E2AtanRatio q11EdgeS003G033082E2AtanDown q11EdgeS003G033082E2AtanUp q11EdgeS003G033082E2AtanH0 q11EdgeS003G033082E2AtanP6 q11EdgeS003G033082E2AtanSeries
    q11EdgeS003G033082E2AtanDown_exact q11EdgeS003G033082E2AtanUp_exact q11EdgeS003G033082E2AtanH0_exact q11EdgeS003G033082E2AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G033082E2AtanDown = N3.frac (-69735956531) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G033082E2AtanUp = N3.frac (-34867978265) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G033082E2AtanH0 = N3.frac (8935527109111065525163221584005263572516065704492395738391568977737114740980091800257566277010104436025717422282105630900013) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b3e00d0aedbf9df8
  have hBridge7 : q11EdgeS003G033082E2AtanP6 = N3.frac (13227602854779234292669096194150710637892829614019774274134431498193610912496020866286095821526266977382911040210404698779547267761) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_701ed556502297c7
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-69735956531 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 69735956530 rfl
  have hBridge11 : q11EdgeS003G033082E2AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-69735956531 : Int) * (8935527109111065525163221584005263572516065704492395738391568977737114740980091800257566277010104436025717422282105630900013 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (-623127530062541359513875107062112025368178124267621600632524102088363540322347006119151176497428147598459700558354289095593636975334903 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G033082E2AtanDown * q11EdgeS003G033082E2AtanH0) = N3.frac (-623127530062541359513875107062112025368178124267621600632524102088363540322347006119151176497428147598459700558354289095593636975334903) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G033082E2AtanDown) = N3.frac (69735956531) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-69735956531) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (69735956531 : Int) * (13227602854779234292669096194150710637892829614019774274134431498193610912496020866286095821526266977382911040210404698779547267761 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (922439537690216188235036624162351493506853647399872486955470792608426855615749755841796141619656488009475444442352775168008657016440913697091 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G033082E2AtanDown) * q11EdgeS003G033082E2AtanP6) = N3.frac (922439537690216188235036624162351493506853647399872486955470792608426855615749755841796141619656488009475444442352775168008657016440913697091) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (922439537690216188235036624162351493506853647399872486955470792608426855615749755841796141619656488009475444442352775168008657016440913697091 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (922439537690216188235036624162351493506853647399872486955470792608426855615749755841796141619656488009475444442352775168008657016440913697091 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G033082E2AtanDown) * q11EdgeS003G033082E2AtanP6) / (13 : Rat)) = N3.frac (922439537690216188235036624162351493506853647399872486955470792608426855615749755841796141619656488009475444442352775168008657016440913697091) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-623127530062541359513875107062112025368178124267621600632524102088363540322347006119151176497428147598459700558354289095593636975334903 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (922439537690216188235036624162351493506853647399872486955470792608426855615749755841796141619656488009475444442352775168008657016440913697091 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-9793094480068868015792391590801025242150189152862118889084225044079351376356590482584458320108260546906423105439282220718568651182924746133570268824170852412379 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G033082E2AtanDown * q11EdgeS003G033082E2AtanH0) - (((-q11EdgeS003G033082E2AtanDown) * q11EdgeS003G033082E2AtanP6) / (13 : Rat))) = N3.frac (-9793094480068868015792391590801025242150189152862118889084225044079351376356590482584458320108260546906423105439282220718568651182924746133570268824170852412379) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-623127530062541359513875107062112025368178124267621600632524102088363540322347006119151176497428147598459700558354289095593636975334903 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (922439537690216188235036624162351493506853647399872486955470792608426855615749755841796141619656488009475444442352775168008657016440913697091 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-9793094480068861623286395397602840773346383707766268886588448562963016774943997706186348902962452563259161681219820315053738665678192831833577144888638931571749 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G033082E2AtanDown * q11EdgeS003G033082E2AtanH0) + (((-q11EdgeS003G033082E2AtanDown) * q11EdgeS003G033082E2AtanP6) / (13 : Rat))) = N3.frac (-9793094480068861623286395397602840773346383707766268886588448562963016774943997706186348902962452563259161681219820315053738665678192831833577144888638931571749) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-34867978265 : Int) * 1099511627776 - (-69735956531 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS003G033082E2AtanUp - q11EdgeS003G033082E2AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-9793094480068861623286395397602840773346383707766268886588448562963016774943997706186348902962452563259161681219820315053738665678192831833577144888638931571749 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-9793094479928242459837411527540256726130350531523823283252104937472566049697672836211212560604133374846666685378925910941374904349867377769103604077017090593829 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G033082E2AtanDown * q11EdgeS003G033082E2AtanH0) + (((-q11EdgeS003G033082E2AtanDown) * q11EdgeS003G033082E2AtanP6) / (13 : Rat))) + (q11EdgeS003G033082E2AtanUp - q11EdgeS003G033082E2AtanDown)) = N3.frac (-9793094479928242459837411527540256726130350531523823283252104937472566049697672836211212560604133374846666685378925910941374904349867377769103604077017090593829) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G033082E2AtanSeries.lo = N3.frac (-9793094480068868015792391590801025242150189152862118889084225044079351376356590482584458320108260546906423105439282220718568651182924746133570268824170852412379) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_18a06e27b39afbd5
  have hBridge53 : q11EdgeS003G033082E2AtanSeries.hi = N3.frac (-9793094479928242459837411527540256726130350531523823283252104937472566049697672836211212560604133374846666685378925910941374904349867377769103604077017090593829) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_41519a33cf766757
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-9793094480068868015792391590801025242150189152862118889084225044079351376356590482584458320108260546906423105439282220718568651182924746133570268824170852412379 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-9793094480068868015792391590801025242150189152862118889084225044079351376356590482584458320108260546906423105439282220718568651182924746133570268824170852412379 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G033082E2AtanDown * q11EdgeS003G033082E2AtanH0) - (((-q11EdgeS003G033082E2AtanDown) * q11EdgeS003G033082E2AtanP6) / (13 : Rat))) = q11EdgeS003G033082E2AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-9793094479928242459837411527540256726130350531523823283252104937472566049697672836211212560604133374846666685378925910941374904349867377769103604077017090593829 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-9793094479928242459837411527540256726130350531523823283252104937472566049697672836211212560604133374846666685378925910941374904349867377769103604077017090593829 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G033082E2AtanDown * q11EdgeS003G033082E2AtanH0) + (((-q11EdgeS003G033082E2AtanDown) * q11EdgeS003G033082E2AtanP6) / (13 : Rat))) + (q11EdgeS003G033082E2AtanUp - q11EdgeS003G033082E2AtanDown)) = q11EdgeS003G033082E2AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_d8d2ea1acbe85b38 : q11EdgeS003G033082E2AtanShifted.lo = N3.frac (8554473854433583575648599198424499163562519809782406282828428699702794835450357538652142556309874362672670972955651277758122079877409615333735511708951343220016165746484857109) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G033082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_52b624ac44a5680c : q11EdgeS003G033082E2AtanShifted.hi = N3.frac (8554473854446994673757805633490823414100918407698590353851232098135933007861513663685783623419192226184108080954227815843265159921810020835063764951623059903291264409069795051) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G033082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G033082E2AtanShifted_exact : atanS q11EdgeS003G033082E2AtanReduced = q11EdgeS003G033082E2AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G033082E2AtanReduced q11EdgeS003G033082E2AtanRatio q11EdgeS003G033082E2AtanIndex q11EdgeS003G033082E2AtanSeries q11EdgeS003G033082E2AtanShifted
    q11EdgeS003G033082E2AtanIndex_exact q11EdgeS003G033082E2AtanRatio_exact q11EdgeS003G033082E2AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G033082E2AtanSeries.lo = N3.frac (-9793094480068868015792391590801025242150189152862118889084225044079351376356590482584458320108260546906423105439282220718568651182924746133570268824170852412379) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_18a06e27b39afbd5
  have hBridge9 : q11EdgeS003G033082E2AtanSeries.hi = N3.frac (-9793094479928242459837411527540256726130350531523823283252104937472566049697672836211212560604133374846666685378925910941374904349867377769103604077017090593829) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_41519a33cf766757
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((643501108793284386802 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-9793094480068868015792391590801025242150189152862118889084225044079351376356590482584458320108260546906423105439282220718568651182924746133570268824170852412379 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (8554473854433583575648599198424499163562519809782406282828428699702794835450357538652142556309874362672670972955651277758122079877409615333735511708951343220016165746484857109 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS003G033082E2AtanSeries.lo) = N3.frac (8554473854433583575648599198424499163562519809782406282828428699702794835450357538652142556309874362672670972955651277758122079877409615333735511708951343220016165746484857109) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((643501108793284386803 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-9793094479928242459837411527540256726130350531523823283252104937472566049697672836211212560604133374846666685378925910941374904349867377769103604077017090593829 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (8554473854446994673757805633490823414100918407698590353851232098135933007861513663685783623419192226184108080954227815843265159921810020835063764951623059903291264409069795051 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS003G033082E2AtanSeries.hi) = N3.frac (8554473854446994673757805633490823414100918407698590353851232098135933007861513663685783623419192226184108080954227815843265159921810020835063764951623059903291264409069795051) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G033082E2AtanShifted.lo = N3.frac (8554473854433583575648599198424499163562519809782406282828428699702794835450357538652142556309874362672670972955651277758122079877409615333735511708951343220016165746484857109) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d8d2ea1acbe85b38
  have hBridge21 : q11EdgeS003G033082E2AtanShifted.hi = N3.frac (8554473854446994673757805633490823414100918407698590353851232098135933007861513663685783623419192226184108080954227815843265159921810020835063764951623059903291264409069795051) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_52b624ac44a5680c
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (8554473854433583575648599198424499163562519809782406282828428699702794835450357538652142556309874362672670972955651277758122079877409615333735511708951343220016165746484857109 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (8554473854433583575648599198424499163562519809782406282828428699702794835450357538652142556309874362672670972955651277758122079877409615333735511708951343220016165746484857109 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS003G033082E2AtanSeries.lo) = q11EdgeS003G033082E2AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (8554473854446994673757805633490823414100918407698590353851232098135933007861513663685783623419192226184108080954227815843265159921810020835063764951623059903291264409069795051 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (8554473854446994673757805633490823414100918407698590353851232098135933007861513663685783623419192226184108080954227815843265159921810020835063764951623059903291264409069795051 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS003G033082E2AtanSeries.hi) = q11EdgeS003G033082E2AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G033082E2AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_9872d6307a42ca85 : q11EdgeS003G033082E2AtanPositive.lo = N3.frac (8554473854433583575648599198424499163562519809782406282828428699702794835450357538652142556309874362672670972955651277758122079877409615333735511708951343220016165746484857109) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G033082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c816f5fdbb4b9485 : q11EdgeS003G033082E2AtanPositive.hi = N3.frac (8554473854446994673757805633490823414100918407698590353851232098135933007861513663685783623419192226184108080954227815843265159921810020835063764951623059903291264409069795051) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G033082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G033082E2AtanPositive_exact : atanP q11EdgeS003G033082E2AtanMagnitude = q11EdgeS003G033082E2AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G033082E2AtanMagnitude q11EdgeS003G033082E2AtanReduced q11EdgeS003G033082E2AtanShifted q11EdgeS003G033082E2AtanPositive
    q11EdgeS003G033082E2AtanReduced_exact q11EdgeS003G033082E2AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G033082E2AtanMagnitude = N3.frac (391159439372348063561) (596826194825000000000) := rfl
  have hInt5 : 0 < (596826194825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 596826194824999999999 rfl
  have hInt6 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt7 : (391159439372348063561 : Int) * 1 ≤ (1 : Int) * 596826194825000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 205666755452651936439 rfl
  have hBridge8 : q11EdgeS003G033082E2AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G033082E2AtanShifted.lo = N3.frac (8554473854433583575648599198424499163562519809782406282828428699702794835450357538652142556309874362672670972955651277758122079877409615333735511708951343220016165746484857109) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d8d2ea1acbe85b38
  have hBridge10 : q11EdgeS003G033082E2AtanShifted.hi = N3.frac (8554473854446994673757805633490823414100918407698590353851232098135933007861513663685783623419192226184108080954227815843265159921810020835063764951623059903291264409069795051) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_52b624ac44a5680c
  have hBridge11 : q11EdgeS003G033082E2AtanPositive.lo = N3.frac (8554473854433583575648599198424499163562519809782406282828428699702794835450357538652142556309874362672670972955651277758122079877409615333735511708951343220016165746484857109) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9872d6307a42ca85
  have hBridge12 : q11EdgeS003G033082E2AtanPositive.hi = N3.frac (8554473854446994673757805633490823414100918407698590353851232098135933007861513663685783623419192226184108080954227815843265159921810020835063764951623059903291264409069795051) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c816f5fdbb4b9485
  have hInt13 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt14 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt15 : (8554473854433583575648599198424499163562519809782406282828428699702794835450357538652142556309874362672670972955651277758122079877409615333735511708951343220016165746484857109 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (8554473854433583575648599198424499163562519809782406282828428699702794835450357538652142556309874362672670972955651277758122079877409615333735511708951343220016165746484857109 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS003G033082E2AtanShifted.lo = q11EdgeS003G033082E2AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt19 : (8554473854446994673757805633490823414100918407698590353851232098135933007861513663685783623419192226184108080954227815843265159921810020835063764951623059903291264409069795051 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (8554473854446994673757805633490823414100918407698590353851232098135933007861513663685783623419192226184108080954227815843265159921810020835063764951623059903291264409069795051 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS003G033082E2AtanShifted.hi = q11EdgeS003G033082E2AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS003G033082E2AtanValue_exact : atanI q11EdgeS003G033082E2AtanArgument = q11EdgeS003G033082E2AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G033082E2AtanArgument q11EdgeS003G033082E2AtanMagnitude q11EdgeS003G033082E2AtanPositive q11EdgeS003G033082E2AtanValue
    q11EdgeS003G033082E2AtanMagnitude_exact q11EdgeS003G033082E2AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G033082E2AtanArgument = N3.frac (391159439372348063561) (596826194825000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (596826194825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 596826194824999999999 rfl
  have hInt7 : (0 : Int) * 596826194825000000000 ≤ (391159439372348063561 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 391159439372348063561 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G033082E2AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G033082E2AtanPositive.lo = N3.frac (8554473854433583575648599198424499163562519809782406282828428699702794835450357538652142556309874362672670972955651277758122079877409615333735511708951343220016165746484857109) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9872d6307a42ca85
  have hBridge10 : q11EdgeS003G033082E2AtanPositive.hi = N3.frac (8554473854446994673757805633490823414100918407698590353851232098135933007861513663685783623419192226184108080954227815843265159921810020835063764951623059903291264409069795051) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c816f5fdbb4b9485
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (637894278160 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (8554473854433583575648599198424499163562519809782406282828428699702794835450357538652142556309874362672670972955651277758122079877409615333735511708951343220016165746484857109 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 11835438282862305756455717991133051860692220330123792811838600446107903145220722444079883941214762968267660029100598051079112006886300294228658194273188984951779390051355459584 rfl
  have hInt13 : (8554473854433583575648599198424499163562519809782406282828428699702794835450357538652142556309874362672670972955651277758122079877409615333735511708951343220016165746484857109 : Int) * 1099511627776 < ((637894278160 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2909549710405865297018694998226868520467643766277192532388885521481131540684134088391806189667272307618509039551996288781907125224640458780060158253155207048220609948644540415 rfl
  have hBridge14 : (rdn q11EdgeS003G033082E2AtanPositive.lo) = N3.frac (637894278160) 1099511627776 := root129_rdn_cert (637894278160 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((637894278162 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (8554473854446994673757805633490823414100918407698590353851232098135933007861513663685783623419192226184108080954227815843265159921810020835063764951623059903291264409069795051 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 11836108601911337934369528232271018266672025778447765293655554326230874237127138369095932856787537500946289841366529732699045081455252594168669395370944358257545094519718936575 rfl
  have hInt17 : (8554473854446994673757805633490823414100918407698590353851232098135933007861513663685783623419192226184108080954227815843265159921810020835063764951623059903291264409069795051 : Int) * 1099511627776 ≤ (637894278162 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2908879391356833119104884757088902114487838317953220050571931641358160448777718163375757274094497774939879227286064607161974050655688158840048957155399833742454905480281063424 rfl
  have hBridge18 : (rup q11EdgeS003G033082E2AtanPositive.hi) = N3.frac (637894278162) 1099511627776 := root129_rup_cert (637894278162 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G033082E2AtanValue.lo = N3.frac (39868392385) (68719476736) := rfl
  have hBridge20 : q11EdgeS003G033082E2AtanValue.hi = N3.frac (318947139081) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (637894278160 : Int) * 68719476736 = (39868392385 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G033082E2AtanPositive.lo) = q11EdgeS003G033082E2AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (637894278162 : Int) * 549755813888 = (318947139081 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G033082E2AtanPositive.hi) = q11EdgeS003G033082E2AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G033082E2 : EV := ⟨⟨((-236730063681 : Rat) / 1099511627776), ((-118365031839 : Rat) / 549755813888)⟩, ⟨((-1326333888657 : Rat) / 2199023255552), ((-1326333888655 : Rat) / 2199023255552)⟩, ⟨((39868392385 : Rat) / 68719476736), ((318947139081 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS003G033082E2AtU_exact : edge q11EdgeS003G033082E2U q11EdgeS003G033082Y = q11EdgeS003G033082E2 := by
  refine q11Edge082_exact q11EdgeS003G033082E2U q11EdgeS003G033082Y q11EdgeS003G033082E2LogArgument q11EdgeS003G033082E2AtanArgument q11EdgeS003G033082E2LogValue q11EdgeS003G033082E2AtanValue q11EdgeS003G033082E2
    q11EdgeS003G033082E2LogArgument_exact q11EdgeS003G033082E2AtanArgument_exact q11EdgeS003G033082E2LogValue_exact q11EdgeS003G033082E2AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G033082E2U = N3.frac (391159439372348063561) (1304339391976398445000) := rfl
  have hBridge5 : q11EdgeS003G033082Y = N3.frac (119365238965000000) (260867878395279689) := rfl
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
  have hInt17 : 0 < (1304339391976398445000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1304339391976398444999 rfl
  have hInt18 : (0 : Int) * 1304339391976398445000 ≤ (391159439372348063561 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 391159439372348063561 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G033082E2U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (260867878395279689 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 260867878395279688 rfl
  have hInt22 : (0 : Int) * 260867878395279689 ≤ (119365238965000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 119365238965000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G033082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G033082E2LogValue.lo = N3.frac (-1326333888657) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G033082E2LogValue.hi = N3.frac (-1326333888655) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (-1326333888657 : Int) * (2199023255552 : Int) = (-1326333888657 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G033082E2LogValue.lo) = N3.frac (-1326333888657) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (-1326333888655 : Int) * (2199023255552 : Int) = (-1326333888655 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G033082E2LogValue.hi) = N3.frac (-1326333888655) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G033082E2AtanValue.lo = N3.frac (39868392385) (68719476736) := rfl
  have hBridge37 : q11EdgeS003G033082E2AtanValue.hi = N3.frac (318947139081) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((-1326333888657 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-3525357144209 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G033082E2LogValue.lo) - (1 : Rat)) = N3.frac (-3525357144209) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1304339391976398445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2868272656088655936071810416640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (391159439372348063561 : Int) * (-3525357144209 : Int) * (2868272656088655936071810416640000 : Int) = (-1378976724116094444758158175068249 : Int) * 1304339391976398445000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G033082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G033082E2LogValue.lo) - (1 : Rat))) = N3.frac (-1378976724116094444758158175068249) (2868272656088655936071810416640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (260867878395279689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (280104751571157806257012736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (119365238965000000 : Int) * (39868392385 : Int) * (280104751571157806257012736 : Int) = (74357815377904863773828125 : Int) * 260867878395279689 * 68719476736 := rfl
  have hBridge52 : (q11EdgeS003G033082Y * q11EdgeS003G033082E2AtanValue.lo) = N3.frac (74357815377904863773828125) (280104751571157806257012736) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2868272656088655936071810416640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (280104751571157806257012736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2868272656088655936071810416640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1378976724116094444758158175068249 : Int) * 280104751571157806257012736 + (74357815377904863773828125 : Int) * 2868272656088655936071810416640000) * (2868272656088655936071810416640000 : Int) = (-617552694646348639714158175068249 : Int) * 2868272656088655936071810416640000 * 280104751571157806257012736 := rfl
  have hBridge57 : ((q11EdgeS003G033082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G033082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS003G033082Y * q11EdgeS003G033082E2AtanValue.lo)) = N3.frac (-617552694646348639714158175068249) (2868272656088655936071810416640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((-1326333888655 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-3525357144207 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G033082E2LogValue.hi) - (1 : Rat)) = N3.frac (-3525357144207) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1304339391976398445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2868272656088655936071810416640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (391159439372348063561 : Int) * (-3525357144207 : Int) * (2868272656088655936071810416640000 : Int) = (-1378976724115312125879413478941127 : Int) * 1304339391976398445000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G033082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G033082E2LogValue.hi) - (1 : Rat))) = N3.frac (-1378976724115312125879413478941127) (2868272656088655936071810416640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (260867878395279689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2240838012569262450056101888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (119365238965000000 : Int) * (318947139081 : Int) * (2240838012569262450056101888 : Int) = (594862523025103992049453125 : Int) * 260867878395279689 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS003G033082Y * q11EdgeS003G033082E2AtanValue.hi) = N3.frac (594862523025103992049453125) (2240838012569262450056101888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2868272656088655936071810416640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2240838012569262450056101888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2868272656088655936071810416640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1378976724115312125879413478941127 : Int) * 2240838012569262450056101888 + (594862523025103992049453125 : Int) * 2868272656088655936071810416640000) * (2868272656088655936071810416640000 : Int) = (-617552694643179016056113478941127 : Int) * 2868272656088655936071810416640000 * 2240838012569262450056101888 := rfl
  have hBridge77 : ((q11EdgeS003G033082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G033082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS003G033082Y * q11EdgeS003G033082E2AtanValue.hi)) = N3.frac (-617552694643179016056113478941127) (2868272656088655936071810416640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2868272656088655936071810416640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-236730063681 : Int) * 2868272656088655936071810416640000 ≤ (-617552694646348639714158175068249 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2276658621060930497318304167755776 rfl
  have hInt80 : (-617552694646348639714158175068249 : Int) * 1099511627776 < ((-236730063681 : Int)+1) * 2868272656088655936071810416640000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 591614035027725438753506248884223 rfl
  have hBridge81 : (rdn ((q11EdgeS003G033082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G033082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS003G033082Y * q11EdgeS003G033082E2AtanValue.lo))) = N3.frac (-236730063681) 1099511627776 := root129_rdn_cert (-236730063681 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2868272656088655936071810416640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-236730063678 : Int)-1) * 2868272656088655936071810416640000 < (-617552694643179016056113478941127 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25151376577662061269876576616447 rfl
  have hInt84 : (-617552694643179016056113478941127 : Int) * 1099511627776 ≤ (-236730063678 : Int) * 2868272656088655936071810416640000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2843121279510993874801933840023552 rfl
  have hBridge85 : (rup ((q11EdgeS003G033082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G033082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS003G033082Y * q11EdgeS003G033082E2AtanValue.hi))) = N3.frac (-236730063678) 1099511627776 := root129_rup_cert (-236730063678 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G033082E2.g.lo = N3.frac (-236730063681) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-236730063681 : Int) * 1099511627776 = (-236730063681 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G033082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G033082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS003G033082Y * q11EdgeS003G033082E2AtanValue.lo))) = q11EdgeS003G033082E2.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G033082E2.g.hi = N3.frac (-118365031839) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-236730063678 : Int) * 549755813888 = (-118365031839 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G033082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G033082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS003G033082Y * q11EdgeS003G033082E2AtanValue.hi))) = q11EdgeS003G033082E2.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G033082E2.l.lo = N3.frac (-1326333888657) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (-1326333888657 : Int) * 2199023255552 = (-1326333888657 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G033082E2LogValue.lo) = q11EdgeS003G033082E2.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G033082E2.l.hi = N3.frac (-1326333888655) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (-1326333888655 : Int) * 2199023255552 = (-1326333888655 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G033082E2LogValue.hi) = q11EdgeS003G033082E2.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G033082E2.a.lo = N3.frac (39868392385) (68719476736) := rfl
  have hInt107 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (39868392385 : Int) * 68719476736 = (39868392385 : Int) * 68719476736 := rfl
  have hBridge110 : q11EdgeS003G033082E2AtanValue.lo = q11EdgeS003G033082E2.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G033082E2.a.hi = N3.frac (318947139081) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (318947139081 : Int) * 549755813888 = (318947139081 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS003G033082E2AtanValue.hi = q11EdgeS003G033082E2.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G033082E2_exact : edge (q11EdgeS003G033082X - 2) q11EdgeS003G033082Y = q11EdgeS003G033082E2 := by
  rw [q11EdgeS003G033082E2U_exact]
  exact q11EdgeS003G033082E2AtU_exact

end Li2Lean.P0.Q11Data
end
