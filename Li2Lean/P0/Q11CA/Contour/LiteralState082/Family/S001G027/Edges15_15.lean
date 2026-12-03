/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G027.Coordinates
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
def q11EdgeS001G027082E2U : Rat := ((125195766312367196729 : Rat) / 313339100403512605000)
def q11EdgeS001G027082E2LogArgument : Rat := ((17049081910684748245749214420333788299441 : Rat) / 98181391841682553141533422393886025000000)
def q11EdgeS001G027082E2AtanArgument : Rat := ((125195766312367196729 : Rat) / 37082367887500000000)
theorem q11EdgeS001G027082E2U_exact : q11EdgeS001G027082X - 2 = q11EdgeS001G027082E2U := by
  have hBridge1 : q11EdgeS001G027082X = N3.frac (751873967119392406729) (313339100403512605000) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (313339100403512605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (313339100403512605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751873967119392406729 : Int) * 1 - (2 : Int) * 313339100403512605000) * (313339100403512605000 : Int) = (125195766312367196729 : Int) * 313339100403512605000 * 1 := rfl
  have hBridge7 : (q11EdgeS001G027082X - (2 : Rat)) = N3.frac (125195766312367196729) (313339100403512605000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G027082E2U = N3.frac (125195766312367196729) (313339100403512605000) := rfl
  have hInt9 : (313339100403512605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (313339100403512605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (125195766312367196729 : Int) * 313339100403512605000 = (125195766312367196729 : Int) * 313339100403512605000 := rfl
  have hBridge12 : (q11EdgeS001G027082X - (2 : Rat)) = q11EdgeS001G027082E2U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G027082E2LogArgument_exact : q11EdgeS001G027082E2U ^ 2 + q11EdgeS001G027082Y ^ 2 = q11EdgeS001G027082E2LogArgument := by
  have hBridge1 : q11EdgeS001G027082E2U = N3.frac (125195766312367196729) (313339100403512605000) := rfl
  have hInt2 : (313339100403512605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (313339100403512605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (98181391841682553141533422393886025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (125195766312367196729 : Int) * (125195766312367196729 : Int) * (98181391841682553141533422393886025000000 : Int) = (15673979902540857033092964420333788299441 : Int) * 313339100403512605000 * 313339100403512605000 := rfl
  have hBridge6 : (q11EdgeS001G027082E2U * q11EdgeS001G027082E2U) = N3.frac (15673979902540857033092964420333788299441) (98181391841682553141533422393886025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082E2U ^ 2) = (q11EdgeS001G027082E2U * q11EdgeS001G027082E2U) := pow_two q11EdgeS001G027082E2U
  have hBridge8 : (q11EdgeS001G027082E2U ^ 2) = N3.frac (15673979902540857033092964420333788299441) (98181391841682553141533422393886025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G027082Y = N3.frac (7416473577500000) (62667820080702521) := rfl
  have hInt10 : (62667820080702521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (62667820080702521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3927255673667302125661336895755441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7416473577500000 : Int) * (7416473577500000 : Int) * (3927255673667302125661336895755441 : Int) = (55004080325755648506250000000000 : Int) * 62667820080702521 * 62667820080702521 := rfl
  have hBridge14 : (q11EdgeS001G027082Y * q11EdgeS001G027082Y) = N3.frac (55004080325755648506250000000000) (3927255673667302125661336895755441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G027082Y ^ 2) = (q11EdgeS001G027082Y * q11EdgeS001G027082Y) := pow_two q11EdgeS001G027082Y
  have hBridge16 : (q11EdgeS001G027082Y ^ 2) = N3.frac (55004080325755648506250000000000) (3927255673667302125661336895755441) := hBridge15.trans hBridge14
  have hInt17 : (98181391841682553141533422393886025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3927255673667302125661336895755441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (98181391841682553141533422393886025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((15673979902540857033092964420333788299441 : Int) * 3927255673667302125661336895755441 + (55004080325755648506250000000000 : Int) * 98181391841682553141533422393886025000000) * (98181391841682553141533422393886025000000 : Int) = (17049081910684748245749214420333788299441 : Int) * 98181391841682553141533422393886025000000 * 3927255673667302125661336895755441 := rfl
  have hBridge21 : ((q11EdgeS001G027082E2U ^ 2) + (q11EdgeS001G027082Y ^ 2)) = N3.frac (17049081910684748245749214420333788299441) (98181391841682553141533422393886025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G027082E2LogArgument = N3.frac (17049081910684748245749214420333788299441) (98181391841682553141533422393886025000000) := rfl
  have hInt23 : (98181391841682553141533422393886025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (98181391841682553141533422393886025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (17049081910684748245749214420333788299441 : Int) * 98181391841682553141533422393886025000000 = (17049081910684748245749214420333788299441 : Int) * 98181391841682553141533422393886025000000 := rfl
  have hBridge26 : ((q11EdgeS001G027082E2U ^ 2) + (q11EdgeS001G027082Y ^ 2)) = q11EdgeS001G027082E2LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G027082E2AtanArgument_exact : q11EdgeS001G027082E2U / q11EdgeS001G027082Y = q11EdgeS001G027082E2AtanArgument := by
  have hBridge1 : q11EdgeS001G027082E2U = N3.frac (125195766312367196729) (313339100403512605000) := rfl
  have hBridge2 : q11EdgeS001G027082Y = N3.frac (7416473577500000) (62667820080702521) := rfl
  have hInt3 : (313339100403512605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62667820080702521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (37082367887500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (7416473577500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (125195766312367196729 : Int) * 62667820080702521 * (37082367887500000000 : Int) = (125195766312367196729 : Int) * 313339100403512605000 * (7416473577500000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G027082E2U / q11EdgeS001G027082Y) = N3.frac (125195766312367196729) (37082367887500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G027082E2AtanArgument = N3.frac (125195766312367196729) (37082367887500000000) := rfl
  have hInt10 : (37082367887500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (37082367887500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (125195766312367196729 : Int) * 37082367887500000000 = (125195766312367196729 : Int) * 37082367887500000000 := rfl
  have hBridge13 : (q11EdgeS001G027082E2U / q11EdgeS001G027082Y) = q11EdgeS001G027082E2AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G027082E2LogK : Int := -2
def q11EdgeS001G027082E2LogDown : Rat := ((381857772681 : Rat) / 549755813888)
def q11EdgeS001G027082E2LogUp : Rat := ((763715545363 : Rat) / 1099511627776)
def q11EdgeS001G027082E2LogY : Rat := ((-167898041207 : Rat) / 931613586569)
theorem q11EdgeS001G027082E2LogK_exact : logRed q11EdgeS001G027082E2LogArgument = q11EdgeS001G027082E2LogK := by
  have hBridge1 : q11EdgeS001G027082E2LogArgument = N3.frac (17049081910684748245749214420333788299441) (98181391841682553141533422393886025000000) := rfl
  have hInt2 : (98181391841682553141533422393886025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (48246046252020860960612303790272765190161 : Int) * 17049081910684748245749214420333788299441 + (-8377868545026855142226085386004260143167 : Int) * 98181391841682553141533422393886025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G027082E2LogArgument.num = (17049081910684748245749214420333788299441 : Int) ∧ q11EdgeS001G027082E2LogArgument.den = (98181391841682553141533422393886025000000 : Nat) := N3.canonical hInt2 (48246046252020860960612303790272765190161) (-8377868545026855142226085386004260143167) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 133 ≤ 17049081910684748245749214420333788299441 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (17049081910684748245749214420333788299441 : Nat) < 2 ^ (133 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 17049081910684748245749214420333788299441 = 133 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 98181391841682553141533422393886025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (98181391841682553141533422393886025000000 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 98181391841682553141533422393886025000000 = 136 := N3.log2 hInt8 hInt9
  have hInt11 : (-3 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt12 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge13 : ((2 : Rat) ^ 3) = 8 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 8) = N3.frac (1) (8) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-3 : Int) = ((1 : Rat) / 8) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 3 = ((1 : Rat) / 8); rw [hBridge13]
  have hBridge16 : pow2z (-3 : Int) = ((1 : Rat) / 8) := hBridge15
  have hBridge17 : pow2z (-3 : Int) = N3.frac (1) (8) := hBridge16.trans hBridge14
  have hInt18 : (98181391841682553141533422393886025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (12272673980210319142691677799235753125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (17049081910684748245749214420333788299441 : Int) * 8 * (12272673980210319142691677799235753125000 : Int) = (17049081910684748245749214420333788299441 : Int) * 98181391841682553141533422393886025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS001G027082E2LogArgument / pow2z (-3 : Int)) = N3.frac (17049081910684748245749214420333788299441) (12272673980210319142691677799235753125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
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
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : 0 < (12272673980210319142691677799235753125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12272673980210319142691677799235753124999 rfl
  have hInt42 : (4 : Int) * 12272673980210319142691677799235753125000 < (17049081910684748245749214420333788299441 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2056549811212968166480932064058352398322 rfl
  have hBridge43 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G027082E2LogArgument / pow2z (-3 : Int)) := by simpa only [hBridge31, hBridge23] using N3.lt hInt40 hInt41 hInt42
  have hInt44 : (133 : Int) - 136 = -3 := rfl
  have he : (Nat.log2 q11EdgeS001G027082E2LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G027082E2LogArgument.den : Int) = -3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 17049081910684748245749214420333788299441 : Int) - (Nat.log2 98181391841682553141533422393886025000000 : Int)) = -3
    rw [hBridge7, hBridge10]
    exact hInt44
  exact root129_logRed_upper q11EdgeS001G027082E2LogArgument (-3) he hBridge43
theorem q11EdgeS001G027082E2LogDown_exact : rdn (q11EdgeS001G027082E2LogArgument / pow2z q11EdgeS001G027082E2LogK) = q11EdgeS001G027082E2LogDown := by
  have hInt1 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt2 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge3 : ((2 : Rat) ^ 2) = 4 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 4) = N3.frac (1) (4) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-2 : Int) = ((1 : Rat) / 4) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 2 = ((1 : Rat) / 4); rw [hBridge3]
  have hBridge6 : pow2z (-2 : Int) = ((1 : Rat) / 4) := hBridge5
  have hBridge7 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS001G027082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS001G027082E2LogK]
  have hBridge9 : pow2z q11EdgeS001G027082E2LogK = N3.frac (1) (4) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS001G027082E2LogArgument = N3.frac (17049081910684748245749214420333788299441) (98181391841682553141533422393886025000000) := rfl
  have hInt11 : (98181391841682553141533422393886025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (24545347960420638285383355598471506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (17049081910684748245749214420333788299441 : Int) * 4 * (24545347960420638285383355598471506250000 : Int) = (17049081910684748245749214420333788299441 : Int) * 98181391841682553141533422393886025000000 * (1 : Int) := rfl
  have hBridge16 : (q11EdgeS001G027082E2LogArgument / pow2z q11EdgeS001G027082E2LogK) = N3.frac (17049081910684748245749214420333788299441) (24545347960420638285383355598471506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (24545347960420638285383355598471506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt18 : (763715545362 : Int) * 24545347960420638285383355598471506250000 ≤ (17049081910684748245749214420333788299441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10641631418793205850213557034615308373216 rfl
  have hInt19 : (17049081910684748245749214420333788299441 : Int) * 1099511627776 < ((763715545362 : Int)+1) * 24545347960420638285383355598471506250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13903716541627432435169798563856197876783 rfl
  have hBridge20 : (rdn (q11EdgeS001G027082E2LogArgument / pow2z q11EdgeS001G027082E2LogK)) = N3.frac (763715545362) 1099511627776 := root129_rdn_cert (763715545362 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS001G027082E2LogDown = N3.frac (381857772681) (549755813888) := rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (763715545362 : Int) * 549755813888 = (381857772681 : Int) * 1099511627776 := rfl
  have hBridge25 : (rdn (q11EdgeS001G027082E2LogArgument / pow2z q11EdgeS001G027082E2LogK)) = q11EdgeS001G027082E2LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS001G027082E2LogUp_exact : rup (q11EdgeS001G027082E2LogArgument / pow2z q11EdgeS001G027082E2LogK) = q11EdgeS001G027082E2LogUp := by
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
  have hBridge15 : pow2z q11EdgeS001G027082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS001G027082E2LogK]
  have hBridge16 : pow2z q11EdgeS001G027082E2LogK = N3.frac (1) (4) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS001G027082E2LogArgument = N3.frac (17049081910684748245749214420333788299441) (98181391841682553141533422393886025000000) := rfl
  have hInt18 : (98181391841682553141533422393886025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (24545347960420638285383355598471506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (17049081910684748245749214420333788299441 : Int) * 4 * (24545347960420638285383355598471506250000 : Int) = (17049081910684748245749214420333788299441 : Int) * 98181391841682553141533422393886025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS001G027082E2LogArgument / pow2z q11EdgeS001G027082E2LogK) = N3.frac (17049081910684748245749214420333788299441) (24545347960420638285383355598471506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (24545347960420638285383355598471506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt25 : ((763715545363 : Int)-1) * 24545347960420638285383355598471506250000 < (17049081910684748245749214420333788299441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10641631418793205850213557034615308373215 rfl
  have hInt26 : (17049081910684748245749214420333788299441 : Int) * 1099511627776 ≤ (763715545363 : Int) * 24545347960420638285383355598471506250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13903716541627432435169798563856197876784 rfl
  have hBridge27 : (rup (q11EdgeS001G027082E2LogArgument / pow2z q11EdgeS001G027082E2LogK)) = N3.frac (763715545363) 1099511627776 := root129_rup_cert (763715545363 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS001G027082E2LogUp = N3.frac (763715545363) (1099511627776) := rfl
  have hInt29 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (763715545363 : Int) * 1099511627776 = (763715545363 : Int) * 1099511627776 := rfl
  have hBridge32 : (rup (q11EdgeS001G027082E2LogArgument / pow2z q11EdgeS001G027082E2LogK)) = q11EdgeS001G027082E2LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS001G027082E2LogY_exact : logCoordinate q11EdgeS001G027082E2LogDown = q11EdgeS001G027082E2LogY := by
  have hBridge1 : q11EdgeS001G027082E2LogDown = N3.frac (381857772681) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((381857772681 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-167898041207 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS001G027082E2LogDown - (1 : Rat)) = N3.frac (-167898041207) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((381857772681 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (931613586569 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS001G027082E2LogDown + (1 : Rat)) = N3.frac (931613586569) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (931613586569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (931613586569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-167898041207 : Int) * 549755813888 * (931613586569 : Int) = (-167898041207 : Int) * 549755813888 * (931613586569 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G027082E2LogDown - (1 : Rat)) / (q11EdgeS001G027082E2LogDown + (1 : Rat))) = N3.frac (-167898041207) (931613586569) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G027082E2LogDown = ((q11EdgeS001G027082E2LogDown - (1 : Rat)) / (q11EdgeS001G027082E2LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G027082E2LogDown = N3.frac (-167898041207) (931613586569) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G027082E2LogY = N3.frac (-167898041207) (931613586569) := rfl
  have hInt23 : (931613586569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (931613586569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-167898041207 : Int) * 931613586569 = (-167898041207 : Int) * 931613586569 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G027082E2LogDown = q11EdgeS001G027082E2LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G027082E2LogH0 : Rat := ((1725166054232907202105802930164617100711477722009300078224234039943851440118555646865818452311987735462108144678550782682668 : Rat) / 1706323512187583581843054731738326835936372052431104646267501461254958234654493399452151283706874602629241844328936513485465)
def q11EdgeS001G027082E2LogH1 : Rat := ((668418150118393182329355172439003772752554728329541480762886091557141410023591842794469415165539747 : Rat) / 1966028222672470257504859788165613314144455828025993597628477664179202067166788780545679788322661065)
def q11EdgeS001G027082E2LogH2 : Rat := ((463835549731583088755905701408787980421036454887263179805442863353589805408 : Rat) / 2265260335883918035269054505327231872506469212013750933804084290082467740665)
def q11EdgeS001G027082E2LogH3 : Rat := ((76506401777162534518347473480353705458973003369295 : Rat) / 522007195029344760936975640388736168546863312816853)
def q11EdgeS001G027082E2LogH4 : Rat := ((9800650391649839459261012 : Rat) / 85922483593315610061984339)
def q11EdgeS001G027082E2LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G027082E2LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G027082E2LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G027082E2LogP1 : Rat := ((28189752241147470016849 : Rat) / 867903874679955657191761)
def q11EdgeS001G027082E2LogP2 : Rat := ((794662131417278808556920558423087444343888801 : Rat) / 753257135684480174512230361311307602520726281121)
def q11EdgeS001G027082E2LogP3 : Rat := ((22401328600075260637548629646013820430458309296932546672233652408049 : Rat) / 653754786690885435864084994322433440838807853395021914517773243891044081)
def q11EdgeS001G027082E2LogP4 : Rat := ((631487903108652495632088655579084494092438228164841939284246391447185119788888795453217601 : Rat) / 567396312459587375903278438143034145496235448203749956025534679416797133381468623534106721016641)
def q11EdgeS001G027082E2LogP5 : Rat := ((17801487531914653086946286553129724283013971151759728881819831596430119614057665207636020992438867155210733359249 : Rat) / 492445458062794684514590110169791294642531616863233664146465068183249129770416565498456358934162944481743678017009094801)
def q11EdgeS001G027082E2LogP6 : Rat := ((501819523048549836544750366523678769410753234083326963110085429057910214485588015197921422349354284543317342982124355373643096399986401 : Rat) / 427395321121245117025005906587254078335133770860896739419390766712453611969354514157494906269985807504408334931683398759436684744608920285134561)
theorem q11EdgeS001G027082E2LogH6_exact : hsum (q11EdgeS001G027082E2LogY ^ 2) 6 0 = q11EdgeS001G027082E2LogH6 := by
  have hBridge1 : q11EdgeS001G027082E2LogY = N3.frac (-167898041207) (931613586569) := rfl
  have hInt2 : (931613586569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (931613586569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (867903874679955657191761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-167898041207 : Int) * (-167898041207 : Int) * (867903874679955657191761 : Int) = (28189752241147470016849 : Int) * 931613586569 * 931613586569 := rfl
  have hBridge6 : (q11EdgeS001G027082E2LogY * q11EdgeS001G027082E2LogY) = N3.frac (28189752241147470016849) (867903874679955657191761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082E2LogY ^ 2) = (q11EdgeS001G027082E2LogY * q11EdgeS001G027082E2LogY) := pow_two q11EdgeS001G027082E2LogY
  have hBridge8 : (q11EdgeS001G027082E2LogY ^ 2) = N3.frac (28189752241147470016849) (867903874679955657191761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G027082E2LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G027082E2LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G027082E2LogH5_exact : hsum (q11EdgeS001G027082E2LogY ^ 2) 5 1 = q11EdgeS001G027082E2LogH5 := by
  have hBridge1 : q11EdgeS001G027082E2LogY = N3.frac (-167898041207) (931613586569) := rfl
  have hInt2 : (931613586569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (931613586569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (867903874679955657191761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-167898041207 : Int) * (-167898041207 : Int) * (867903874679955657191761 : Int) = (28189752241147470016849 : Int) * 931613586569 * 931613586569 := rfl
  have hBridge6 : (q11EdgeS001G027082E2LogY * q11EdgeS001G027082E2LogY) = N3.frac (28189752241147470016849) (867903874679955657191761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082E2LogY ^ 2) = (q11EdgeS001G027082E2LogY * q11EdgeS001G027082E2LogY) := pow_two q11EdgeS001G027082E2LogY
  have hBridge8 : (q11EdgeS001G027082E2LogY ^ 2) = N3.frac (28189752241147470016849) (867903874679955657191761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G027082E2LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G027082E2LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (867903874679955657191761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (28189752241147470016849 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 867903874679955657191761 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G027082E2LogY ^ 2) * q11EdgeS001G027082E2LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G027082E2LogY ^ 2) * q11EdgeS001G027082E2LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G027082E2LogY ^ 2) * q11EdgeS001G027082E2LogH6)) = q11EdgeS001G027082E2LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G027082E2LogY ^ 2) 5 0 q11EdgeS001G027082E2LogH6 q11EdgeS001G027082E2LogH5 q11EdgeS001G027082E2LogH6_exact hBridge32
theorem q11EdgeS001G027082E2LogH4_exact : hsum (q11EdgeS001G027082E2LogY ^ 2) 4 2 = q11EdgeS001G027082E2LogH4 := by
  have hBridge1 : q11EdgeS001G027082E2LogY = N3.frac (-167898041207) (931613586569) := rfl
  have hInt2 : (931613586569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (931613586569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (867903874679955657191761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-167898041207 : Int) * (-167898041207 : Int) * (867903874679955657191761 : Int) = (28189752241147470016849 : Int) * 931613586569 * 931613586569 := rfl
  have hBridge6 : (q11EdgeS001G027082E2LogY * q11EdgeS001G027082E2LogY) = N3.frac (28189752241147470016849) (867903874679955657191761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082E2LogY ^ 2) = (q11EdgeS001G027082E2LogY * q11EdgeS001G027082E2LogY) := pow_two q11EdgeS001G027082E2LogY
  have hBridge8 : (q11EdgeS001G027082E2LogY ^ 2) = N3.frac (28189752241147470016849) (867903874679955657191761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G027082E2LogH4 = N3.frac (9800650391649839459261012) (85922483593315610061984339) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G027082E2LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (867903874679955657191761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9546942621479512229109371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (28189752241147470016849 : Int) * (1 : Int) * (9546942621479512229109371 : Int) = (28189752241147470016849 : Int) * 867903874679955657191761 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G027082E2LogY ^ 2) * q11EdgeS001G027082E2LogH5) = N3.frac (28189752241147470016849) (9546942621479512229109371) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9546942621479512229109371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (85922483593315610061984339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9546942621479512229109371 + (28189752241147470016849 : Int) * 9) * (85922483593315610061984339 : Int) = (9800650391649839459261012 : Int) * 9 * 9546942621479512229109371 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G027082E2LogY ^ 2) * q11EdgeS001G027082E2LogH5)) = N3.frac (9800650391649839459261012) (85922483593315610061984339) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (85922483593315610061984339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (85922483593315610061984339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9800650391649839459261012 : Int) * 85922483593315610061984339 = (9800650391649839459261012 : Int) * 85922483593315610061984339 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G027082E2LogY ^ 2) * q11EdgeS001G027082E2LogH5)) = q11EdgeS001G027082E2LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G027082E2LogY ^ 2) 4 1 q11EdgeS001G027082E2LogH5 q11EdgeS001G027082E2LogH4 q11EdgeS001G027082E2LogH5_exact hBridge32
theorem q11EdgeS001G027082E2LogH3_exact : hsum (q11EdgeS001G027082E2LogY ^ 2) 3 3 = q11EdgeS001G027082E2LogH3 := by
  have hBridge1 : q11EdgeS001G027082E2LogY = N3.frac (-167898041207) (931613586569) := rfl
  have hInt2 : (931613586569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (931613586569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (867903874679955657191761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-167898041207 : Int) * (-167898041207 : Int) * (867903874679955657191761 : Int) = (28189752241147470016849 : Int) * 931613586569 * 931613586569 := rfl
  have hBridge6 : (q11EdgeS001G027082E2LogY * q11EdgeS001G027082E2LogY) = N3.frac (28189752241147470016849) (867903874679955657191761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082E2LogY ^ 2) = (q11EdgeS001G027082E2LogY * q11EdgeS001G027082E2LogY) := pow_two q11EdgeS001G027082E2LogY
  have hBridge8 : (q11EdgeS001G027082E2LogY ^ 2) = N3.frac (28189752241147470016849) (867903874679955657191761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G027082E2LogH3 = N3.frac (76506401777162534518347473480353705458973003369295) (522007195029344760936975640388736168546863312816853) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G027082E2LogH4 = N3.frac (9800650391649839459261012) (85922483593315610061984339) := rfl
  have hInt19 : (867903874679955657191761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (85922483593315610061984339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (74572456432763537276710805769819452649551901830979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (28189752241147470016849 : Int) * (9800650391649839459261012 : Int) * (74572456432763537276710805769819452649551901830979 : Int) = (276277906342713891662381101504893258488728791188 : Int) * 867903874679955657191761 * 85922483593315610061984339 := rfl
  have hBridge23 : ((q11EdgeS001G027082E2LogY ^ 2) * q11EdgeS001G027082E2LogH4) = N3.frac (276277906342713891662381101504893258488728791188) (74572456432763537276710805769819452649551901830979) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (74572456432763537276710805769819452649551901830979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (522007195029344760936975640388736168546863312816853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 74572456432763537276710805769819452649551901830979 + (276277906342713891662381101504893258488728791188 : Int) * 7) * (522007195029344760936975640388736168546863312816853 : Int) = (76506401777162534518347473480353705458973003369295 : Int) * 7 * 74572456432763537276710805769819452649551901830979 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G027082E2LogY ^ 2) * q11EdgeS001G027082E2LogH4)) = N3.frac (76506401777162534518347473480353705458973003369295) (522007195029344760936975640388736168546863312816853) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (522007195029344760936975640388736168546863312816853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (522007195029344760936975640388736168546863312816853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (76506401777162534518347473480353705458973003369295 : Int) * 522007195029344760936975640388736168546863312816853 = (76506401777162534518347473480353705458973003369295 : Int) * 522007195029344760936975640388736168546863312816853 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G027082E2LogY ^ 2) * q11EdgeS001G027082E2LogH4)) = q11EdgeS001G027082E2LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G027082E2LogY ^ 2) 3 2 q11EdgeS001G027082E2LogH4 q11EdgeS001G027082E2LogH3 q11EdgeS001G027082E2LogH4_exact hBridge32
theorem q11EdgeS001G027082E2LogH2_exact : hsum (q11EdgeS001G027082E2LogY ^ 2) 2 4 = q11EdgeS001G027082E2LogH2 := by
  have hBridge1 : q11EdgeS001G027082E2LogY = N3.frac (-167898041207) (931613586569) := rfl
  have hInt2 : (931613586569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (931613586569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (867903874679955657191761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-167898041207 : Int) * (-167898041207 : Int) * (867903874679955657191761 : Int) = (28189752241147470016849 : Int) * 931613586569 * 931613586569 := rfl
  have hBridge6 : (q11EdgeS001G027082E2LogY * q11EdgeS001G027082E2LogY) = N3.frac (28189752241147470016849) (867903874679955657191761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082E2LogY ^ 2) = (q11EdgeS001G027082E2LogY * q11EdgeS001G027082E2LogY) := pow_two q11EdgeS001G027082E2LogY
  have hBridge8 : (q11EdgeS001G027082E2LogY ^ 2) = N3.frac (28189752241147470016849) (867903874679955657191761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G027082E2LogH2 = N3.frac (463835549731583088755905701408787980421036454887263179805442863353589805408) (2265260335883918035269054505327231872506469212013750933804084290082467740665) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G027082E2LogH3 = N3.frac (76506401777162534518347473480353705458973003369295) (522007195029344760936975640388736168546863312816853) := rfl
  have hInt19 : (867903874679955657191761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (522007195029344760936975640388736168546863312816853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (453052067176783607053810901065446374501293842402750186760816858016493548133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (28189752241147470016849 : Int) * (76506401777162534518347473480353705458973003369295 : Int) * (453052067176783607053810901065446374501293842402750186760816858016493548133 : Int) = (2156696510959896340418960068668321183948522496902598608925201067419251455 : Int) * 867903874679955657191761 * 522007195029344760936975640388736168546863312816853 := rfl
  have hBridge23 : ((q11EdgeS001G027082E2LogY ^ 2) * q11EdgeS001G027082E2LogH3) = N3.frac (2156696510959896340418960068668321183948522496902598608925201067419251455) (453052067176783607053810901065446374501293842402750186760816858016493548133) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (453052067176783607053810901065446374501293842402750186760816858016493548133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2265260335883918035269054505327231872506469212013750933804084290082467740665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 453052067176783607053810901065446374501293842402750186760816858016493548133 + (2156696510959896340418960068668321183948522496902598608925201067419251455 : Int) * 5) * (2265260335883918035269054505327231872506469212013750933804084290082467740665 : Int) = (463835549731583088755905701408787980421036454887263179805442863353589805408 : Int) * 5 * 453052067176783607053810901065446374501293842402750186760816858016493548133 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G027082E2LogY ^ 2) * q11EdgeS001G027082E2LogH3)) = N3.frac (463835549731583088755905701408787980421036454887263179805442863353589805408) (2265260335883918035269054505327231872506469212013750933804084290082467740665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2265260335883918035269054505327231872506469212013750933804084290082467740665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2265260335883918035269054505327231872506469212013750933804084290082467740665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (463835549731583088755905701408787980421036454887263179805442863353589805408 : Int) * 2265260335883918035269054505327231872506469212013750933804084290082467740665 = (463835549731583088755905701408787980421036454887263179805442863353589805408 : Int) * 2265260335883918035269054505327231872506469212013750933804084290082467740665 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G027082E2LogY ^ 2) * q11EdgeS001G027082E2LogH3)) = q11EdgeS001G027082E2LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G027082E2LogY ^ 2) 2 3 q11EdgeS001G027082E2LogH3 q11EdgeS001G027082E2LogH2 q11EdgeS001G027082E2LogH3_exact hBridge32
theorem q11EdgeS001G027082E2LogH1_exact : hsum (q11EdgeS001G027082E2LogY ^ 2) 1 5 = q11EdgeS001G027082E2LogH1 := by
  have hBridge1 : q11EdgeS001G027082E2LogY = N3.frac (-167898041207) (931613586569) := rfl
  have hInt2 : (931613586569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (931613586569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (867903874679955657191761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-167898041207 : Int) * (-167898041207 : Int) * (867903874679955657191761 : Int) = (28189752241147470016849 : Int) * 931613586569 * 931613586569 := rfl
  have hBridge6 : (q11EdgeS001G027082E2LogY * q11EdgeS001G027082E2LogY) = N3.frac (28189752241147470016849) (867903874679955657191761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082E2LogY ^ 2) = (q11EdgeS001G027082E2LogY * q11EdgeS001G027082E2LogY) := pow_two q11EdgeS001G027082E2LogY
  have hBridge8 : (q11EdgeS001G027082E2LogY ^ 2) = N3.frac (28189752241147470016849) (867903874679955657191761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G027082E2LogH1 = N3.frac (668418150118393182329355172439003772752554728329541480762886091557141410023591842794469415165539747) (1966028222672470257504859788165613314144455828025993597628477664179202067166788780545679788322661065) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G027082E2LogH2 = N3.frac (463835549731583088755905701408787980421036454887263179805442863353589805408) (2265260335883918035269054505327231872506469212013750933804084290082467740665) := rfl
  have hInt19 : (867903874679955657191761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2265260335883918035269054505327231872506469212013750933804084290082467740665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1966028222672470257504859788165613314144455828025993597628477664179202067166788780545679788322661065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (28189752241147470016849 : Int) * (463835549731583088755905701408787980421036454887263179805442863353589805408 : Int) * (1966028222672470257504859788165613314144455828025993597628477664179202067166788780545679788322661065 : Int) = (13075409227569763161068576383799334704402785654210281553393536830740720967995582612576152391319392 : Int) * 867903874679955657191761 * 2265260335883918035269054505327231872506469212013750933804084290082467740665 := rfl
  have hBridge23 : ((q11EdgeS001G027082E2LogY ^ 2) * q11EdgeS001G027082E2LogH2) = N3.frac (13075409227569763161068576383799334704402785654210281553393536830740720967995582612576152391319392) (1966028222672470257504859788165613314144455828025993597628477664179202067166788780545679788322661065) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1966028222672470257504859788165613314144455828025993597628477664179202067166788780545679788322661065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1966028222672470257504859788165613314144455828025993597628477664179202067166788780545679788322661065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1966028222672470257504859788165613314144455828025993597628477664179202067166788780545679788322661065 + (13075409227569763161068576383799334704402785654210281553393536830740720967995582612576152391319392 : Int) * 3) * (1966028222672470257504859788165613314144455828025993597628477664179202067166788780545679788322661065 : Int) = (668418150118393182329355172439003772752554728329541480762886091557141410023591842794469415165539747 : Int) * 3 * 1966028222672470257504859788165613314144455828025993597628477664179202067166788780545679788322661065 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G027082E2LogY ^ 2) * q11EdgeS001G027082E2LogH2)) = N3.frac (668418150118393182329355172439003772752554728329541480762886091557141410023591842794469415165539747) (1966028222672470257504859788165613314144455828025993597628477664179202067166788780545679788322661065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1966028222672470257504859788165613314144455828025993597628477664179202067166788780545679788322661065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1966028222672470257504859788165613314144455828025993597628477664179202067166788780545679788322661065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (668418150118393182329355172439003772752554728329541480762886091557141410023591842794469415165539747 : Int) * 1966028222672470257504859788165613314144455828025993597628477664179202067166788780545679788322661065 = (668418150118393182329355172439003772752554728329541480762886091557141410023591842794469415165539747 : Int) * 1966028222672470257504859788165613314144455828025993597628477664179202067166788780545679788322661065 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G027082E2LogY ^ 2) * q11EdgeS001G027082E2LogH2)) = q11EdgeS001G027082E2LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G027082E2LogY ^ 2) 1 4 q11EdgeS001G027082E2LogH2 q11EdgeS001G027082E2LogH1 q11EdgeS001G027082E2LogH2_exact hBridge32
theorem q11EdgeS001G027082E2LogH0_exact : hsum (q11EdgeS001G027082E2LogY ^ 2) 0 6 = q11EdgeS001G027082E2LogH0 := by
  have hBridge1 : q11EdgeS001G027082E2LogY = N3.frac (-167898041207) (931613586569) := rfl
  have hInt2 : (931613586569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (931613586569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (867903874679955657191761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-167898041207 : Int) * (-167898041207 : Int) * (867903874679955657191761 : Int) = (28189752241147470016849 : Int) * 931613586569 * 931613586569 := rfl
  have hBridge6 : (q11EdgeS001G027082E2LogY * q11EdgeS001G027082E2LogY) = N3.frac (28189752241147470016849) (867903874679955657191761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082E2LogY ^ 2) = (q11EdgeS001G027082E2LogY * q11EdgeS001G027082E2LogY) := pow_two q11EdgeS001G027082E2LogY
  have hBridge8 : (q11EdgeS001G027082E2LogY ^ 2) = N3.frac (28189752241147470016849) (867903874679955657191761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G027082E2LogH0 = N3.frac (1725166054232907202105802930164617100711477722009300078224234039943851440118555646865818452311987735462108144678550782682668) (1706323512187583581843054731738326835936372052431104646267501461254958234654493399452151283706874602629241844328936513485465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G027082E2LogH1 = N3.frac (668418150118393182329355172439003772752554728329541480762886091557141410023591842794469415165539747) (1966028222672470257504859788165613314144455828025993597628477664179202067166788780545679788322661065) := rfl
  have hInt19 : (867903874679955657191761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1966028222672470257504859788165613314144455828025993597628477664179202067166788780545679788322661065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1706323512187583581843054731738326835936372052431104646267501461254958234654493399452151283706874602629241844328936513485465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (28189752241147470016849 : Int) * (668418150118393182329355172439003772752554728329541480762886091557141410023591842794469415165539747 : Int) * (1706323512187583581843054731738326835936372052431104646267501461254958234654493399452151283706874602629241844328936513485465 : Int) = (18842542045323620262748198426290264775105669578195431956732578688893205464062247413667168605113132832866300349614269197203 : Int) * 867903874679955657191761 * 1966028222672470257504859788165613314144455828025993597628477664179202067166788780545679788322661065 := rfl
  have hBridge23 : ((q11EdgeS001G027082E2LogY ^ 2) * q11EdgeS001G027082E2LogH1) = N3.frac (18842542045323620262748198426290264775105669578195431956732578688893205464062247413667168605113132832866300349614269197203) (1706323512187583581843054731738326835936372052431104646267501461254958234654493399452151283706874602629241844328936513485465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1706323512187583581843054731738326835936372052431104646267501461254958234654493399452151283706874602629241844328936513485465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1706323512187583581843054731738326835936372052431104646267501461254958234654493399452151283706874602629241844328936513485465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1706323512187583581843054731738326835936372052431104646267501461254958234654493399452151283706874602629241844328936513485465 + (18842542045323620262748198426290264775105669578195431956732578688893205464062247413667168605113132832866300349614269197203 : Int) * 1) * (1706323512187583581843054731738326835936372052431104646267501461254958234654493399452151283706874602629241844328936513485465 : Int) = (1725166054232907202105802930164617100711477722009300078224234039943851440118555646865818452311987735462108144678550782682668 : Int) * 1 * 1706323512187583581843054731738326835936372052431104646267501461254958234654493399452151283706874602629241844328936513485465 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G027082E2LogY ^ 2) * q11EdgeS001G027082E2LogH1)) = N3.frac (1725166054232907202105802930164617100711477722009300078224234039943851440118555646865818452311987735462108144678550782682668) (1706323512187583581843054731738326835936372052431104646267501461254958234654493399452151283706874602629241844328936513485465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1706323512187583581843054731738326835936372052431104646267501461254958234654493399452151283706874602629241844328936513485465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1706323512187583581843054731738326835936372052431104646267501461254958234654493399452151283706874602629241844328936513485465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1725166054232907202105802930164617100711477722009300078224234039943851440118555646865818452311987735462108144678550782682668 : Int) * 1706323512187583581843054731738326835936372052431104646267501461254958234654493399452151283706874602629241844328936513485465 = (1725166054232907202105802930164617100711477722009300078224234039943851440118555646865818452311987735462108144678550782682668 : Int) * 1706323512187583581843054731738326835936372052431104646267501461254958234654493399452151283706874602629241844328936513485465 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G027082E2LogY ^ 2) * q11EdgeS001G027082E2LogH1)) = q11EdgeS001G027082E2LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G027082E2LogY ^ 2) 0 5 q11EdgeS001G027082E2LogH1 q11EdgeS001G027082E2LogH0 q11EdgeS001G027082E2LogH1_exact hBridge32
theorem q11EdgeS001G027082E2LogP0_exact : (q11EdgeS001G027082E2LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G027082E2LogP0 := by
  have hBridge1 : q11EdgeS001G027082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G027082E2LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G027082E2LogP1_exact : (q11EdgeS001G027082E2LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G027082E2LogP1 := by
  have hBridge1 : q11EdgeS001G027082E2LogP1 = N3.frac (28189752241147470016849) (867903874679955657191761) := rfl
  have hBridge2 : q11EdgeS001G027082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G027082E2LogY = N3.frac (-167898041207) (931613586569) := rfl
  have hInt4 : (931613586569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (931613586569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (867903874679955657191761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-167898041207 : Int) * (-167898041207 : Int) * (867903874679955657191761 : Int) = (28189752241147470016849 : Int) * 931613586569 * 931613586569 := rfl
  have hBridge8 : (q11EdgeS001G027082E2LogY * q11EdgeS001G027082E2LogY) = N3.frac (28189752241147470016849) (867903874679955657191761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G027082E2LogY ^ 2) = (q11EdgeS001G027082E2LogY * q11EdgeS001G027082E2LogY) := pow_two q11EdgeS001G027082E2LogY
  have hBridge10 : (q11EdgeS001G027082E2LogY ^ 2) = N3.frac (28189752241147470016849) (867903874679955657191761) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (867903874679955657191761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (867903874679955657191761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (28189752241147470016849 : Int) * (867903874679955657191761 : Int) = (28189752241147470016849 : Int) * 1 * 867903874679955657191761 := rfl
  have hBridge15 : (q11EdgeS001G027082E2LogP0 * (q11EdgeS001G027082E2LogY ^ 2)) = N3.frac (28189752241147470016849) (867903874679955657191761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (867903874679955657191761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (867903874679955657191761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (28189752241147470016849 : Int) * 867903874679955657191761 = (28189752241147470016849 : Int) * 867903874679955657191761 := rfl
  have hBridge19 : (q11EdgeS001G027082E2LogP0 * (q11EdgeS001G027082E2LogY ^ 2)) = q11EdgeS001G027082E2LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G027082E2LogY ^ 2) 0 q11EdgeS001G027082E2LogP0 q11EdgeS001G027082E2LogP1 q11EdgeS001G027082E2LogP0_exact hBridge19
theorem q11EdgeS001G027082E2LogP2_exact : (q11EdgeS001G027082E2LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G027082E2LogP2 := by
  have hBridge1 : q11EdgeS001G027082E2LogP2 = N3.frac (794662131417278808556920558423087444343888801) (753257135684480174512230361311307602520726281121) := rfl
  have hBridge2 : q11EdgeS001G027082E2LogP1 = N3.frac (28189752241147470016849) (867903874679955657191761) := rfl
  have hBridge3 : q11EdgeS001G027082E2LogY = N3.frac (-167898041207) (931613586569) := rfl
  have hInt4 : (931613586569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (931613586569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (867903874679955657191761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-167898041207 : Int) * (-167898041207 : Int) * (867903874679955657191761 : Int) = (28189752241147470016849 : Int) * 931613586569 * 931613586569 := rfl
  have hBridge8 : (q11EdgeS001G027082E2LogY * q11EdgeS001G027082E2LogY) = N3.frac (28189752241147470016849) (867903874679955657191761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G027082E2LogY ^ 2) = (q11EdgeS001G027082E2LogY * q11EdgeS001G027082E2LogY) := pow_two q11EdgeS001G027082E2LogY
  have hBridge10 : (q11EdgeS001G027082E2LogY ^ 2) = N3.frac (28189752241147470016849) (867903874679955657191761) := hBridge9.trans hBridge8
  have hInt11 : (867903874679955657191761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (867903874679955657191761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (753257135684480174512230361311307602520726281121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (28189752241147470016849 : Int) * (28189752241147470016849 : Int) * (753257135684480174512230361311307602520726281121 : Int) = (794662131417278808556920558423087444343888801 : Int) * 867903874679955657191761 * 867903874679955657191761 := rfl
  have hBridge15 : (q11EdgeS001G027082E2LogP1 * (q11EdgeS001G027082E2LogY ^ 2)) = N3.frac (794662131417278808556920558423087444343888801) (753257135684480174512230361311307602520726281121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (753257135684480174512230361311307602520726281121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (753257135684480174512230361311307602520726281121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (794662131417278808556920558423087444343888801 : Int) * 753257135684480174512230361311307602520726281121 = (794662131417278808556920558423087444343888801 : Int) * 753257135684480174512230361311307602520726281121 := rfl
  have hBridge19 : (q11EdgeS001G027082E2LogP1 * (q11EdgeS001G027082E2LogY ^ 2)) = q11EdgeS001G027082E2LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G027082E2LogY ^ 2) 1 q11EdgeS001G027082E2LogP1 q11EdgeS001G027082E2LogP2 q11EdgeS001G027082E2LogP1_exact hBridge19
theorem q11EdgeS001G027082E2LogP3_exact : (q11EdgeS001G027082E2LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G027082E2LogP3 := by
  have hBridge1 : q11EdgeS001G027082E2LogP3 = N3.frac (22401328600075260637548629646013820430458309296932546672233652408049) (653754786690885435864084994322433440838807853395021914517773243891044081) := rfl
  have hBridge2 : q11EdgeS001G027082E2LogP2 = N3.frac (794662131417278808556920558423087444343888801) (753257135684480174512230361311307602520726281121) := rfl
  have hBridge3 : q11EdgeS001G027082E2LogY = N3.frac (-167898041207) (931613586569) := rfl
  have hInt4 : (931613586569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (931613586569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (867903874679955657191761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-167898041207 : Int) * (-167898041207 : Int) * (867903874679955657191761 : Int) = (28189752241147470016849 : Int) * 931613586569 * 931613586569 := rfl
  have hBridge8 : (q11EdgeS001G027082E2LogY * q11EdgeS001G027082E2LogY) = N3.frac (28189752241147470016849) (867903874679955657191761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G027082E2LogY ^ 2) = (q11EdgeS001G027082E2LogY * q11EdgeS001G027082E2LogY) := pow_two q11EdgeS001G027082E2LogY
  have hBridge10 : (q11EdgeS001G027082E2LogY ^ 2) = N3.frac (28189752241147470016849) (867903874679955657191761) := hBridge9.trans hBridge8
  have hInt11 : (753257135684480174512230361311307602520726281121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (867903874679955657191761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (653754786690885435864084994322433440838807853395021914517773243891044081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (794662131417278808556920558423087444343888801 : Int) * (28189752241147470016849 : Int) * (653754786690885435864084994322433440838807853395021914517773243891044081 : Int) = (22401328600075260637548629646013820430458309296932546672233652408049 : Int) * 753257135684480174512230361311307602520726281121 * 867903874679955657191761 := rfl
  have hBridge15 : (q11EdgeS001G027082E2LogP2 * (q11EdgeS001G027082E2LogY ^ 2)) = N3.frac (22401328600075260637548629646013820430458309296932546672233652408049) (653754786690885435864084994322433440838807853395021914517773243891044081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (653754786690885435864084994322433440838807853395021914517773243891044081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (653754786690885435864084994322433440838807853395021914517773243891044081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (22401328600075260637548629646013820430458309296932546672233652408049 : Int) * 653754786690885435864084994322433440838807853395021914517773243891044081 = (22401328600075260637548629646013820430458309296932546672233652408049 : Int) * 653754786690885435864084994322433440838807853395021914517773243891044081 := rfl
  have hBridge19 : (q11EdgeS001G027082E2LogP2 * (q11EdgeS001G027082E2LogY ^ 2)) = q11EdgeS001G027082E2LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G027082E2LogY ^ 2) 2 q11EdgeS001G027082E2LogP2 q11EdgeS001G027082E2LogP3 q11EdgeS001G027082E2LogP2_exact hBridge19
theorem q11EdgeS001G027082E2LogP4_exact : (q11EdgeS001G027082E2LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G027082E2LogP4 := by
  have hBridge1 : q11EdgeS001G027082E2LogP4 = N3.frac (631487903108652495632088655579084494092438228164841939284246391447185119788888795453217601) (567396312459587375903278438143034145496235448203749956025534679416797133381468623534106721016641) := rfl
  have hBridge2 : q11EdgeS001G027082E2LogP3 = N3.frac (22401328600075260637548629646013820430458309296932546672233652408049) (653754786690885435864084994322433440838807853395021914517773243891044081) := rfl
  have hBridge3 : q11EdgeS001G027082E2LogY = N3.frac (-167898041207) (931613586569) := rfl
  have hInt4 : (931613586569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (931613586569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (867903874679955657191761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-167898041207 : Int) * (-167898041207 : Int) * (867903874679955657191761 : Int) = (28189752241147470016849 : Int) * 931613586569 * 931613586569 := rfl
  have hBridge8 : (q11EdgeS001G027082E2LogY * q11EdgeS001G027082E2LogY) = N3.frac (28189752241147470016849) (867903874679955657191761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G027082E2LogY ^ 2) = (q11EdgeS001G027082E2LogY * q11EdgeS001G027082E2LogY) := pow_two q11EdgeS001G027082E2LogY
  have hBridge10 : (q11EdgeS001G027082E2LogY ^ 2) = N3.frac (28189752241147470016849) (867903874679955657191761) := hBridge9.trans hBridge8
  have hInt11 : (653754786690885435864084994322433440838807853395021914517773243891044081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (867903874679955657191761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (567396312459587375903278438143034145496235448203749956025534679416797133381468623534106721016641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (22401328600075260637548629646013820430458309296932546672233652408049 : Int) * (28189752241147470016849 : Int) * (567396312459587375903278438143034145496235448203749956025534679416797133381468623534106721016641 : Int) = (631487903108652495632088655579084494092438228164841939284246391447185119788888795453217601 : Int) * 653754786690885435864084994322433440838807853395021914517773243891044081 * 867903874679955657191761 := rfl
  have hBridge15 : (q11EdgeS001G027082E2LogP3 * (q11EdgeS001G027082E2LogY ^ 2)) = N3.frac (631487903108652495632088655579084494092438228164841939284246391447185119788888795453217601) (567396312459587375903278438143034145496235448203749956025534679416797133381468623534106721016641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (567396312459587375903278438143034145496235448203749956025534679416797133381468623534106721016641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (567396312459587375903278438143034145496235448203749956025534679416797133381468623534106721016641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (631487903108652495632088655579084494092438228164841939284246391447185119788888795453217601 : Int) * 567396312459587375903278438143034145496235448203749956025534679416797133381468623534106721016641 = (631487903108652495632088655579084494092438228164841939284246391447185119788888795453217601 : Int) * 567396312459587375903278438143034145496235448203749956025534679416797133381468623534106721016641 := rfl
  have hBridge19 : (q11EdgeS001G027082E2LogP3 * (q11EdgeS001G027082E2LogY ^ 2)) = q11EdgeS001G027082E2LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G027082E2LogY ^ 2) 3 q11EdgeS001G027082E2LogP3 q11EdgeS001G027082E2LogP4 q11EdgeS001G027082E2LogP3_exact hBridge19
theorem q11EdgeS001G027082E2LogP5_exact : (q11EdgeS001G027082E2LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G027082E2LogP5 := by
  have hBridge1 : q11EdgeS001G027082E2LogP5 = N3.frac (17801487531914653086946286553129724283013971151759728881819831596430119614057665207636020992438867155210733359249) (492445458062794684514590110169791294642531616863233664146465068183249129770416565498456358934162944481743678017009094801) := rfl
  have hBridge2 : q11EdgeS001G027082E2LogP4 = N3.frac (631487903108652495632088655579084494092438228164841939284246391447185119788888795453217601) (567396312459587375903278438143034145496235448203749956025534679416797133381468623534106721016641) := rfl
  have hBridge3 : q11EdgeS001G027082E2LogY = N3.frac (-167898041207) (931613586569) := rfl
  have hInt4 : (931613586569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (931613586569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (867903874679955657191761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-167898041207 : Int) * (-167898041207 : Int) * (867903874679955657191761 : Int) = (28189752241147470016849 : Int) * 931613586569 * 931613586569 := rfl
  have hBridge8 : (q11EdgeS001G027082E2LogY * q11EdgeS001G027082E2LogY) = N3.frac (28189752241147470016849) (867903874679955657191761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G027082E2LogY ^ 2) = (q11EdgeS001G027082E2LogY * q11EdgeS001G027082E2LogY) := pow_two q11EdgeS001G027082E2LogY
  have hBridge10 : (q11EdgeS001G027082E2LogY ^ 2) = N3.frac (28189752241147470016849) (867903874679955657191761) := hBridge9.trans hBridge8
  have hInt11 : (567396312459587375903278438143034145496235448203749956025534679416797133381468623534106721016641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (867903874679955657191761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (492445458062794684514590110169791294642531616863233664146465068183249129770416565498456358934162944481743678017009094801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (631487903108652495632088655579084494092438228164841939284246391447185119788888795453217601 : Int) * (28189752241147470016849 : Int) * (492445458062794684514590110169791294642531616863233664146465068183249129770416565498456358934162944481743678017009094801 : Int) = (17801487531914653086946286553129724283013971151759728881819831596430119614057665207636020992438867155210733359249 : Int) * 567396312459587375903278438143034145496235448203749956025534679416797133381468623534106721016641 * 867903874679955657191761 := rfl
  have hBridge15 : (q11EdgeS001G027082E2LogP4 * (q11EdgeS001G027082E2LogY ^ 2)) = N3.frac (17801487531914653086946286553129724283013971151759728881819831596430119614057665207636020992438867155210733359249) (492445458062794684514590110169791294642531616863233664146465068183249129770416565498456358934162944481743678017009094801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (492445458062794684514590110169791294642531616863233664146465068183249129770416565498456358934162944481743678017009094801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (492445458062794684514590110169791294642531616863233664146465068183249129770416565498456358934162944481743678017009094801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (17801487531914653086946286553129724283013971151759728881819831596430119614057665207636020992438867155210733359249 : Int) * 492445458062794684514590110169791294642531616863233664146465068183249129770416565498456358934162944481743678017009094801 = (17801487531914653086946286553129724283013971151759728881819831596430119614057665207636020992438867155210733359249 : Int) * 492445458062794684514590110169791294642531616863233664146465068183249129770416565498456358934162944481743678017009094801 := rfl
  have hBridge19 : (q11EdgeS001G027082E2LogP4 * (q11EdgeS001G027082E2LogY ^ 2)) = q11EdgeS001G027082E2LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G027082E2LogY ^ 2) 4 q11EdgeS001G027082E2LogP4 q11EdgeS001G027082E2LogP5 q11EdgeS001G027082E2LogP4_exact hBridge19
theorem q11EdgeS001G027082E2LogP6_exact : (q11EdgeS001G027082E2LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G027082E2LogP6 := by
  have hBridge1 : q11EdgeS001G027082E2LogP6 = N3.frac (501819523048549836544750366523678769410753234083326963110085429057910214485588015197921422349354284543317342982124355373643096399986401) (427395321121245117025005906587254078335133770860896739419390766712453611969354514157494906269985807504408334931683398759436684744608920285134561) := rfl
  have hBridge2 : q11EdgeS001G027082E2LogP5 = N3.frac (17801487531914653086946286553129724283013971151759728881819831596430119614057665207636020992438867155210733359249) (492445458062794684514590110169791294642531616863233664146465068183249129770416565498456358934162944481743678017009094801) := rfl
  have hBridge3 : q11EdgeS001G027082E2LogY = N3.frac (-167898041207) (931613586569) := rfl
  have hInt4 : (931613586569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (931613586569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (867903874679955657191761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-167898041207 : Int) * (-167898041207 : Int) * (867903874679955657191761 : Int) = (28189752241147470016849 : Int) * 931613586569 * 931613586569 := rfl
  have hBridge8 : (q11EdgeS001G027082E2LogY * q11EdgeS001G027082E2LogY) = N3.frac (28189752241147470016849) (867903874679955657191761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G027082E2LogY ^ 2) = (q11EdgeS001G027082E2LogY * q11EdgeS001G027082E2LogY) := pow_two q11EdgeS001G027082E2LogY
  have hBridge10 : (q11EdgeS001G027082E2LogY ^ 2) = N3.frac (28189752241147470016849) (867903874679955657191761) := hBridge9.trans hBridge8
  have hInt11 : (492445458062794684514590110169791294642531616863233664146465068183249129770416565498456358934162944481743678017009094801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (867903874679955657191761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (427395321121245117025005906587254078335133770860896739419390766712453611969354514157494906269985807504408334931683398759436684744608920285134561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (17801487531914653086946286553129724283013971151759728881819831596430119614057665207636020992438867155210733359249 : Int) * (28189752241147470016849 : Int) * (427395321121245117025005906587254078335133770860896739419390766712453611969354514157494906269985807504408334931683398759436684744608920285134561 : Int) = (501819523048549836544750366523678769410753234083326963110085429057910214485588015197921422349354284543317342982124355373643096399986401 : Int) * 492445458062794684514590110169791294642531616863233664146465068183249129770416565498456358934162944481743678017009094801 * 867903874679955657191761 := rfl
  have hBridge15 : (q11EdgeS001G027082E2LogP5 * (q11EdgeS001G027082E2LogY ^ 2)) = N3.frac (501819523048549836544750366523678769410753234083326963110085429057910214485588015197921422349354284543317342982124355373643096399986401) (427395321121245117025005906587254078335133770860896739419390766712453611969354514157494906269985807504408334931683398759436684744608920285134561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (427395321121245117025005906587254078335133770860896739419390766712453611969354514157494906269985807504408334931683398759436684744608920285134561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (427395321121245117025005906587254078335133770860896739419390766712453611969354514157494906269985807504408334931683398759436684744608920285134561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (501819523048549836544750366523678769410753234083326963110085429057910214485588015197921422349354284543317342982124355373643096399986401 : Int) * 427395321121245117025005906587254078335133770860896739419390766712453611969354514157494906269985807504408334931683398759436684744608920285134561 = (501819523048549836544750366523678769410753234083326963110085429057910214485588015197921422349354284543317342982124355373643096399986401 : Int) * 427395321121245117025005906587254078335133770860896739419390766712453611969354514157494906269985807504408334931683398759436684744608920285134561 := rfl
  have hBridge19 : (q11EdgeS001G027082E2LogP5 * (q11EdgeS001G027082E2LogY ^ 2)) = q11EdgeS001G027082E2LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G027082E2LogY ^ 2) 5 q11EdgeS001G027082E2LogP5 q11EdgeS001G027082E2LogP6 q11EdgeS001G027082E2LogP5_exact hBridge19
def q11EdgeS001G027082E2LogPositive : QI := ⟨((-1924937381769 : Rat) / 1099511627776), ((-481234345201 : Rat) / 274877906944)⟩
theorem q11EdgeS001G027082E2LogPositive_exact : logPos q11EdgeS001G027082E2LogArgument q11EdgeS001G027082E2LogK = q11EdgeS001G027082E2LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G027082E2LogArgument q11EdgeS001G027082E2LogK q11EdgeS001G027082E2LogDown q11EdgeS001G027082E2LogUp q11EdgeS001G027082E2LogY q11EdgeS001G027082E2LogH0 q11EdgeS001G027082E2LogP6 q11EdgeS001G027082E2LogPositive
    q11EdgeS001G027082E2LogDown_exact q11EdgeS001G027082E2LogUp_exact q11EdgeS001G027082E2LogY_exact q11EdgeS001G027082E2LogH0_exact q11EdgeS001G027082E2LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G027082E2LogDown = N3.frac (381857772681) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G027082E2LogUp = N3.frac (763715545363) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G027082E2LogY = N3.frac (-167898041207) (931613586569) := rfl
  have hBridge7 : q11EdgeS001G027082E2LogH0 = N3.frac (1725166054232907202105802930164617100711477722009300078224234039943851440118555646865818452311987735462108144678550782682668) (1706323512187583581843054731738326835936372052431104646267501461254958234654493399452151283706874602629241844328936513485465) := rfl
  have hBridge8 : q11EdgeS001G027082E2LogP6 = N3.frac (501819523048549836544750366523678769410753234083326963110085429057910214485588015197921422349354284543317342982124355373643096399986401) (427395321121245117025005906587254078335133770860896739419390766712453611969354514157494906269985807504408334931683398759436684744608920285134561) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (381857772681 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 381857772680 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G027082E2LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (931613586569 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 931613586568 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-167898041207 : Int) * 1 < (0 : Int) * 931613586569 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 167898041206 rfl
  have hBridge16 : q11EdgeS001G027082E2LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G027082E2LogY) = N3.frac (167898041207) (931613586569) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-167898041207) (931613586569))
  have hInt18 : (931613586569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1706323512187583581843054731738326835936372052431104646267501461254958234654493399452151283706874602629241844328936513485465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1589634167036087523790267765897708819625825205243317115283827095306180032720773302395355837116938901836964671952572918317696283700719585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-167898041207 : Int) * (1725166054232907202105802930164617100711477722009300078224234039943851440118555646865818452311987735462108144678550782682668 : Int) * (1589634167036087523790267765897708819625825205243317115283827095306180032720773302395355837116938901836964671952572918317696283700719585 : Int) = (-289652001262514250194567177542600225268632555587779955370920770224504853059311548962799726906059081228695648462329637079896693868700276 : Int) * 931613586569 * 1706323512187583581843054731738326835936372052431104646267501461254958234654493399452151283706874602629241844328936513485465 := rfl
  have hBridge22 : (q11EdgeS001G027082E2LogY * q11EdgeS001G027082E2LogH0) = N3.frac (-289652001262514250194567177542600225268632555587779955370920770224504853059311548962799726906059081228695648462329637079896693868700276) (1589634167036087523790267765897708819625825205243317115283827095306180032720773302395355837116938901836964671952572918317696283700719585) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1589634167036087523790267765897708819625825205243317115283827095306180032720773302395355837116938901836964671952572918317696283700719585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1589634167036087523790267765897708819625825205243317115283827095306180032720773302395355837116938901836964671952572918317696283700719585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-289652001262514250194567177542600225268632555587779955370920770224504853059311548962799726906059081228695648462329637079896693868700276 : Int) * (1589634167036087523790267765897708819625825205243317115283827095306180032720773302395355837116938901836964671952572918317696283700719585 : Int) = (-579304002525028500389134355085200450537265111175559910741841540449009706118623097925599453812118162457391296924659274159793387737400552 : Int) * 1 * 1589634167036087523790267765897708819625825205243317115283827095306180032720773302395355837116938901836964671952572918317696283700719585 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G027082E2LogY * q11EdgeS001G027082E2LogH0)) = N3.frac (-579304002525028500389134355085200450537265111175559910741841540449009706118623097925599453812118162457391296924659274159793387737400552) (1589634167036087523790267765897708819625825205243317115283827095306180032720773302395355837116938901836964671952572918317696283700719585) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (931613586569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (427395321121245117025005906587254078335133770860896739419390766712453611969354514157494906269985807504408334931683398759436684744608920285134561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (398167287992572641974643875894161154659066452634113434206056434841911686564808986250114316962529963965909484184002978711074615108996084014104826507987311209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (167898041207 : Int) * (501819523048549836544750366523678769410753234083326963110085429057910214485588015197921422349354284543317342982124355373643096399986401 : Int) * (398167287992572641974643875894161154659066452634113434206056434841911686564808986250114316962529963965909484184002978711074615108996084014104826507987311209 : Int) = (84254514959282506717783611538120971367757697605030947323911292245255284381007464883325953230359936416095898428490467282922240481075990109337626007 : Int) * 931613586569 * 427395321121245117025005906587254078335133770860896739419390766712453611969354514157494906269985807504408334931683398759436684744608920285134561 := rfl
  have hBridge32 : ((-q11EdgeS001G027082E2LogY) * q11EdgeS001G027082E2LogP6) = N3.frac (84254514959282506717783611538120971367757697605030947323911292245255284381007464883325953230359936416095898428490467282922240481075990109337626007) (398167287992572641974643875894161154659066452634113434206056434841911686564808986250114316962529963965909484184002978711074615108996084014104826507987311209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (931613586569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (931613586569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (867903874679955657191761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-167898041207 : Int) * (-167898041207 : Int) * (867903874679955657191761 : Int) = (28189752241147470016849 : Int) * 931613586569 * 931613586569 := rfl
  have hBridge37 : (q11EdgeS001G027082E2LogY * q11EdgeS001G027082E2LogY) = N3.frac (28189752241147470016849) (867903874679955657191761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G027082E2LogY ^ 2) = (q11EdgeS001G027082E2LogY * q11EdgeS001G027082E2LogY) := pow_two q11EdgeS001G027082E2LogY
  have hBridge39 : (q11EdgeS001G027082E2LogY ^ 2) = N3.frac (28189752241147470016849) (867903874679955657191761) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (867903874679955657191761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (867903874679955657191761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 867903874679955657191761 - (28189752241147470016849 : Int) * 1) * (867903874679955657191761 : Int) = (839714122438808187174912 : Int) * 1 * 867903874679955657191761 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G027082E2LogY ^ 2)) = N3.frac (839714122438808187174912) (867903874679955657191761) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (398167287992572641974643875894161154659066452634113434206056434841911686564808986250114316962529963965909484184002978711074615108996084014104826507987311209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (867903874679955657191761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (385234706947028590032642317604051662580973601965073665101947147376082115073985933543998411424989931676016947572963996602247471544954830488489083423925731328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (839714122438808187174912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (84254514959282506717783611538120971367757697605030947323911292245255284381007464883325953230359936416095898428490467282922240481075990109337626007 : Int) * 867903874679955657191761 * (385234706947028590032642317604051662580973601965073665101947147376082115073985933543998411424989931676016947572963996602247471544954830488489083423925731328 : Int) = (84254514959282506717783611538120971367757697605030947323911292245255284381007464883325953230359936416095898428490467282922240481075990109337626007 : Int) * 398167287992572641974643875894161154659066452634113434206056434841911686564808986250114316962529963965909484184002978711074615108996084014104826507987311209 * (839714122438808187174912 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G027082E2LogY) * q11EdgeS001G027082E2LogP6) / ((1 : Rat) - (q11EdgeS001G027082E2LogY ^ 2))) = N3.frac (84254514959282506717783611538120971367757697605030947323911292245255284381007464883325953230359936416095898428490467282922240481075990109337626007) (385234706947028590032642317604051662580973601965073665101947147376082115073985933543998411424989931676016947572963996602247471544954830488489083423925731328) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (385234706947028590032642317604051662580973601965073665101947147376082115073985933543998411424989931676016947572963996602247471544954830488489083423925731328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (192617353473514295016321158802025831290486800982536832550973573688041057536992966771999205712494965838008473786481998301123735772477415244244541711962865664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (84254514959282506717783611538120971367757697605030947323911292245255284381007464883325953230359936416095898428490467282922240481075990109337626007 : Int) * (192617353473514295016321158802025831290486800982536832550973573688041057536992966771999205712494965838008473786481998301123735772477415244244541711962865664 : Int) = (84254514959282506717783611538120971367757697605030947323911292245255284381007464883325953230359936416095898428490467282922240481075990109337626007 : Int) * 1 * 385234706947028590032642317604051662580973601965073665101947147376082115073985933543998411424989931676016947572963996602247471544954830488489083423925731328 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G027082E2LogY) * q11EdgeS001G027082E2LogP6) / ((1 : Rat) - (q11EdgeS001G027082E2LogY ^ 2)))) = N3.frac (84254514959282506717783611538120971367757697605030947323911292245255284381007464883325953230359936416095898428490467282922240481075990109337626007) (192617353473514295016321158802025831290486800982536832550973573688041057536992966771999205712494965838008473786481998301123735772477415244244541711962865664) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (-2 : Rat) = N3.frac (-2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-2 : Int)
  have hBridge61 : (q11EdgeS001G027082E2LogK : Rat) = (-2 : Rat) := by simp only [q11EdgeS001G027082E2LogK, Int.cast_ofNat, Int.cast_neg]
  have hBridge62 : (q11EdgeS001G027082E2LogK : Rat) = N3.frac (-2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (-2 : Int) * 1 < (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hBridge66 : (q11EdgeS001G027082E2LogK : Rat) < (0 : Rat) := by simpa only [hBridge62, hBridge1] using N3.lt hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((763715545363 : Int) * 549755813888 - (381857772681 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS001G027082E2LogUp - q11EdgeS001G027082E2LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (763715545362 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (381857772681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (763715545362 : Int) = (1 : Int) * 1099511627776 * (381857772681 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G027082E2LogUp - q11EdgeS001G027082E2LogDown) / q11EdgeS001G027082E2LogDown) = N3.frac (1) (763715545362) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (1589634167036087523790267765897708819625825205243317115283827095306180032720773302395355837116938901836964671952572918317696283700719585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (192617353473514295016321158802025831290486800982536832550973573688041057536992966771999205712494965838008473786481998301123735772477415244244541711962865664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (963086767367571475081605794010129156452434004912684162754867868440205287684964833859996028562474829190042368932409991505618678862387076221222708559814328320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-579304002525028500389134355085200450537265111175559910741841540449009706118623097925599453812118162457391296924659274159793387737400552 : Int) * 192617353473514295016321158802025831290486800982536832550973573688041057536992966771999205712494965838008473786481998301123735772477415244244541711962865664 - (84254514959282506717783611538120971367757697605030947323911292245255284381007464883325953230359936416095898428490467282922240481075990109337626007 : Int) * 1589634167036087523790267765897708819625825205243317115283827095306180032720773302395355837116938901836964671952572918317696283700719585) * (963086767367571475081605794010129156452434004912684162754867868440205287684964833859996028562474829190042368932409991505618678862387076221222708559814328320 : Int) = (-350973847539305352141590753927408647467891516045513407855355917045037354196169441482128061022112245421648135522338160493883671551550422329239902459995077619 : Int) * 1589634167036087523790267765897708819625825205243317115283827095306180032720773302395355837116938901836964671952572918317696283700719585 * 192617353473514295016321158802025831290486800982536832550973573688041057536992966771999205712494965838008473786481998301123735772477415244244541711962865664 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G027082E2LogY * q11EdgeS001G027082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS001G027082E2LogY) * q11EdgeS001G027082E2LogP6) / ((1 : Rat) - (q11EdgeS001G027082E2LogY ^ 2))))) = N3.frac (-350973847539305352141590753927408647467891516045513407855355917045037354196169441482128061022112245421648135522338160493883671551550422329239902459995077619) (963086767367571475081605794010129156452434004912684162754867868440205287684964833859996028562474829190042368932409991505618678862387076221222708559814328320) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (-2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (-346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G027082E2LogK : Rat) * L2.hi) = N3.frac (-346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (963086767367571475081605794010129156452434004912684162754867868440205287684964833859996028562474829190042368932409991505618678862387076221222708559814328320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (91847111450917384632263736153614917416804695597904602313505923122425583618637545953750231605765803259853588956109046125947826277006824133035918098432000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-350973847539305352141590753927408647467891516045513407855355917045037354196169441482128061022112245421648135522338160493883671551550422329239902459995077619 : Int) * 250000000000000000000 + (-346573590279972654709 : Int) * 963086767367571475081605794010129156452434004912684162754867868440205287684964833859996028562474829190042368932409991505618678862387076221222708559814328320) * (91847111450917384632263736153614917416804695597904602313505923122425583618637545953750231605765803259853588956109046125947826277006824133035918098432000000000000000000000 : Int) = (-160798607102408749660886172849137625330358988609312318354021743467548509742253053774735666527274979379758787887924890338759117165873112475762412158388443292792398229937027 : Int) * 963086767367571475081605794010129156452434004912684162754867868440205287684964833859996028562474829190042368932409991505618678862387076221222708559814328320 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G027082E2LogY * q11EdgeS001G027082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS001G027082E2LogY) * q11EdgeS001G027082E2LogP6) / ((1 : Rat) - (q11EdgeS001G027082E2LogY ^ 2))))) + ((q11EdgeS001G027082E2LogK : Rat) * L2.hi)) = N3.frac (-160798607102408749660886172849137625330358988609312318354021743467548509742253053774735666527274979379758787887924890338759117165873112475762412158388443292792398229937027) (91847111450917384632263736153614917416804695597904602313505923122425583618637545953750231605765803259853588956109046125947826277006824133035918098432000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (1589634167036087523790267765897708819625825205243317115283827095306180032720773302395355837116938901836964671952572918317696283700719585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (192617353473514295016321158802025831290486800982536832550973573688041057536992966771999205712494965838008473786481998301123735772477415244244541711962865664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (321028922455857158360535264670043052150811334970894720918289289480068429228321611286665342854158276396680789644136663835206226287462358740407569519938109440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-579304002525028500389134355085200450537265111175559910741841540449009706118623097925599453812118162457391296924659274159793387737400552 : Int) * 192617353473514295016321158802025831290486800982536832550973573688041057536992966771999205712494965838008473786481998301123735772477415244244541711962865664 + (84254514959282506717783611538120971367757697605030947323911292245255284381007464883325953230359936416095898428490467282922240481075990109337626007 : Int) * 1589634167036087523790267765897708819625825205243317115283827095306180032720773302395355837116938901836964671952572918317696283700719585) * (321028922455857158360535264670043052150811334970894720918289289480068429228321611286665342854158276396680789644136663835206226287462358740407569519938109440 : Int) = (-116991282232253400849588562249857510695560600789312143935015481268641477247872199224017804062950904372682923787126392069659666240776005839493333788872939183 : Int) * 1589634167036087523790267765897708819625825205243317115283827095306180032720773302395355837116938901836964671952572918317696283700719585 * 192617353473514295016321158802025831290486800982536832550973573688041057536992966771999205712494965838008473786481998301123735772477415244244541711962865664 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G027082E2LogY * q11EdgeS001G027082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS001G027082E2LogY) * q11EdgeS001G027082E2LogP6) / ((1 : Rat) - (q11EdgeS001G027082E2LogY ^ 2))))) = N3.frac (-116991282232253400849588562249857510695560600789312143935015481268641477247872199224017804062950904372682923787126392069659666240776005839493333788872939183) (321028922455857158360535264670043052150811334970894720918289289480068429228321611286665342854158276396680789644136663835206226287462358740407569519938109440) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (321028922455857158360535264670043052150811334970894720918289289480068429228321611286665342854158276396680789644136663835206226287462358740407569519938109440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (763715545362 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (963086767367571475081605794010129156452434004912684162754867868440205287684964833859996028562474829190042368932409991505618678862387076221222708559814328320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-116991282232253400849588562249857510695560600789312143935015481268641477247872199224017804062950904372682923787126392069659666240776005839493333788872939183 : Int) * 763715545362 + (1 : Int) * 321028922455857158360535264670043052150811334970894720918289289480068429228321611286665342854158276396680789644136663835206226287462358740407569519938109440) * (963086767367571475081605794010129156452434004912684162754867868440205287684964833859996028562474829190042368932409991505618678862387076221222708559814328320 : Int) = (-350973846695499148255427884098333684729893135177333500602546928011139813144910225452075543216409566814750655480555872527142361419520784525407732904767538189 : Int) * 321028922455857158360535264670043052150811334970894720918289289480068429228321611286665342854158276396680789644136663835206226287462358740407569519938109440 * 763715545362 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G027082E2LogY * q11EdgeS001G027082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS001G027082E2LogY) * q11EdgeS001G027082E2LogP6) / ((1 : Rat) - (q11EdgeS001G027082E2LogY ^ 2))))) + ((q11EdgeS001G027082E2LogUp - q11EdgeS001G027082E2LogDown) / q11EdgeS001G027082E2LogDown)) = N3.frac (-350973846695499148255427884098333684729893135177333500602546928011139813144910225452075543216409566814750655480555872527142361419520784525407732904767538189) (963086767367571475081605794010129156452434004912684162754867868440205287684964833859996028562474829190042368932409991505618678862387076221222708559814328320) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (-2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (-693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G027082E2LogK : Rat) * L2.lo) = N3.frac (-693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (963086767367571475081605794010129156452434004912684162754867868440205287684964833859996028562474829190042368932409991505618678862387076221222708559814328320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (91847111450917384632263736153614917416804695597904602313505923122425583618637545953750231605765803259853588956109046125947826277006824133035918098432000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-350973846695499148255427884098333684729893135177333500602546928011139813144910225452075543216409566814750655480555872527142361419520784525407732904767538189 : Int) * 500000000000000000000 + (-693147180559945309417 : Int) * 963086767367571475081605794010129156452434004912684162754867868440205287684964833859996028562474829190042368932409991505618678862387076221222708559814328320) * (91847111450917384632263736153614917416804695597904602313505923122425583618637545953750231605765803259853588956109046125947826277006824133035918098432000000000000000000000 : Int) = (-160798607021937119193653559918476413774099681467417008374991720174651961530509798944667752672573688460014537390211111115782299570401305206967073822115982967318379616396413 : Int) * 963086767367571475081605794010129156452434004912684162754867868440205287684964833859996028562474829190042368932409991505618678862387076221222708559814328320 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G027082E2LogY * q11EdgeS001G027082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS001G027082E2LogY) * q11EdgeS001G027082E2LogP6) / ((1 : Rat) - (q11EdgeS001G027082E2LogY ^ 2))))) + ((q11EdgeS001G027082E2LogUp - q11EdgeS001G027082E2LogDown) / q11EdgeS001G027082E2LogDown)) + ((q11EdgeS001G027082E2LogK : Rat) * L2.lo)) = N3.frac (-160798607021937119193653559918476413774099681467417008374991720174651961530509798944667752672573688460014537390211111115782299570401305206967073822115982967318379616396413) (91847111450917384632263736153614917416804695597904602313505923122425583618637545953750231605765803259853588956109046125947826277006824133035918098432000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (91847111450917384632263736153614917416804695597904602313505923122425583618637545953750231605765803259853588956109046125947826277006824133035918098432000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (-1924937381769 : Int) * 91847111450917384632263736153614917416804695597904602313505923122425583618637545953750231605765803259853588956109046125947826277006824133035918098432000000000000000000000 ≤ (-160798607102408749660886172849137625330358988609312318354021743467548509742253053774735666527274979379758787887924890338759117165873112475762412158388443292792398229937027 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 91530057009029247019119812134966309997495514596503566253543600454284937644916866251748251822312938557471876142728348148525278294940382724924486521368853763118309255938048 rfl
  have hInt115 : (-160798607102408749660886172849137625330358988609312318354021743467548509742253053774735666527274979379758787887924890338759117165873112475762412158388443292792398229937027 : Int) * 1099511627776 < ((-1924937381769 : Int)+1) * 91847111450917384632263736153614917416804695597904602313505923122425583618637545953750231605765803259853588956109046125947826277006824133035918098432000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 317054441888137613143924018648607419309181001401036059962322668140645973720679702001979783452864702381712813380697977422547982066441408111431577063146236881690744061951 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G027082E2LogY * q11EdgeS001G027082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS001G027082E2LogY) * q11EdgeS001G027082E2LogP6) / ((1 : Rat) - (q11EdgeS001G027082E2LogY ^ 2))))) + ((q11EdgeS001G027082E2LogK : Rat) * L2.hi))) = N3.frac (-1924937381769) 1099511627776 := root129_rdn_cert (-1924937381769 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (91847111450917384632263736153614917416804695597904602313505923122425583618637545953750231605765803259853588956109046125947826277006824133035918098432000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((-1924937380804 : Int)-1) * 91847111450917384632263736153614917416804695597904602313505923122425583618637545953750231605765803259853588956109046125947826277006824133035918098432000000000000000000000 < (-160798607021937119193653559918476413774099681467417008374991720174651961530509798944667752672573688460014537390211111115782299570401305206967073822115982967318379616396413 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30408023140356134941932698257158917333023439039864272381713052701510366074668797847684113280607638416987682453537057444265844090073143193887956335237818333281483082432511 rfl
  have hInt119 : (-160798607021937119193653559918476413774099681467417008374991720174651961530509798944667752672573688460014537390211111115782299570401305206967073822115982967318379616396413 : Int) * 1099511627776 ≤ (-1924937380804 : Int) * 91847111450917384632263736153614917416804695597904602313505923122425583618637545953750231605765803259853588956109046125947826277006824133035918098432000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 61439088310561249690331037896456000083781256558040329931792870420915217543968748106066118325158164842865906502571988681681982186933680939147961763194181666718516917567488 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G027082E2LogY * q11EdgeS001G027082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS001G027082E2LogY) * q11EdgeS001G027082E2LogP6) / ((1 : Rat) - (q11EdgeS001G027082E2LogY ^ 2))))) + ((q11EdgeS001G027082E2LogUp - q11EdgeS001G027082E2LogDown) / q11EdgeS001G027082E2LogDown)) + ((q11EdgeS001G027082E2LogK : Rat) * L2.lo))) = N3.frac (-1924937380804) 1099511627776 := root129_rup_cert (-1924937380804 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G027082E2LogPositive.lo = N3.frac (-1924937381769) (1099511627776) := rfl
  have hBridge122 : q11EdgeS001G027082E2LogPositive.hi = N3.frac (-481234345201) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (-1924937381769 : Int) * 1099511627776 = (-1924937381769 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G027082E2LogY * q11EdgeS001G027082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS001G027082E2LogY) * q11EdgeS001G027082E2LogP6) / ((1 : Rat) - (q11EdgeS001G027082E2LogY ^ 2))))) + ((q11EdgeS001G027082E2LogK : Rat) * L2.hi))) = q11EdgeS001G027082E2LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (-1924937380804 : Int) * 274877906944 = (-481234345201 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G027082E2LogY * q11EdgeS001G027082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS001G027082E2LogY) * q11EdgeS001G027082E2LogP6) / ((1 : Rat) - (q11EdgeS001G027082E2LogY ^ 2))))) + ((q11EdgeS001G027082E2LogUp - q11EdgeS001G027082E2LogDown) / q11EdgeS001G027082E2LogDown)) + ((q11EdgeS001G027082E2LogK : Rat) * L2.lo))) = q11EdgeS001G027082E2LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge66), abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G027082E2LogValue : QI := ⟨((-1924937381769 : Rat) / 1099511627776), ((-481234345201 : Rat) / 274877906944)⟩
theorem q11EdgeS001G027082E2LogValue_exact : logI q11EdgeS001G027082E2LogArgument = q11EdgeS001G027082E2LogValue := by
  refine q11LogI082_exact q11EdgeS001G027082E2LogArgument q11EdgeS001G027082E2LogK q11EdgeS001G027082E2LogPositive q11EdgeS001G027082E2LogValue q11EdgeS001G027082E2LogK_exact q11EdgeS001G027082E2LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G027082E2LogArgument = N3.frac (17049081910684748245749214420333788299441) (98181391841682553141533422393886025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (98181391841682553141533422393886025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 98181391841682553141533422393886024999999 rfl
  have hInt7 : (0 : Int) * 98181391841682553141533422393886025000000 < (17049081910684748245749214420333788299441 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17049081910684748245749214420333788299440 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G027082E2LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G027082E2LogPositive.lo = N3.frac (-1924937381769) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G027082E2LogPositive.hi = N3.frac (-481234345201) (274877906944) := rfl
  have hBridge11 : q11EdgeS001G027082E2LogValue.lo = N3.frac (-1924937381769) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G027082E2LogValue.hi = N3.frac (-481234345201) (274877906944) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (-1924937381769 : Int) * 1099511627776 = (-1924937381769 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G027082E2LogPositive.lo = q11EdgeS001G027082E2LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (-481234345201 : Int) * 274877906944 = (-481234345201 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS001G027082E2LogPositive.hi = q11EdgeS001G027082E2LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G027082E2AtanMagnitude : Rat := ((125195766312367196729 : Rat) / 37082367887500000000)
def q11EdgeS001G027082E2AtanReduced : Rat := ((37082367887500000000 : Rat) / 125195766312367196729)
def q11EdgeS001G027082E2AtanRatio : Rat := ((23133705237632803271 : Rat) / 537865433136968786916)
def q11EdgeS001G027082E2AtanDown : Rat := ((47290226021 : Rat) / 1099511627776)
def q11EdgeS001G027082E2AtanUp : Rat := ((23645113011 : Rat) / 549755813888)
def q11EdgeS001G027082E2AtanIndex : Nat := 1
theorem q11EdgeS001G027082E2AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G027082E2AtanArgument = q11EdgeS001G027082E2AtanMagnitude := by
  have hBridge1 : q11EdgeS001G027082E2AtanArgument = N3.frac (125195766312367196729) (37082367887500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (37082367887500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37082367887499999999 rfl
  have hInt5 : (0 : Int) * 37082367887500000000 ≤ (125195766312367196729 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 125195766312367196729 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G027082E2AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G027082E2AtanMagnitude = N3.frac (125195766312367196729) (37082367887500000000) := rfl
  have hInt8 : (37082367887500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (37082367887500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (125195766312367196729 : Int) * 37082367887500000000 = (125195766312367196729 : Int) * 37082367887500000000 := rfl
  have hBridge11 : q11EdgeS001G027082E2AtanArgument = q11EdgeS001G027082E2AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G027082E2AtanReduced_exact : q11AtanPArg082 q11EdgeS001G027082E2AtanMagnitude = q11EdgeS001G027082E2AtanReduced := by
  have hBridge1 : q11EdgeS001G027082E2AtanMagnitude = N3.frac (125195766312367196729) (37082367887500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (37082367887500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37082367887499999999 rfl
  have hInt5 : (1 : Int) * 37082367887500000000 < (125195766312367196729 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 88113398424867196728 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G027082E2AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (37082367887500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (125195766312367196729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (125195766312367196729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 37082367887500000000 * (125195766312367196729 : Int) = (37082367887500000000 : Int) * 1 * (125195766312367196729 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G027082E2AtanMagnitude) = N3.frac (37082367887500000000) (125195766312367196729) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G027082E2AtanReduced = N3.frac (37082367887500000000) (125195766312367196729) := rfl
  have hInt14 : (125195766312367196729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (125195766312367196729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (37082367887500000000 : Int) * 125195766312367196729 = (37082367887500000000 : Int) * 125195766312367196729 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G027082E2AtanMagnitude) = q11EdgeS001G027082E2AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G027082E2AtanIndex_exact : atIdx q11EdgeS001G027082E2AtanReduced = q11EdgeS001G027082E2AtanIndex := by
  have hBridge1 : q11EdgeS001G027082E2AtanReduced = N3.frac (37082367887500000000) (125195766312367196729) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (125195766312367196729 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 125195766312367196728 rfl
  have hInt12 : (1 : Int) * 125195766312367196729 ≤ (37082367887500000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 171463176787632803271 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS001G027082E2AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (125195766312367196729 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 125195766312367196728 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (37082367887500000000 : Int) * 8 < (3 : Int) * 125195766312367196729 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 78928355837101590186 rfl
  have hBridge25 : q11EdgeS001G027082E2AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS001G027082E2AtanIndex]
theorem q11EdgeS001G027082E2AtanRatio_exact : (q11EdgeS001G027082E2AtanReduced - (q11EdgeS001G027082E2AtanIndex : Rat) / 4) / (1 + q11EdgeS001G027082E2AtanReduced * ((q11EdgeS001G027082E2AtanIndex : Rat) / 4)) = q11EdgeS001G027082E2AtanRatio := by
  have hBridge1 : q11EdgeS001G027082E2AtanReduced = N3.frac (37082367887500000000) (125195766312367196729) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS001G027082E2AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS001G027082E2AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS001G027082E2AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G027082E2AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (125195766312367196729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (500783065249468786916 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((37082367887500000000 : Int) * 4 - (1 : Int) * 125195766312367196729) * (500783065249468786916 : Int) = (23133705237632803271 : Int) * 125195766312367196729 * 4 := rfl
  have hBridge16 : (q11EdgeS001G027082E2AtanReduced - ((q11EdgeS001G027082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (23133705237632803271) (500783065249468786916) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (125195766312367196729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (125195766312367196729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (37082367887500000000 : Int) * (1 : Int) * (125195766312367196729 : Int) = (9270591971875000000 : Int) * 125195766312367196729 * 4 := rfl
  have hBridge22 : (q11EdgeS001G027082E2AtanReduced * ((q11EdgeS001G027082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (9270591971875000000) (125195766312367196729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (125195766312367196729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (125195766312367196729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 125195766312367196729 + (9270591971875000000 : Int) * 1) * (125195766312367196729 : Int) = (134466358284242196729 : Int) * 1 * 125195766312367196729 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G027082E2AtanReduced * ((q11EdgeS001G027082E2AtanIndex : Rat) / (4 : Rat)))) = N3.frac (134466358284242196729) (125195766312367196729) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (500783065249468786916 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (125195766312367196729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (537865433136968786916 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (134466358284242196729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (23133705237632803271 : Int) * 125195766312367196729 * (537865433136968786916 : Int) = (23133705237632803271 : Int) * 500783065249468786916 * (134466358284242196729 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G027082E2AtanReduced - ((q11EdgeS001G027082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G027082E2AtanReduced * ((q11EdgeS001G027082E2AtanIndex : Rat) / (4 : Rat))))) = N3.frac (23133705237632803271) (537865433136968786916) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G027082E2AtanRatio = N3.frac (23133705237632803271) (537865433136968786916) := rfl
  have hInt35 : (537865433136968786916 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (537865433136968786916 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (23133705237632803271 : Int) * 537865433136968786916 = (23133705237632803271 : Int) * 537865433136968786916 := rfl
  have hBridge38 : ((q11EdgeS001G027082E2AtanReduced - ((q11EdgeS001G027082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G027082E2AtanReduced * ((q11EdgeS001G027082E2AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G027082E2AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G027082E2AtanDown_exact : rdn q11EdgeS001G027082E2AtanRatio = q11EdgeS001G027082E2AtanDown := by
  have hBridge1 : q11EdgeS001G027082E2AtanRatio = N3.frac (23133705237632803271) (537865433136968786916) := rfl
  have hInt2 : 0 < (537865433136968786916 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (47290226021 : Int) * 537865433136968786916 ≤ (23133705237632803271 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 389503433391359714060 rfl
  have hInt4 : (23133705237632803271 : Int) * 1099511627776 < ((47290226021 : Int)+1) * 537865433136968786916 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 148361999745609072855 rfl
  have hBridge5 : (rdn q11EdgeS001G027082E2AtanRatio) = N3.frac (47290226021) 1099511627776 := root129_rdn_cert (47290226021 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G027082E2AtanDown = N3.frac (47290226021) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (47290226021 : Int) * 1099511627776 = (47290226021 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G027082E2AtanRatio) = q11EdgeS001G027082E2AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G027082E2AtanUp_exact : rup q11EdgeS001G027082E2AtanRatio = q11EdgeS001G027082E2AtanUp := by
  have hBridge1 : q11EdgeS001G027082E2AtanRatio = N3.frac (23133705237632803271) (537865433136968786916) := rfl
  have hInt2 : 0 < (537865433136968786916 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((47290226022 : Int)-1) * 537865433136968786916 < (23133705237632803271 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 389503433391359714059 rfl
  have hInt4 : (23133705237632803271 : Int) * 1099511627776 ≤ (47290226022 : Int) * 537865433136968786916 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 148361999745609072856 rfl
  have hBridge5 : (rup q11EdgeS001G027082E2AtanRatio) = N3.frac (47290226022) 1099511627776 := root129_rup_cert (47290226022 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G027082E2AtanUp = N3.frac (23645113011) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (47290226022 : Int) * 549755813888 = (23645113011 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G027082E2AtanRatio) = q11EdgeS001G027082E2AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G027082E2AtanH0 : Rat := ((8941984684190384028846269710032933706158954826973133414135054183364334131892374000745415266226876205697812770441429307667293 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS001G027082E2AtanH1 : Rat := ((2464330377634985015563956028061452247375686245101136403259900646746075032945666319317615735609807067 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS001G027082E2AtanH2 : Rat := ((1222809456525489124787213615752789715616758816509054194401762216054398133293 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS001G027082E2AtanH3 : Rat := ((144480799982095462585313556066589506385482145276495 : Rat) / (693 * 2 ^ 160))
def q11EdgeS001G027082E2AtanH4 : Rat := ((13278056726466865532335967 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G027082E2AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G027082E2AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G027082E2AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G027082E2AtanP1 : Rat := ((2236365477117265492441 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G027082E2AtanP2 : Rat := ((5001330547241934526890664914431430228138481 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G027082E2AtanP3 : Rat := ((11184802975503863432115152634870923823699855676851028949206722121 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G027082E2AtanP4 : Rat := ((25013307242775308288483083046675916138365209196250871456460065161662889762826512987361 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G027082E2AtanP5 : Rat := ((55938896786269954915797602090074556081553458958478582105492338609030491009475278627699226477710769674038201 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G027082E2AtanP6 : Rat := ((125099817600840077054284417824389656076266115801985715185665912055982000231690070505752627779649507785861115211782095693310738641 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G027082E2AtanH6_exact : hsum (-q11EdgeS001G027082E2AtanDown ^ 2) 6 0 = q11EdgeS001G027082E2AtanH6 := by
  have hBridge1 : q11EdgeS001G027082E2AtanDown = N3.frac (47290226021) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (47290226021 : Int) * (47290226021 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2236365477117265492441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G027082E2AtanDown * q11EdgeS001G027082E2AtanDown) = N3.frac (2236365477117265492441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082E2AtanDown ^ 2) = (q11EdgeS001G027082E2AtanDown * q11EdgeS001G027082E2AtanDown) := pow_two q11EdgeS001G027082E2AtanDown
  have hBridge8 : (q11EdgeS001G027082E2AtanDown ^ 2) = N3.frac (2236365477117265492441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G027082E2AtanDown ^ 2)) = N3.frac (-2236365477117265492441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2236365477117265492441) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G027082E2AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G027082E2AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G027082E2AtanH5_exact : hsum (-q11EdgeS001G027082E2AtanDown ^ 2) 5 1 = q11EdgeS001G027082E2AtanH5 := by
  have hBridge1 : q11EdgeS001G027082E2AtanDown = N3.frac (47290226021) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (47290226021 : Int) * (47290226021 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2236365477117265492441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G027082E2AtanDown * q11EdgeS001G027082E2AtanDown) = N3.frac (2236365477117265492441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082E2AtanDown ^ 2) = (q11EdgeS001G027082E2AtanDown * q11EdgeS001G027082E2AtanDown) := pow_two q11EdgeS001G027082E2AtanDown
  have hBridge8 : (q11EdgeS001G027082E2AtanDown ^ 2) = N3.frac (2236365477117265492441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G027082E2AtanDown ^ 2)) = N3.frac (-2236365477117265492441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2236365477117265492441) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G027082E2AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G027082E2AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-2236365477117265492441 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G027082E2AtanDown ^ 2)) * q11EdgeS001G027082E2AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G027082E2AtanDown ^ 2)) * q11EdgeS001G027082E2AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G027082E2AtanDown ^ 2)) * q11EdgeS001G027082E2AtanH6)) = q11EdgeS001G027082E2AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G027082E2AtanDown ^ 2) 5 0 q11EdgeS001G027082E2AtanH6 q11EdgeS001G027082E2AtanH5 q11EdgeS001G027082E2AtanH6_exact hBridge33
private theorem root158SharedFracBridge_7956af9471b35815 : q11EdgeS001G027082E2AtanH4 = N3.frac (13278056726466865532335967) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G027082E2AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G027082E2AtanH4_exact : hsum (-q11EdgeS001G027082E2AtanDown ^ 2) 4 2 = q11EdgeS001G027082E2AtanH4 := by
  have hBridge1 : q11EdgeS001G027082E2AtanDown = N3.frac (47290226021) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (47290226021 : Int) * (47290226021 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2236365477117265492441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G027082E2AtanDown * q11EdgeS001G027082E2AtanDown) = N3.frac (2236365477117265492441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082E2AtanDown ^ 2) = (q11EdgeS001G027082E2AtanDown * q11EdgeS001G027082E2AtanDown) := pow_two q11EdgeS001G027082E2AtanDown
  have hBridge8 : (q11EdgeS001G027082E2AtanDown ^ 2) = N3.frac (2236365477117265492441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G027082E2AtanDown ^ 2)) = N3.frac (-2236365477117265492441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2236365477117265492441) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G027082E2AtanH4 = N3.frac (13278056726466865532335967) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7956af9471b35815
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G027082E2AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2236365477117265492441 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-2236365477117265492441 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G027082E2AtanDown ^ 2)) * q11EdgeS001G027082E2AtanH5) = N3.frac (-2236365477117265492441) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-2236365477117265492441 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13278056726466865532335967 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G027082E2AtanDown ^ 2)) * q11EdgeS001G027082E2AtanH5)) = N3.frac (13278056726466865532335967) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13278056726466865532335967 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13278056726466865532335967 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G027082E2AtanDown ^ 2)) * q11EdgeS001G027082E2AtanH5)) = q11EdgeS001G027082E2AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G027082E2AtanDown ^ 2) 4 1 q11EdgeS001G027082E2AtanH5 q11EdgeS001G027082E2AtanH4 q11EdgeS001G027082E2AtanH5_exact hBridge33
private theorem root158SharedFracBridge_2ad4ad96fb8ea711 : q11EdgeS001G027082E2AtanH3 = N3.frac (144480799982095462585313556066589506385482145276495) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G027082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G027082E2AtanH3_exact : hsum (-q11EdgeS001G027082E2AtanDown ^ 2) 3 3 = q11EdgeS001G027082E2AtanH3 := by
  have hBridge1 : q11EdgeS001G027082E2AtanDown = N3.frac (47290226021) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (47290226021 : Int) * (47290226021 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2236365477117265492441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G027082E2AtanDown * q11EdgeS001G027082E2AtanDown) = N3.frac (2236365477117265492441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082E2AtanDown ^ 2) = (q11EdgeS001G027082E2AtanDown * q11EdgeS001G027082E2AtanDown) := pow_two q11EdgeS001G027082E2AtanDown
  have hBridge8 : (q11EdgeS001G027082E2AtanDown ^ 2) = N3.frac (2236365477117265492441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G027082E2AtanDown ^ 2)) = N3.frac (-2236365477117265492441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2236365477117265492441) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G027082E2AtanH3 = N3.frac (144480799982095462585313556066589506385482145276495) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_2ad4ad96fb8ea711
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G027082E2AtanH4 = N3.frac (13278056726466865532335967) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7956af9471b35815
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-2236365477117265492441 : Int) * (13278056726466865532335967 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-29694587666275188121606053188930365779310925447 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G027082E2AtanDown ^ 2)) * q11EdgeS001G027082E2AtanH4) = N3.frac (-29694587666275188121606053188930365779310925447) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-29694587666275188121606053188930365779310925447 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144480799982095462585313556066589506385482145276495 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G027082E2AtanDown ^ 2)) * q11EdgeS001G027082E2AtanH4)) = N3.frac (144480799982095462585313556066589506385482145276495) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144480799982095462585313556066589506385482145276495 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144480799982095462585313556066589506385482145276495 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G027082E2AtanDown ^ 2)) * q11EdgeS001G027082E2AtanH4)) = q11EdgeS001G027082E2AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G027082E2AtanDown ^ 2) 3 2 q11EdgeS001G027082E2AtanH4 q11EdgeS001G027082E2AtanH3 q11EdgeS001G027082E2AtanH4_exact hBridge33
private theorem root158SharedFracBridge_297c0a59bcd89306 : q11EdgeS001G027082E2AtanH2 = N3.frac (1222809456525489124787213615752789715616758816509054194401762216054398133293) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G027082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G027082E2AtanH2_exact : hsum (-q11EdgeS001G027082E2AtanDown ^ 2) 2 4 = q11EdgeS001G027082E2AtanH2 := by
  have hBridge1 : q11EdgeS001G027082E2AtanDown = N3.frac (47290226021) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (47290226021 : Int) * (47290226021 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2236365477117265492441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G027082E2AtanDown * q11EdgeS001G027082E2AtanDown) = N3.frac (2236365477117265492441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082E2AtanDown ^ 2) = (q11EdgeS001G027082E2AtanDown * q11EdgeS001G027082E2AtanDown) := pow_two q11EdgeS001G027082E2AtanDown
  have hBridge8 : (q11EdgeS001G027082E2AtanDown ^ 2) = N3.frac (2236365477117265492441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G027082E2AtanDown ^ 2)) = N3.frac (-2236365477117265492441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2236365477117265492441) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G027082E2AtanH2 = N3.frac (1222809456525489124787213615752789715616758816509054194401762216054398133293) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_297c0a59bcd89306
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G027082E2AtanH3 = N3.frac (144480799982095462585313556066589506385482145276495) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_2ad4ad96fb8ea711
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-2236365477117265492441 : Int) * (144480799982095462585313556066589506385482145276495 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-323111873186243122802310452410563170337504805149948715302176288277474295 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G027082E2AtanDown ^ 2)) * q11EdgeS001G027082E2AtanH3) = N3.frac (-323111873186243122802310452410563170337504805149948715302176288277474295) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-323111873186243122802310452410563170337504805149948715302176288277474295 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1222809456525489124787213615752789715616758816509054194401762216054398133293 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G027082E2AtanDown ^ 2)) * q11EdgeS001G027082E2AtanH3)) = N3.frac (1222809456525489124787213615752789715616758816509054194401762216054398133293) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1222809456525489124787213615752789715616758816509054194401762216054398133293 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1222809456525489124787213615752789715616758816509054194401762216054398133293 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G027082E2AtanDown ^ 2)) * q11EdgeS001G027082E2AtanH3)) = q11EdgeS001G027082E2AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G027082E2AtanDown ^ 2) 2 3 q11EdgeS001G027082E2AtanH3 q11EdgeS001G027082E2AtanH2 q11EdgeS001G027082E2AtanH3_exact hBridge33
private theorem root158SharedFracBridge_f5a7ba1b6bef91c3 : q11EdgeS001G027082E2AtanH1 = N3.frac (2464330377634985015563956028061452247375686245101136403259900646746075032945666319317615735609807067) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G027082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G027082E2AtanH1_exact : hsum (-q11EdgeS001G027082E2AtanDown ^ 2) 1 5 = q11EdgeS001G027082E2AtanH1 := by
  have hBridge1 : q11EdgeS001G027082E2AtanDown = N3.frac (47290226021) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (47290226021 : Int) * (47290226021 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2236365477117265492441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G027082E2AtanDown * q11EdgeS001G027082E2AtanDown) = N3.frac (2236365477117265492441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082E2AtanDown ^ 2) = (q11EdgeS001G027082E2AtanDown * q11EdgeS001G027082E2AtanDown) := pow_two q11EdgeS001G027082E2AtanDown
  have hBridge8 : (q11EdgeS001G027082E2AtanDown ^ 2) = N3.frac (2236365477117265492441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G027082E2AtanDown ^ 2)) = N3.frac (-2236365477117265492441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2236365477117265492441) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G027082E2AtanH1 = N3.frac (2464330377634985015563956028061452247375686245101136403259900646746075032945666319317615735609807067) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f5a7ba1b6bef91c3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G027082E2AtanH2 = N3.frac (1222809456525489124787213615752789715616758816509054194401762216054398133293) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_297c0a59bcd89306
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-2236365477117265492441 : Int) * (1222809456525489124787213615752789715616758816509054194401762216054398133293 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-2734648853666129602294042564380444990437478220797546028932410288588750330973515958905474801938213 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G027082E2AtanDown ^ 2)) * q11EdgeS001G027082E2AtanH2) = N3.frac (-2734648853666129602294042564380444990437478220797546028932410288588750330973515958905474801938213) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-2734648853666129602294042564380444990437478220797546028932410288588750330973515958905474801938213 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2464330377634985015563956028061452247375686245101136403259900646746075032945666319317615735609807067 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G027082E2AtanDown ^ 2)) * q11EdgeS001G027082E2AtanH2)) = N3.frac (2464330377634985015563956028061452247375686245101136403259900646746075032945666319317615735609807067) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2464330377634985015563956028061452247375686245101136403259900646746075032945666319317615735609807067 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2464330377634985015563956028061452247375686245101136403259900646746075032945666319317615735609807067 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G027082E2AtanDown ^ 2)) * q11EdgeS001G027082E2AtanH2)) = q11EdgeS001G027082E2AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G027082E2AtanDown ^ 2) 1 4 q11EdgeS001G027082E2AtanH2 q11EdgeS001G027082E2AtanH1 q11EdgeS001G027082E2AtanH2_exact hBridge33
private theorem root158SharedFracBridge_e7aba9fe5270fab0 : q11EdgeS001G027082E2AtanH0 = N3.frac (8941984684190384028846269710032933706158954826973133414135054183364334131892374000745415266226876205697812770441429307667293) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G027082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G027082E2AtanH0_exact : hsum (-q11EdgeS001G027082E2AtanDown ^ 2) 0 6 = q11EdgeS001G027082E2AtanH0 := by
  have hBridge1 : q11EdgeS001G027082E2AtanDown = N3.frac (47290226021) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (47290226021 : Int) * (47290226021 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2236365477117265492441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G027082E2AtanDown * q11EdgeS001G027082E2AtanDown) = N3.frac (2236365477117265492441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082E2AtanDown ^ 2) = (q11EdgeS001G027082E2AtanDown * q11EdgeS001G027082E2AtanDown) := pow_two q11EdgeS001G027082E2AtanDown
  have hBridge8 : (q11EdgeS001G027082E2AtanDown ^ 2) = N3.frac (2236365477117265492441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G027082E2AtanDown ^ 2)) = N3.frac (-2236365477117265492441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2236365477117265492441) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G027082E2AtanH0 = N3.frac (8941984684190384028846269710032933706158954826973133414135054183364334131892374000745415266226876205697812770441429307667293) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e7aba9fe5270fab0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G027082E2AtanH1 = N3.frac (2464330377634985015563956028061452247375686245101136403259900646746075032945666319317615735609807067) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f5a7ba1b6bef91c3
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-2236365477117265492441 : Int) * (2464330377634985015563956028061452247375686245101136403259900646746075032945666319317615735609807067 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-5511143380754234311490220957502438393475745180126057823180487049009878395980738646305882888801380227591720444140756880547 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G027082E2AtanDown ^ 2)) * q11EdgeS001G027082E2AtanH1) = N3.frac (-5511143380754234311490220957502438393475745180126057823180487049009878395980738646305882888801380227591720444140756880547) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-5511143380754234311490220957502438393475745180126057823180487049009878395980738646305882888801380227591720444140756880547 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8941984684190384028846269710032933706158954826973133414135054183364334131892374000745415266226876205697812770441429307667293 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G027082E2AtanDown ^ 2)) * q11EdgeS001G027082E2AtanH1)) = N3.frac (8941984684190384028846269710032933706158954826973133414135054183364334131892374000745415266226876205697812770441429307667293) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8941984684190384028846269710032933706158954826973133414135054183364334131892374000745415266226876205697812770441429307667293 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8941984684190384028846269710032933706158954826973133414135054183364334131892374000745415266226876205697812770441429307667293 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G027082E2AtanDown ^ 2)) * q11EdgeS001G027082E2AtanH1)) = q11EdgeS001G027082E2AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G027082E2AtanDown ^ 2) 0 5 q11EdgeS001G027082E2AtanH1 q11EdgeS001G027082E2AtanH0 q11EdgeS001G027082E2AtanH1_exact hBridge33
theorem q11EdgeS001G027082E2AtanP0_exact : (q11EdgeS001G027082E2AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G027082E2AtanP0 := by
  have hBridge1 : q11EdgeS001G027082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G027082E2AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_77e7ff73363f89ad : q11EdgeS001G027082E2AtanP1 = N3.frac (2236365477117265492441) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G027082E2AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G027082E2AtanP1_exact : (q11EdgeS001G027082E2AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G027082E2AtanP1 := by
  have hBridge1 : q11EdgeS001G027082E2AtanP1 = N3.frac (2236365477117265492441) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_77e7ff73363f89ad
  have hBridge2 : q11EdgeS001G027082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G027082E2AtanDown = N3.frac (47290226021) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (47290226021 : Int) * (47290226021 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2236365477117265492441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G027082E2AtanDown * q11EdgeS001G027082E2AtanDown) = N3.frac (2236365477117265492441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G027082E2AtanDown ^ 2) = (q11EdgeS001G027082E2AtanDown * q11EdgeS001G027082E2AtanDown) := pow_two q11EdgeS001G027082E2AtanDown
  have hBridge10 : (q11EdgeS001G027082E2AtanDown ^ 2) = N3.frac (2236365477117265492441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2236365477117265492441 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2236365477117265492441 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G027082E2AtanP0 * (q11EdgeS001G027082E2AtanDown ^ 2)) = N3.frac (2236365477117265492441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2236365477117265492441 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (2236365477117265492441 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G027082E2AtanP0 * (q11EdgeS001G027082E2AtanDown ^ 2)) = q11EdgeS001G027082E2AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G027082E2AtanDown ^ 2) 0 q11EdgeS001G027082E2AtanP0 q11EdgeS001G027082E2AtanP1 q11EdgeS001G027082E2AtanP0_exact hBridge19
private theorem root158SharedFracBridge_d83bb21925f85c86 : q11EdgeS001G027082E2AtanP2 = N3.frac (5001330547241934526890664914431430228138481) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G027082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G027082E2AtanP2_exact : (q11EdgeS001G027082E2AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G027082E2AtanP2 := by
  have hBridge1 : q11EdgeS001G027082E2AtanP2 = N3.frac (5001330547241934526890664914431430228138481) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d83bb21925f85c86
  have hBridge2 : q11EdgeS001G027082E2AtanP1 = N3.frac (2236365477117265492441) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_77e7ff73363f89ad
  have hBridge3 : q11EdgeS001G027082E2AtanDown = N3.frac (47290226021) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (47290226021 : Int) * (47290226021 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2236365477117265492441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G027082E2AtanDown * q11EdgeS001G027082E2AtanDown) = N3.frac (2236365477117265492441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G027082E2AtanDown ^ 2) = (q11EdgeS001G027082E2AtanDown * q11EdgeS001G027082E2AtanDown) := pow_two q11EdgeS001G027082E2AtanDown
  have hBridge10 : (q11EdgeS001G027082E2AtanDown ^ 2) = N3.frac (2236365477117265492441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2236365477117265492441 : Int) * (2236365477117265492441 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (5001330547241934526890664914431430228138481 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G027082E2AtanP1 * (q11EdgeS001G027082E2AtanDown ^ 2)) = N3.frac (5001330547241934526890664914431430228138481) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5001330547241934526890664914431430228138481 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (5001330547241934526890664914431430228138481 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G027082E2AtanP1 * (q11EdgeS001G027082E2AtanDown ^ 2)) = q11EdgeS001G027082E2AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G027082E2AtanDown ^ 2) 1 q11EdgeS001G027082E2AtanP1 q11EdgeS001G027082E2AtanP2 q11EdgeS001G027082E2AtanP1_exact hBridge19
private theorem root158SharedFracBridge_348e844ca78f5ce9 : q11EdgeS001G027082E2AtanP3 = N3.frac (11184802975503863432115152634870923823699855676851028949206722121) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G027082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G027082E2AtanP3_exact : (q11EdgeS001G027082E2AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G027082E2AtanP3 := by
  have hBridge1 : q11EdgeS001G027082E2AtanP3 = N3.frac (11184802975503863432115152634870923823699855676851028949206722121) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_348e844ca78f5ce9
  have hBridge2 : q11EdgeS001G027082E2AtanP2 = N3.frac (5001330547241934526890664914431430228138481) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d83bb21925f85c86
  have hBridge3 : q11EdgeS001G027082E2AtanDown = N3.frac (47290226021) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (47290226021 : Int) * (47290226021 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2236365477117265492441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G027082E2AtanDown * q11EdgeS001G027082E2AtanDown) = N3.frac (2236365477117265492441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G027082E2AtanDown ^ 2) = (q11EdgeS001G027082E2AtanDown * q11EdgeS001G027082E2AtanDown) := pow_two q11EdgeS001G027082E2AtanDown
  have hBridge10 : (q11EdgeS001G027082E2AtanDown ^ 2) = N3.frac (2236365477117265492441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5001330547241934526890664914431430228138481 : Int) * (2236365477117265492441 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (11184802975503863432115152634870923823699855676851028949206722121 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G027082E2AtanP2 * (q11EdgeS001G027082E2AtanDown ^ 2)) = N3.frac (11184802975503863432115152634870923823699855676851028949206722121) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11184802975503863432115152634870923823699855676851028949206722121 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (11184802975503863432115152634870923823699855676851028949206722121 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G027082E2AtanP2 * (q11EdgeS001G027082E2AtanDown ^ 2)) = q11EdgeS001G027082E2AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G027082E2AtanDown ^ 2) 2 q11EdgeS001G027082E2AtanP2 q11EdgeS001G027082E2AtanP3 q11EdgeS001G027082E2AtanP2_exact hBridge19
private theorem root158SharedFracBridge_c408092651b9820e : q11EdgeS001G027082E2AtanP4 = N3.frac (25013307242775308288483083046675916138365209196250871456460065161662889762826512987361) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G027082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G027082E2AtanP4_exact : (q11EdgeS001G027082E2AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G027082E2AtanP4 := by
  have hBridge1 : q11EdgeS001G027082E2AtanP4 = N3.frac (25013307242775308288483083046675916138365209196250871456460065161662889762826512987361) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c408092651b9820e
  have hBridge2 : q11EdgeS001G027082E2AtanP3 = N3.frac (11184802975503863432115152634870923823699855676851028949206722121) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_348e844ca78f5ce9
  have hBridge3 : q11EdgeS001G027082E2AtanDown = N3.frac (47290226021) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (47290226021 : Int) * (47290226021 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2236365477117265492441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G027082E2AtanDown * q11EdgeS001G027082E2AtanDown) = N3.frac (2236365477117265492441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G027082E2AtanDown ^ 2) = (q11EdgeS001G027082E2AtanDown * q11EdgeS001G027082E2AtanDown) := pow_two q11EdgeS001G027082E2AtanDown
  have hBridge10 : (q11EdgeS001G027082E2AtanDown ^ 2) = N3.frac (2236365477117265492441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11184802975503863432115152634870923823699855676851028949206722121 : Int) * (2236365477117265492441 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (25013307242775308288483083046675916138365209196250871456460065161662889762826512987361 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G027082E2AtanP3 * (q11EdgeS001G027082E2AtanDown ^ 2)) = N3.frac (25013307242775308288483083046675916138365209196250871456460065161662889762826512987361) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (25013307242775308288483083046675916138365209196250871456460065161662889762826512987361 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (25013307242775308288483083046675916138365209196250871456460065161662889762826512987361 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G027082E2AtanP3 * (q11EdgeS001G027082E2AtanDown ^ 2)) = q11EdgeS001G027082E2AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G027082E2AtanDown ^ 2) 3 q11EdgeS001G027082E2AtanP3 q11EdgeS001G027082E2AtanP4 q11EdgeS001G027082E2AtanP3_exact hBridge19
private theorem root158SharedFracBridge_1b7e5add42044806 : q11EdgeS001G027082E2AtanP5 = N3.frac (55938896786269954915797602090074556081553458958478582105492338609030491009475278627699226477710769674038201) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G027082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G027082E2AtanP5_exact : (q11EdgeS001G027082E2AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G027082E2AtanP5 := by
  have hBridge1 : q11EdgeS001G027082E2AtanP5 = N3.frac (55938896786269954915797602090074556081553458958478582105492338609030491009475278627699226477710769674038201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1b7e5add42044806
  have hBridge2 : q11EdgeS001G027082E2AtanP4 = N3.frac (25013307242775308288483083046675916138365209196250871456460065161662889762826512987361) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c408092651b9820e
  have hBridge3 : q11EdgeS001G027082E2AtanDown = N3.frac (47290226021) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (47290226021 : Int) * (47290226021 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2236365477117265492441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G027082E2AtanDown * q11EdgeS001G027082E2AtanDown) = N3.frac (2236365477117265492441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G027082E2AtanDown ^ 2) = (q11EdgeS001G027082E2AtanDown * q11EdgeS001G027082E2AtanDown) := pow_two q11EdgeS001G027082E2AtanDown
  have hBridge10 : (q11EdgeS001G027082E2AtanDown ^ 2) = N3.frac (2236365477117265492441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (25013307242775308288483083046675916138365209196250871456460065161662889762826512987361 : Int) * (2236365477117265492441 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (55938896786269954915797602090074556081553458958478582105492338609030491009475278627699226477710769674038201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G027082E2AtanP4 * (q11EdgeS001G027082E2AtanDown ^ 2)) = N3.frac (55938896786269954915797602090074556081553458958478582105492338609030491009475278627699226477710769674038201) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (55938896786269954915797602090074556081553458958478582105492338609030491009475278627699226477710769674038201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (55938896786269954915797602090074556081553458958478582105492338609030491009475278627699226477710769674038201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G027082E2AtanP4 * (q11EdgeS001G027082E2AtanDown ^ 2)) = q11EdgeS001G027082E2AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G027082E2AtanDown ^ 2) 4 q11EdgeS001G027082E2AtanP4 q11EdgeS001G027082E2AtanP5 q11EdgeS001G027082E2AtanP4_exact hBridge19
private theorem root158SharedFracBridge_ac2c4bcb0a6ed142 : q11EdgeS001G027082E2AtanP6 = N3.frac (125099817600840077054284417824389656076266115801985715185665912055982000231690070505752627779649507785861115211782095693310738641) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G027082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G027082E2AtanP6_exact : (q11EdgeS001G027082E2AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G027082E2AtanP6 := by
  have hBridge1 : q11EdgeS001G027082E2AtanP6 = N3.frac (125099817600840077054284417824389656076266115801985715185665912055982000231690070505752627779649507785861115211782095693310738641) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_ac2c4bcb0a6ed142
  have hBridge2 : q11EdgeS001G027082E2AtanP5 = N3.frac (55938896786269954915797602090074556081553458958478582105492338609030491009475278627699226477710769674038201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1b7e5add42044806
  have hBridge3 : q11EdgeS001G027082E2AtanDown = N3.frac (47290226021) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (47290226021 : Int) * (47290226021 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2236365477117265492441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G027082E2AtanDown * q11EdgeS001G027082E2AtanDown) = N3.frac (2236365477117265492441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G027082E2AtanDown ^ 2) = (q11EdgeS001G027082E2AtanDown * q11EdgeS001G027082E2AtanDown) := pow_two q11EdgeS001G027082E2AtanDown
  have hBridge10 : (q11EdgeS001G027082E2AtanDown ^ 2) = N3.frac (2236365477117265492441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (55938896786269954915797602090074556081553458958478582105492338609030491009475278627699226477710769674038201 : Int) * (2236365477117265492441 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (125099817600840077054284417824389656076266115801985715185665912055982000231690070505752627779649507785861115211782095693310738641 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G027082E2AtanP5 * (q11EdgeS001G027082E2AtanDown ^ 2)) = N3.frac (125099817600840077054284417824389656076266115801985715185665912055982000231690070505752627779649507785861115211782095693310738641) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (125099817600840077054284417824389656076266115801985715185665912055982000231690070505752627779649507785861115211782095693310738641 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (125099817600840077054284417824389656076266115801985715185665912055982000231690070505752627779649507785861115211782095693310738641 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G027082E2AtanP5 * (q11EdgeS001G027082E2AtanDown ^ 2)) = q11EdgeS001G027082E2AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G027082E2AtanDown ^ 2) 5 q11EdgeS001G027082E2AtanP5 q11EdgeS001G027082E2AtanP6 q11EdgeS001G027082E2AtanP5_exact hBridge19
def q11EdgeS001G027082E2AtanSeries : QI := ⟨((6645816058629486035466721958492258366310720262428845460905840535832896398617144250586548548620330868829312529117011344434998635845517864885697611299809841209699 : Rat) / (45045 * 2 ^ 520)), ((6645816058770105239913576469794978752895863855634441365234272927359619695445736736982593231704233818438387635469064397515928244082298670586539761978515937992349 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G027082E2AtanShifted : QI := ⟨((4246001855080015351790076000155236174944763585536416484436906423424862188938996845159987461843513046885208196457413688790727812359624082300742044868021757952630876703657190899 : Rat) / (4295825958251953125 * 2 ^ 520)), ((4246001855093425844187010444764239594934969666421370675816485405265155929115652241899475822799709866808316850991338580597319029456278026406951257231088749091393102532245035533 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS001G027082E2AtanPositive : QI := ⟨((18915371123367071085785958183101158861994463147510555882071296921407461225069049410709130124900177484678359975006514513812910186003454069000152514747526195052091817199900976627 : Rat) / (4295825958251953125 * 2 ^ 520)), ((18915371123380481578256617567676503137252041293342309675356675223729759891966842237286563659285898587263827080194849581998932248443370984805666822771147889955897634791120542221 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS001G027082E2AtanValue : QI := ⟨((705245419777 : Rat) / 549755813888), ((352622709889 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_3107b09dea774c02 : q11EdgeS001G027082E2AtanSeries.lo = N3.frac (6645816058629486035466721958492258366310720262428845460905840535832896398617144250586548548620330868829312529117011344434998635845517864885697611299809841209699) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G027082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ebf44b35707347b8 : q11EdgeS001G027082E2AtanSeries.hi = N3.frac (6645816058770105239913576469794978752895863855634441365234272927359619695445736736982593231704233818438387635469064397515928244082298670586539761978515937992349) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G027082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G027082E2AtanSeries_exact : atser q11EdgeS001G027082E2AtanRatio = q11EdgeS001G027082E2AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G027082E2AtanRatio q11EdgeS001G027082E2AtanDown q11EdgeS001G027082E2AtanUp q11EdgeS001G027082E2AtanH0 q11EdgeS001G027082E2AtanP6 q11EdgeS001G027082E2AtanSeries
    q11EdgeS001G027082E2AtanDown_exact q11EdgeS001G027082E2AtanUp_exact q11EdgeS001G027082E2AtanH0_exact q11EdgeS001G027082E2AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G027082E2AtanDown = N3.frac (47290226021) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G027082E2AtanUp = N3.frac (23645113011) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G027082E2AtanH0 = N3.frac (8941984684190384028846269710032933706158954826973133414135054183364334131892374000745415266226876205697812770441429307667293) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e7aba9fe5270fab0
  have hBridge7 : q11EdgeS001G027082E2AtanP6 = N3.frac (125099817600840077054284417824389656076266115801985715185665912055982000231690070505752627779649507785861115211782095693310738641) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_ac2c4bcb0a6ed142
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (47290226021 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 47290226021 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G027082E2AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (47290226021 : Int) * (8941984684190384028846269710032933706158954826973133414135054183364334131892374000745415266226876205697812770441429307667293 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (422868476791683566118928678450183566317966173520688426449034108550380939287355190941514710419372863632236453939515379901879834239231153 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G027082E2AtanDown * q11EdgeS001G027082E2AtanH0) = N3.frac (422868476791683566118928678450183566317966173520688426449034108550380939287355190941514710419372863632236453939515379901879834239231153) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (47290226021 : Int) * (125099817600840077054284417824389656076266115801985715185665912055982000231690070505752627779649507785861115211782095693310738641 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (5915998649529601203372166005333787922221080630019664151743472960522497596064297801038467548414308607354771406480296587537715528119348377461 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G027082E2AtanDown * q11EdgeS001G027082E2AtanP6) = N3.frac (5915998649529601203372166005333787922221080630019664151743472960522497596064297801038467548414308607354771406480296587537715528119348377461) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (5915998649529601203372166005333787922221080630019664151743472960522497596064297801038467548414308607354771406480296587537715528119348377461 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (5915998649529601203372166005333787922221080630019664151743472960522497596064297801038467548414308607354771406480296587537715528119348377461 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G027082E2AtanDown * q11EdgeS001G027082E2AtanP6) / (13 : Rat)) = N3.frac (5915998649529601203372166005333787922221080630019664151743472960522497596064297801038467548414308607354771406480296587537715528119348377461) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((422868476791683566118928678450183566317966173520688426449034108550380939287355190941514710419372863632236453939515379901879834239231153 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (5915998649529601203372166005333787922221080630019664151743472960522497596064297801038467548414308607354771406480296587537715528119348377461 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (6645816058629486035466721958492258366310720262428845460905840535832896398617144250586548548620330868829312529117011344434998635845517864885697611299809841209699 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G027082E2AtanDown * q11EdgeS001G027082E2AtanH0) - ((q11EdgeS001G027082E2AtanDown * q11EdgeS001G027082E2AtanP6) / (13 : Rat))) = N3.frac (6645816058629486035466721958492258366310720262428845460905840535832896398617144250586548548620330868829312529117011344434998635845517864885697611299809841209699) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((422868476791683566118928678450183566317966173520688426449034108550380939287355190941514710419372863632236453939515379901879834239231153 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (5915998649529601203372166005333787922221080630019664151743472960522497596064297801038467548414308607354771406480296587537715528119348377461 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (6645816058629486076464592599732394705679830679391995761897929301869168970199411867007456889345914630025892639628169993403564482753973216522066221166894097014429 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G027082E2AtanDown * q11EdgeS001G027082E2AtanH0) + ((q11EdgeS001G027082E2AtanDown * q11EdgeS001G027082E2AtanP6) / (13 : Rat))) = N3.frac (6645816058629486076464592599732394705679830679391995761897929301869168970199411867007456889345914630025892639628169993403564482753973216522066221166894097014429) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((23645113011 : Int) * 1099511627776 - (47290226021 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G027082E2AtanUp - q11EdgeS001G027082E2AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((6645816058629486076464592599732394705679830679391995761897929301869168970199411867007456889345914630025892639628169993403564482753973216522066221166894097014429 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (6645816058770105239913576469794978752895863855634441365234272927359619695445736736982593231704233818438387635469064397515928244082298670586539761978515937992349 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G027082E2AtanDown * q11EdgeS001G027082E2AtanH0) + ((q11EdgeS001G027082E2AtanDown * q11EdgeS001G027082E2AtanP6) / (13 : Rat))) + (q11EdgeS001G027082E2AtanUp - q11EdgeS001G027082E2AtanDown)) = N3.frac (6645816058770105239913576469794978752895863855634441365234272927359619695445736736982593231704233818438387635469064397515928244082298670586539761978515937992349) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G027082E2AtanSeries.lo = N3.frac (6645816058629486035466721958492258366310720262428845460905840535832896398617144250586548548620330868829312529117011344434998635845517864885697611299809841209699) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3107b09dea774c02
  have hBridge52 : q11EdgeS001G027082E2AtanSeries.hi = N3.frac (6645816058770105239913576469794978752895863855634441365234272927359619695445736736982593231704233818438387635469064397515928244082298670586539761978515937992349) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ebf44b35707347b8
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (6645816058629486035466721958492258366310720262428845460905840535832896398617144250586548548620330868829312529117011344434998635845517864885697611299809841209699 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (6645816058629486035466721958492258366310720262428845460905840535832896398617144250586548548620330868829312529117011344434998635845517864885697611299809841209699 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G027082E2AtanDown * q11EdgeS001G027082E2AtanH0) - ((q11EdgeS001G027082E2AtanDown * q11EdgeS001G027082E2AtanP6) / (13 : Rat))) = q11EdgeS001G027082E2AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (6645816058770105239913576469794978752895863855634441365234272927359619695445736736982593231704233818438387635469064397515928244082298670586539761978515937992349 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (6645816058770105239913576469794978752895863855634441365234272927359619695445736736982593231704233818438387635469064397515928244082298670586539761978515937992349 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G027082E2AtanDown * q11EdgeS001G027082E2AtanH0) + ((q11EdgeS001G027082E2AtanDown * q11EdgeS001G027082E2AtanP6) / (13 : Rat))) + (q11EdgeS001G027082E2AtanUp - q11EdgeS001G027082E2AtanDown)) = q11EdgeS001G027082E2AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_44b88c12e7a37b2d : q11EdgeS001G027082E2AtanShifted.lo = N3.frac (4246001855080015351790076000155236174944763585536416484436906423424862188938996845159987461843513046885208196457413688790727812359624082300742044868021757952630876703657190899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G027082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_29f928d31945ce15 : q11EdgeS001G027082E2AtanShifted.hi = N3.frac (4246001855093425844187010444764239594934969666421370675816485405265155929115652241899475822799709866808316850991338580597319029456278026406951257231088749091393102532245035533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G027082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G027082E2AtanShifted_exact : atanS q11EdgeS001G027082E2AtanReduced = q11EdgeS001G027082E2AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G027082E2AtanReduced q11EdgeS001G027082E2AtanRatio q11EdgeS001G027082E2AtanIndex q11EdgeS001G027082E2AtanSeries q11EdgeS001G027082E2AtanShifted
    q11EdgeS001G027082E2AtanIndex_exact q11EdgeS001G027082E2AtanRatio_exact q11EdgeS001G027082E2AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS001G027082E2AtanSeries.lo = N3.frac (6645816058629486035466721958492258366310720262428845460905840535832896398617144250586548548620330868829312529117011344434998635845517864885697611299809841209699) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3107b09dea774c02
  have hBridge9 : q11EdgeS001G027082E2AtanSeries.hi = N3.frac (6645816058770105239913576469794978752895863855634441365234272927359619695445736736982593231704233818438387635469064397515928244082298670586539761978515937992349) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ebf44b35707347b8
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (6645816058629486035466721958492258366310720262428845460905840535832896398617144250586548548620330868829312529117011344434998635845517864885697611299809841209699 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (4246001855080015351790076000155236174944763585536416484436906423424862188938996845159987461843513046885208196457413688790727812359624082300742044868021757952630876703657190899 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS001G027082E2AtanSeries.lo) = N3.frac (4246001855080015351790076000155236174944763585536416484436906423424862188938996845159987461843513046885208196457413688790727812359624082300742044868021757952630876703657190899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (6645816058770105239913576469794978752895863855634441365234272927359619695445736736982593231704233818438387635469064397515928244082298670586539761978515937992349 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (4246001855093425844187010444764239594934969666421370675816485405265155929115652241899475822799709866808316850991338580597319029456278026406951257231088749091393102532245035533 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS001G027082E2AtanSeries.hi) = N3.frac (4246001855093425844187010444764239594934969666421370675816485405265155929115652241899475822799709866808316850991338580597319029456278026406951257231088749091393102532245035533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS001G027082E2AtanShifted.lo = N3.frac (4246001855080015351790076000155236174944763585536416484436906423424862188938996845159987461843513046885208196457413688790727812359624082300742044868021757952630876703657190899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_44b88c12e7a37b2d
  have hBridge21 : q11EdgeS001G027082E2AtanShifted.hi = N3.frac (4246001855093425844187010444764239594934969666421370675816485405265155929115652241899475822799709866808316850991338580597319029456278026406951257231088749091393102532245035533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_29f928d31945ce15
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (4246001855080015351790076000155236174944763585536416484436906423424862188938996845159987461843513046885208196457413688790727812359624082300742044868021757952630876703657190899 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (4246001855080015351790076000155236174944763585536416484436906423424862188938996845159987461843513046885208196457413688790727812359624082300742044868021757952630876703657190899 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS001G027082E2AtanSeries.lo) = q11EdgeS001G027082E2AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (4246001855093425844187010444764239594934969666421370675816485405265155929115652241899475822799709866808316850991338580597319029456278026406951257231088749091393102532245035533 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (4246001855093425844187010444764239594934969666421370675816485405265155929115652241899475822799709866808316850991338580597319029456278026406951257231088749091393102532245035533 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS001G027082E2AtanSeries.hi) = q11EdgeS001G027082E2AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS001G027082E2AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_4d73d73aac6b711c : q11EdgeS001G027082E2AtanPositive.lo = N3.frac (18915371123367071085785958183101158861994463147510555882071296921407461225069049410709130124900177484678359975006514513812910186003454069000152514747526195052091817199900976627) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G027082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ba31b3654534d09b : q11EdgeS001G027082E2AtanPositive.hi = N3.frac (18915371123380481578256617567676503137252041293342309675356675223729759891966842237286563659285898587263827080194849581998932248443370984805666822771147889955897634791120542221) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G027082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G027082E2AtanPositive_exact : atanP q11EdgeS001G027082E2AtanMagnitude = q11EdgeS001G027082E2AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G027082E2AtanMagnitude q11EdgeS001G027082E2AtanReduced q11EdgeS001G027082E2AtanShifted q11EdgeS001G027082E2AtanPositive
    q11EdgeS001G027082E2AtanReduced_exact q11EdgeS001G027082E2AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G027082E2AtanMagnitude = N3.frac (125195766312367196729) (37082367887500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (37082367887500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37082367887499999999 rfl
  have hInt7 : (1 : Int) * 37082367887500000000 < (125195766312367196729 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 88113398424867196728 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G027082E2AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G027082E2AtanShifted.lo = N3.frac (4246001855080015351790076000155236174944763585536416484436906423424862188938996845159987461843513046885208196457413688790727812359624082300742044868021757952630876703657190899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_44b88c12e7a37b2d
  have hBridge24 : q11EdgeS001G027082E2AtanShifted.hi = N3.frac (4246001855093425844187010444764239594934969666421370675816485405265155929115652241899475822799709866808316850991338580597319029456278026406951257231088749091393102532245035533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_29f928d31945ce15
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (4246001855093425844187010444764239594934969666421370675816485405265155929115652241899475822799709866808316850991338580597319029456278026406951257231088749091393102532245035533 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (18915371123367071085785958183101158861994463147510555882071296921407461225069049410709130124900177484678359975006514513812910186003454069000152514747526195052091817199900976627 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G027082E2AtanShifted.hi) = N3.frac (18915371123367071085785958183101158861994463147510555882071296921407461225069049410709130124900177484678359975006514513812910186003454069000152514747526195052091817199900976627) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (4246001855080015351790076000155236174944763585536416484436906423424862188938996845159987461843513046885208196457413688790727812359624082300742044868021757952630876703657190899 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (18915371123380481578256617567676503137252041293342309675356675223729759891966842237286563659285898587263827080194849581998932248443370984805666822771147889955897634791120542221 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G027082E2AtanShifted.lo) = N3.frac (18915371123380481578256617567676503137252041293342309675356675223729759891966842237286563659285898587263827080194849581998932248443370984805666822771147889955897634791120542221) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G027082E2AtanPositive.lo = N3.frac (18915371123367071085785958183101158861994463147510555882071296921407461225069049410709130124900177484678359975006514513812910186003454069000152514747526195052091817199900976627) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4d73d73aac6b711c
  have hBridge46 : q11EdgeS001G027082E2AtanPositive.hi = N3.frac (18915371123380481578256617567676503137252041293342309675356675223729759891966842237286563659285898587263827080194849581998932248443370984805666822771147889955897634791120542221) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ba31b3654534d09b
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (18915371123367071085785958183101158861994463147510555882071296921407461225069049410709130124900177484678359975006514513812910186003454069000152514747526195052091817199900976627 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (18915371123367071085785958183101158861994463147510555882071296921407461225069049410709130124900177484678359975006514513812910186003454069000152514747526195052091817199900976627 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G027082E2AtanShifted.hi) = q11EdgeS001G027082E2AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (18915371123380481578256617567676503137252041293342309675356675223729759891966842237286563659285898587263827080194849581998932248443370984805666822771147889955897634791120542221 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (18915371123380481578256617567676503137252041293342309675356675223729759891966842237286563659285898587263827080194849581998932248443370984805666822771147889955897634791120542221 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G027082E2AtanShifted.lo) = q11EdgeS001G027082E2AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G027082E2AtanValue_exact : atanI q11EdgeS001G027082E2AtanArgument = q11EdgeS001G027082E2AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G027082E2AtanArgument q11EdgeS001G027082E2AtanMagnitude q11EdgeS001G027082E2AtanPositive q11EdgeS001G027082E2AtanValue
    q11EdgeS001G027082E2AtanMagnitude_exact q11EdgeS001G027082E2AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G027082E2AtanArgument = N3.frac (125195766312367196729) (37082367887500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (37082367887500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37082367887499999999 rfl
  have hInt7 : (0 : Int) * 37082367887500000000 ≤ (125195766312367196729 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 125195766312367196729 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G027082E2AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G027082E2AtanPositive.lo = N3.frac (18915371123367071085785958183101158861994463147510555882071296921407461225069049410709130124900177484678359975006514513812910186003454069000152514747526195052091817199900976627) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4d73d73aac6b711c
  have hBridge10 : q11EdgeS001G027082E2AtanPositive.hi = N3.frac (18915371123380481578256617567676503137252041293342309675356675223729759891966842237286563659285898587263827080194849581998932248443370984805666822771147889955897634791120542221) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ba31b3654534d09b
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1410490839554 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (18915371123367071085785958183101158861994463147510555882071296921407461225069049410709130124900177484678359975006514513812910186003454069000152514747526195052091817199900976627 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2001750008817212205825668522727523597408292026546802556723665160905834913853754648854256869082254940915395295844831607131452384788211745901416114473380675272957197164899991552 rfl
  have hInt13 : (18915371123367071085785958183101158861994463147510555882071296921407461225069049410709130124900177484678359975006514513812910186003454069000152514747526195052091817199900976627 : Int) * 1099511627776 < ((1410490839554 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 12743237984450958847648744466632396783751572069854182787503820806683199772051101883617433261799780334970773772807762732729566747322729007107302238052963516727042802835100008447 rfl
  have hBridge14 : (rdn q11EdgeS001G027082E2AtanPositive.lo) = N3.frac (1410490839554) 1099511627776 := root129_rdn_cert (1410490839554 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1410490839556 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (18915371123380481578256617567676503137252041293342309675356675223729759891966842237286563659285898587263827080194849581998932248443370984805666822771147889955897634791120542221 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2001754421241533006838426137430352019243950614214733298838227416143799199718918417275644493500638651958132095709306710832191548195850044803244984458614720413317128443444330495 rfl
  have hInt17 : (18915371123380481578256617567676503137252041293342309675356675223729759891966842237286563659285898587263827080194849581998932248443370984805666822771147889955897634791120542221 : Int) * 1099511627776 ≤ (1410490839556 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 12743233572026638046635986851929568361915913482186252045389258551445235486185938115196045637381396623928036972943287629028827583915090708205473368067729471586682871556555669504 rfl
  have hBridge18 : (rup q11EdgeS001G027082E2AtanPositive.hi) = N3.frac (1410490839556) 1099511627776 := root129_rup_cert (1410490839556 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G027082E2AtanValue.lo = N3.frac (705245419777) (549755813888) := rfl
  have hBridge20 : q11EdgeS001G027082E2AtanValue.hi = N3.frac (352622709889) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1410490839554 : Int) * 549755813888 = (705245419777 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G027082E2AtanPositive.lo) = q11EdgeS001G027082E2AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1410490839556 : Int) * 274877906944 = (352622709889 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G027082E2AtanPositive.hi) = q11EdgeS001G027082E2AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G027082E2 : EV := ⟨⟨((-656945991217 : Rat) / 1099511627776), ((-656945991023 : Rat) / 1099511627776)⟩, ⟨((-1924937381769 : Rat) / 2199023255552), ((-481234345201 : Rat) / 549755813888)⟩, ⟨((705245419777 : Rat) / 549755813888), ((352622709889 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS001G027082E2AtU_exact : edge q11EdgeS001G027082E2U q11EdgeS001G027082Y = q11EdgeS001G027082E2 := by
  refine q11Edge082_exact q11EdgeS001G027082E2U q11EdgeS001G027082Y q11EdgeS001G027082E2LogArgument q11EdgeS001G027082E2AtanArgument q11EdgeS001G027082E2LogValue q11EdgeS001G027082E2AtanValue q11EdgeS001G027082E2
    q11EdgeS001G027082E2LogArgument_exact q11EdgeS001G027082E2AtanArgument_exact q11EdgeS001G027082E2LogValue_exact q11EdgeS001G027082E2AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G027082E2U = N3.frac (125195766312367196729) (313339100403512605000) := rfl
  have hBridge5 : q11EdgeS001G027082Y = N3.frac (7416473577500000) (62667820080702521) := rfl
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
  have hInt17 : 0 < (313339100403512605000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 313339100403512604999 rfl
  have hInt18 : (0 : Int) * 313339100403512605000 ≤ (125195766312367196729 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 125195766312367196729 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G027082E2U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (62667820080702521 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62667820080702520 rfl
  have hInt22 : (0 : Int) * 62667820080702521 ≤ (7416473577500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7416473577500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G027082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G027082E2LogValue.lo = N3.frac (-1924937381769) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G027082E2LogValue.hi = N3.frac (-481234345201) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (-1924937381769 : Int) * (2199023255552 : Int) = (-1924937381769 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G027082E2LogValue.lo) = N3.frac (-1924937381769) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (-481234345201 : Int) * (549755813888 : Int) = (-481234345201 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G027082E2LogValue.hi) = N3.frac (-481234345201) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G027082E2AtanValue.lo = N3.frac (705245419777) (549755813888) := rfl
  have hBridge37 : q11EdgeS001G027082E2AtanValue.hi = N3.frac (352622709889) (274877906944) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((-1924937381769 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-4123960637321 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G027082E2LogValue.lo) - (1 : Rat)) = N3.frac (-4123960637321) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (313339100403512605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (689039968661067285503368232960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (125195766312367196729 : Int) * (-4123960637321 : Int) * (689039968661067285503368232960000 : Int) = (-516302412231440806586701026523009 : Int) * 313339100403512605000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G027082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G027082E2LogValue.lo) - (1 : Rat))) = N3.frac (-516302412231440806586701026523009) (689039968661067285503368232960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (62667820080702521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1076624951032917633599012864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (7416473577500000 : Int) * (705245419777 : Int) * (1076624951032917633599012864 : Int) = (163451063169656763819296875 : Int) * 62667820080702521 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS001G027082Y * q11EdgeS001G027082E2AtanValue.lo) = N3.frac (163451063169656763819296875) (1076624951032917633599012864) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (689039968661067285503368232960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1076624951032917633599012864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (689039968661067285503368232960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-516302412231440806586701026523009 : Int) * 1076624951032917633599012864 + (163451063169656763819296875 : Int) * 689039968661067285503368232960000) * (689039968661067285503368232960000 : Int) = (-411693731802860477742351026523009 : Int) * 689039968661067285503368232960000 * 1076624951032917633599012864 := rfl
  have hBridge57 : ((q11EdgeS001G027082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G027082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS001G027082Y * q11EdgeS001G027082E2AtanValue.lo)) = N3.frac (-411693731802860477742351026523009) (689039968661067285503368232960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((-481234345201 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-1030990159089 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G027082E2LogValue.hi) - (1 : Rat)) = N3.frac (-1030990159089) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (313339100403512605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (172259992165266821375842058240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (125195766312367196729 : Int) * (-1030990159089 : Int) * (172259992165266821375842058240000 : Int) = (-129075603027656723023816670419881 : Int) * 313339100403512605000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS001G027082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G027082E2LogValue.hi) - (1 : Rat))) = N3.frac (-129075603027656723023816670419881) (172259992165266821375842058240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (62667820080702521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (538312475516458816799506432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (7416473577500000 : Int) * (352622709889 : Int) * (538312475516458816799506432 : Int) = (81725531584944264309296875 : Int) * 62667820080702521 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS001G027082Y * q11EdgeS001G027082E2AtanValue.hi) = N3.frac (81725531584944264309296875) (538312475516458816799506432) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (172259992165266821375842058240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (538312475516458816799506432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (172259992165266821375842058240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-129075603027656723023816670419881 : Int) * 538312475516458816799506432 + (81725531584944264309296875 : Int) * 172259992165266821375842058240000) * (172259992165266821375842058240000 : Int) = (-102923432920474558444841670419881 : Int) * 172259992165266821375842058240000 * 538312475516458816799506432 := rfl
  have hBridge77 : ((q11EdgeS001G027082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G027082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS001G027082Y * q11EdgeS001G027082E2AtanValue.hi)) = N3.frac (-102923432920474558444841670419881) (172259992165266821375842058240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (689039968661067285503368232960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-656945991217 : Int) * 689039968661067285503368232960000 ≤ (-411693731802860477742351026523009 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 436361176632383888558794804822016 rfl
  have hInt80 : (-411693731802860477742351026523009 : Int) * 1099511627776 < ((-656945991217 : Int)+1) * 689039968661067285503368232960000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 252678792028683396944573428137983 rfl
  have hBridge81 : (rdn ((q11EdgeS001G027082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G027082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS001G027082Y * q11EdgeS001G027082E2AtanValue.lo))) = N3.frac (-656945991217) 1099511627776 := root129_rdn_cert (-656945991217 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (172259992165266821375842058240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-656945991023 : Int)-1) * 172259992165266821375842058240000 < (-102923432920474558444841670419881 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 112760246056235969018457535545343 rfl
  have hInt84 : (-102923432920474558444841670419881 : Int) * 1099511627776 ≤ (-656945991023 : Int) * 172259992165266821375842058240000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 59499746109030852357384522694656 rfl
  have hBridge85 : (rup ((q11EdgeS001G027082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G027082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS001G027082Y * q11EdgeS001G027082E2AtanValue.hi))) = N3.frac (-656945991023) 1099511627776 := root129_rup_cert (-656945991023 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G027082E2.g.lo = N3.frac (-656945991217) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-656945991217 : Int) * 1099511627776 = (-656945991217 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G027082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G027082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS001G027082Y * q11EdgeS001G027082E2AtanValue.lo))) = q11EdgeS001G027082E2.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G027082E2.g.hi = N3.frac (-656945991023) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-656945991023 : Int) * 1099511627776 = (-656945991023 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G027082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G027082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS001G027082Y * q11EdgeS001G027082E2AtanValue.hi))) = q11EdgeS001G027082E2.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G027082E2.l.lo = N3.frac (-1924937381769) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (-1924937381769 : Int) * 2199023255552 = (-1924937381769 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G027082E2LogValue.lo) = q11EdgeS001G027082E2.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G027082E2.l.hi = N3.frac (-481234345201) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (-481234345201 : Int) * 549755813888 = (-481234345201 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G027082E2LogValue.hi) = q11EdgeS001G027082E2.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G027082E2.a.lo = N3.frac (705245419777) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (705245419777 : Int) * 549755813888 = (705245419777 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS001G027082E2AtanValue.lo = q11EdgeS001G027082E2.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G027082E2.a.hi = N3.frac (352622709889) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (352622709889 : Int) * 274877906944 = (352622709889 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS001G027082E2AtanValue.hi = q11EdgeS001G027082E2.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G027082E2_exact : edge (q11EdgeS001G027082X - 2) q11EdgeS001G027082Y = q11EdgeS001G027082E2 := by
  rw [q11EdgeS001G027082E2U_exact]
  exact q11EdgeS001G027082E2AtU_exact

end Li2Lean.P0.Q11Data
end
