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
def q11EdgeS002G020082E2U : Rat := ((491966677155608958161 : Rat) / 1257456665819175445000)
def q11EdgeS002G020082E2LogArgument : Rat := ((290910587959453612045637549853951848501921 : Rat) / 1581197266413077471910230259690948025000000)
def q11EdgeS002G020082E2AtanArgument : Rat := ((491966677155608958161 : Rat) / 221086807675000000000)
theorem q11EdgeS002G020082E2U_exact : q11EdgeS002G020082X - 2 = q11EdgeS002G020082E2U := by
  have hBridge1 : q11EdgeS002G020082X = N3.frac (3006880008793959848161) (1257456665819175445000) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (1257456665819175445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1257456665819175445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3006880008793959848161 : Int) * 1 - (2 : Int) * 1257456665819175445000) * (1257456665819175445000 : Int) = (491966677155608958161 : Int) * 1257456665819175445000 * 1 := rfl
  have hBridge7 : (q11EdgeS002G020082X - (2 : Rat)) = N3.frac (491966677155608958161) (1257456665819175445000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G020082E2U = N3.frac (491966677155608958161) (1257456665819175445000) := rfl
  have hInt9 : (1257456665819175445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1257456665819175445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (491966677155608958161 : Int) * 1257456665819175445000 = (491966677155608958161 : Int) * 1257456665819175445000 := rfl
  have hBridge12 : (q11EdgeS002G020082X - (2 : Rat)) = q11EdgeS002G020082E2U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G020082E2LogArgument_exact : q11EdgeS002G020082E2U ^ 2 + q11EdgeS002G020082Y ^ 2 = q11EdgeS002G020082E2LogArgument := by
  have hBridge1 : q11EdgeS002G020082E2U = N3.frac (491966677155608958161) (1257456665819175445000) := rfl
  have hInt2 : (1257456665819175445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1257456665819175445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1581197266413077471910230259690948025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (491966677155608958161 : Int) * (491966677155608958161 : Int) * (1581197266413077471910230259690948025000000 : Int) = (242031211431531173140012549853951848501921 : Int) * 1257456665819175445000 * 1257456665819175445000 := rfl
  have hBridge6 : (q11EdgeS002G020082E2U * q11EdgeS002G020082E2U) = N3.frac (242031211431531173140012549853951848501921) (1581197266413077471910230259690948025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082E2U ^ 2) = (q11EdgeS002G020082E2U * q11EdgeS002G020082E2U) := pow_two q11EdgeS002G020082E2U
  have hBridge8 : (q11EdgeS002G020082E2U ^ 2) = N3.frac (242031211431531173140012549853951848501921) (1581197266413077471910230259690948025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((242031211431531173140012549853951848501921 : Int) * 63247890656523098876409210387637921 + (1955175061116897556225000000000000 : Int) * 1581197266413077471910230259690948025000000) * (1581197266413077471910230259690948025000000 : Int) = (290910587959453612045637549853951848501921 : Int) * 1581197266413077471910230259690948025000000 * 63247890656523098876409210387637921 := rfl
  have hBridge21 : ((q11EdgeS002G020082E2U ^ 2) + (q11EdgeS002G020082Y ^ 2)) = N3.frac (290910587959453612045637549853951848501921) (1581197266413077471910230259690948025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G020082E2LogArgument = N3.frac (290910587959453612045637549853951848501921) (1581197266413077471910230259690948025000000) := rfl
  have hInt23 : (1581197266413077471910230259690948025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1581197266413077471910230259690948025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (290910587959453612045637549853951848501921 : Int) * 1581197266413077471910230259690948025000000 = (290910587959453612045637549853951848501921 : Int) * 1581197266413077471910230259690948025000000 := rfl
  have hBridge26 : ((q11EdgeS002G020082E2U ^ 2) + (q11EdgeS002G020082Y ^ 2)) = q11EdgeS002G020082E2LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G020082E2AtanArgument_exact : q11EdgeS002G020082E2U / q11EdgeS002G020082Y = q11EdgeS002G020082E2AtanArgument := by
  have hBridge1 : q11EdgeS002G020082E2U = N3.frac (491966677155608958161) (1257456665819175445000) := rfl
  have hBridge2 : q11EdgeS002G020082Y = N3.frac (44217361535000000) (251491333163835089) := rfl
  have hInt3 : (1257456665819175445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (251491333163835089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (221086807675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (44217361535000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (491966677155608958161 : Int) * 251491333163835089 * (221086807675000000000 : Int) = (491966677155608958161 : Int) * 1257456665819175445000 * (44217361535000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G020082E2U / q11EdgeS002G020082Y) = N3.frac (491966677155608958161) (221086807675000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G020082E2AtanArgument = N3.frac (491966677155608958161) (221086807675000000000) := rfl
  have hInt10 : (221086807675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (221086807675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (491966677155608958161 : Int) * 221086807675000000000 = (491966677155608958161 : Int) * 221086807675000000000 := rfl
  have hBridge13 : (q11EdgeS002G020082E2U / q11EdgeS002G020082Y) = q11EdgeS002G020082E2AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G020082E2LogK : Int := -2
def q11EdgeS002G020082E2LogDown : Rat := ((809157923299 : Rat) / 1099511627776)
def q11EdgeS002G020082E2LogUp : Rat := ((202289480825 : Rat) / 274877906944)
def q11EdgeS002G020082E2LogY : Rat := ((-290353704477 : Rat) / 1908669551075)
theorem q11EdgeS002G020082E2LogK_exact : logRed q11EdgeS002G020082E2LogArgument = q11EdgeS002G020082E2LogK := by
  have hBridge1 : q11EdgeS002G020082E2LogArgument = N3.frac (290910587959453612045637549853951848501921) (1581197266413077471910230259690948025000000) := rfl
  have hInt2 : (1581197266413077471910230259690948025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-407098179715873142521903713631931071943519 : Int) * 290910587959453612045637549853951848501921 + (74898416114153033019262421714944876463603 : Int) * 1581197266413077471910230259690948025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G020082E2LogArgument.num = (290910587959453612045637549853951848501921 : Int) ∧ q11EdgeS002G020082E2LogArgument.den = (1581197266413077471910230259690948025000000 : Nat) := N3.canonical hInt2 (-407098179715873142521903713631931071943519) (74898416114153033019262421714944876463603) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 137 ≤ 290910587959453612045637549853951848501921 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (290910587959453612045637549853951848501921 : Nat) < 2 ^ (137 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 290910587959453612045637549853951848501921 = 137 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1581197266413077471910230259690948025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1581197266413077471910230259690948025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1581197266413077471910230259690948025000000 = 140 := N3.log2 hInt8 hInt9
  have hInt11 : (-3 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt12 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge13 : ((2 : Rat) ^ 3) = 8 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 8) = N3.frac (1) (8) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-3 : Int) = ((1 : Rat) / 8) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 3 = ((1 : Rat) / 8); rw [hBridge13]
  have hBridge16 : pow2z (-3 : Int) = ((1 : Rat) / 8) := hBridge15
  have hBridge17 : pow2z (-3 : Int) = N3.frac (1) (8) := hBridge16.trans hBridge14
  have hInt18 : (1581197266413077471910230259690948025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (197649658301634683988778782461368503125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (290910587959453612045637549853951848501921 : Int) * 8 * (197649658301634683988778782461368503125000 : Int) = (290910587959453612045637549853951848501921 : Int) * 1581197266413077471910230259690948025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS002G020082E2LogArgument / pow2z (-3 : Int)) = N3.frac (290910587959453612045637549853951848501921) (197649658301634683988778782461368503125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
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
  have hInt41 : 0 < (197649658301634683988778782461368503125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 197649658301634683988778782461368503124999 rfl
  have hInt42 : (4 : Int) * 197649658301634683988778782461368503125000 < (290910587959453612045637549853951848501921 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 82133130671822100181797519716381533005762 rfl
  have hBridge43 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G020082E2LogArgument / pow2z (-3 : Int)) := by simpa only [hBridge31, hBridge23] using N3.lt hInt40 hInt41 hInt42
  have hInt44 : (137 : Int) - 140 = -3 := rfl
  have he : (Nat.log2 q11EdgeS002G020082E2LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G020082E2LogArgument.den : Int) = -3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 290910587959453612045637549853951848501921 : Int) - (Nat.log2 1581197266413077471910230259690948025000000 : Int)) = -3
    rw [hBridge7, hBridge10]
    exact hInt44
  exact root129_logRed_upper q11EdgeS002G020082E2LogArgument (-3) he hBridge43
theorem q11EdgeS002G020082E2LogDown_exact : rdn (q11EdgeS002G020082E2LogArgument / pow2z q11EdgeS002G020082E2LogK) = q11EdgeS002G020082E2LogDown := by
  have hInt1 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt2 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge3 : ((2 : Rat) ^ 2) = 4 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 4) = N3.frac (1) (4) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-2 : Int) = ((1 : Rat) / 4) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 2 = ((1 : Rat) / 4); rw [hBridge3]
  have hBridge6 : pow2z (-2 : Int) = ((1 : Rat) / 4) := hBridge5
  have hBridge7 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS002G020082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS002G020082E2LogK]
  have hBridge9 : pow2z q11EdgeS002G020082E2LogK = N3.frac (1) (4) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS002G020082E2LogArgument = N3.frac (290910587959453612045637549853951848501921) (1581197266413077471910230259690948025000000) := rfl
  have hInt11 : (1581197266413077471910230259690948025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (395299316603269367977557564922737006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (290910587959453612045637549853951848501921 : Int) * 4 * (395299316603269367977557564922737006250000 : Int) = (290910587959453612045637549853951848501921 : Int) * 1581197266413077471910230259690948025000000 * (1 : Int) := rfl
  have hBridge16 : (q11EdgeS002G020082E2LogArgument / pow2z q11EdgeS002G020082E2LogK) = N3.frac (290910587959453612045637549853951848501921) (395299316603269367977557564922737006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (395299316603269367977557564922737006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt18 : (809157923299 : Int) * 395299316603269367977557564922737006250000 ≤ (290910587959453612045637549853951848501921 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 356714801241012768517704648284922154207696 rfl
  have hInt19 : (290910587959453612045637549853951848501921 : Int) * 1099511627776 < ((809157923299 : Int)+1) * 395299316603269367977557564922737006250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 38584515362256599459852916637814852042303 rfl
  have hBridge20 : (rdn (q11EdgeS002G020082E2LogArgument / pow2z q11EdgeS002G020082E2LogK)) = N3.frac (809157923299) 1099511627776 := root129_rdn_cert (809157923299 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS002G020082E2LogDown = N3.frac (809157923299) (1099511627776) := rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (809157923299 : Int) * 1099511627776 = (809157923299 : Int) * 1099511627776 := rfl
  have hBridge25 : (rdn (q11EdgeS002G020082E2LogArgument / pow2z q11EdgeS002G020082E2LogK)) = q11EdgeS002G020082E2LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS002G020082E2LogUp_exact : rup (q11EdgeS002G020082E2LogArgument / pow2z q11EdgeS002G020082E2LogK) = q11EdgeS002G020082E2LogUp := by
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
  have hBridge15 : pow2z q11EdgeS002G020082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS002G020082E2LogK]
  have hBridge16 : pow2z q11EdgeS002G020082E2LogK = N3.frac (1) (4) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS002G020082E2LogArgument = N3.frac (290910587959453612045637549853951848501921) (1581197266413077471910230259690948025000000) := rfl
  have hInt18 : (1581197266413077471910230259690948025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (395299316603269367977557564922737006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (290910587959453612045637549853951848501921 : Int) * 4 * (395299316603269367977557564922737006250000 : Int) = (290910587959453612045637549853951848501921 : Int) * 1581197266413077471910230259690948025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS002G020082E2LogArgument / pow2z q11EdgeS002G020082E2LogK) = N3.frac (290910587959453612045637549853951848501921) (395299316603269367977557564922737006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (395299316603269367977557564922737006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt25 : ((809157923300 : Int)-1) * 395299316603269367977557564922737006250000 < (290910587959453612045637549853951848501921 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 356714801241012768517704648284922154207695 rfl
  have hInt26 : (290910587959453612045637549853951848501921 : Int) * 1099511627776 ≤ (809157923300 : Int) * 395299316603269367977557564922737006250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 38584515362256599459852916637814852042304 rfl
  have hBridge27 : (rup (q11EdgeS002G020082E2LogArgument / pow2z q11EdgeS002G020082E2LogK)) = N3.frac (809157923300) 1099511627776 := root129_rup_cert (809157923300 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS002G020082E2LogUp = N3.frac (202289480825) (274877906944) := rfl
  have hInt29 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (809157923300 : Int) * 274877906944 = (202289480825 : Int) * 1099511627776 := rfl
  have hBridge32 : (rup (q11EdgeS002G020082E2LogArgument / pow2z q11EdgeS002G020082E2LogK)) = q11EdgeS002G020082E2LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS002G020082E2LogY_exact : logCoordinate q11EdgeS002G020082E2LogDown = q11EdgeS002G020082E2LogY := by
  have hBridge1 : q11EdgeS002G020082E2LogDown = N3.frac (809157923299) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((809157923299 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-290353704477 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G020082E2LogDown - (1 : Rat)) = N3.frac (-290353704477) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((809157923299 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1908669551075 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G020082E2LogDown + (1 : Rat)) = N3.frac (1908669551075) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1908669551075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1908669551075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-290353704477 : Int) * 1099511627776 * (1908669551075 : Int) = (-290353704477 : Int) * 1099511627776 * (1908669551075 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G020082E2LogDown - (1 : Rat)) / (q11EdgeS002G020082E2LogDown + (1 : Rat))) = N3.frac (-290353704477) (1908669551075) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G020082E2LogDown = ((q11EdgeS002G020082E2LogDown - (1 : Rat)) / (q11EdgeS002G020082E2LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G020082E2LogDown = N3.frac (-290353704477) (1908669551075) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G020082E2LogY = N3.frac (-290353704477) (1908669551075) := rfl
  have hInt23 : (1908669551075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1908669551075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-290353704477 : Int) * 1908669551075 = (-290353704477 : Int) * 1908669551075 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G020082E2LogDown = q11EdgeS002G020082E2LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G020082E2LogH0 : Rat := ((7113515888817729727477696156045875251866127853419927475985374784340635855353662327299554085350374478358302051390448349535524 : Rat) / 7058300400474436359418217981902142990308829295189603981511242440922380792882943410080486950560155299152468370342254638671875)
def q11EdgeS002G020082E2LogH1 : Rat := ((1964841079959267840744871789606818293900513701813367660917060814421818192212902081802687172316224843 : Rat) / 5812458995022282414122997988969656555130178389674962429796169851208662460212873361068242340087890625)
def q11EdgeS002G020082E2LogH2 : Rat := ((108157521206301935552449841521502539902725923970618997846710368811933119264 : Rat) / 531835296379793627960803607925683324900624715226727684128687282602294921875)
def q11EdgeS002G020082E2LogH3 : Rat := ((21237840193009365886933861397494077230750424663841 : Rat) / 145987498260690238867206258941368449257212035546875)
def q11EdgeS002G020082E2LogH4 : Rat := ((40831961470540915818803636 : Rat) / 360658926064883361331906875)
def q11EdgeS002G020082E2LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G020082E2LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G020082E2LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G020082E2LogP1 : Rat := ((84305273703517049843529 : Rat) / 3643019455200842033655625)
def q11EdgeS002G020082E2LogP2 : Rat := ((7107379174224923389362878677376467363383173841 : Rat) / 13271590750971839897018750812851677205201094140625)
def q11EdgeS002G020082E2LogP3 : Rat := ((599189546597709158514378195552527803804403743652798848441560455924889 : Rat) / 48348663307253966178254873447789393172784065020611607648062480236572265625)
def q11EdgeS002G020082E2LogP4 : Rat := ((50514838726206153902657024611630823317354906150024544886445790708658855374130524758426693281 : Rat) / 176135121061281285276454484514232016822126617868938255448368783369959468491299192759643707275390625)
def q11EdgeS002G020082E2LogP5 : Rat := ((4258667304901832373025719640366309544233636212157449035754852111298785367529619098602814761296703271828157925628649 : Rat) / 641663672770403305401656180172922090028075390471782180137385676447489162989358491825498813687286845377497124576568603515625)
def q11EdgeS002G020082E2LogP6 : Rat := ((359028112751968275017800849102802788406981908746955097997300957724780357431585559334295387649532735917895895014274263692339841184409662321 : Rat) / 2337593243598206026736685341137824614068444940933143844537089082206565257087266369050886842691151488058934420042498672701837126278936862945556640625)
theorem q11EdgeS002G020082E2LogH6_exact : hsum (q11EdgeS002G020082E2LogY ^ 2) 6 0 = q11EdgeS002G020082E2LogH6 := by
  have hBridge1 : q11EdgeS002G020082E2LogY = N3.frac (-290353704477) (1908669551075) := rfl
  have hInt2 : (1908669551075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1908669551075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3643019455200842033655625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-290353704477 : Int) * (-290353704477 : Int) * (3643019455200842033655625 : Int) = (84305273703517049843529 : Int) * 1908669551075 * 1908669551075 := rfl
  have hBridge6 : (q11EdgeS002G020082E2LogY * q11EdgeS002G020082E2LogY) = N3.frac (84305273703517049843529) (3643019455200842033655625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082E2LogY ^ 2) = (q11EdgeS002G020082E2LogY * q11EdgeS002G020082E2LogY) := pow_two q11EdgeS002G020082E2LogY
  have hBridge8 : (q11EdgeS002G020082E2LogY ^ 2) = N3.frac (84305273703517049843529) (3643019455200842033655625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G020082E2LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G020082E2LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G020082E2LogH5_exact : hsum (q11EdgeS002G020082E2LogY ^ 2) 5 1 = q11EdgeS002G020082E2LogH5 := by
  have hBridge1 : q11EdgeS002G020082E2LogY = N3.frac (-290353704477) (1908669551075) := rfl
  have hInt2 : (1908669551075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1908669551075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3643019455200842033655625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-290353704477 : Int) * (-290353704477 : Int) * (3643019455200842033655625 : Int) = (84305273703517049843529 : Int) * 1908669551075 * 1908669551075 := rfl
  have hBridge6 : (q11EdgeS002G020082E2LogY * q11EdgeS002G020082E2LogY) = N3.frac (84305273703517049843529) (3643019455200842033655625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082E2LogY ^ 2) = (q11EdgeS002G020082E2LogY * q11EdgeS002G020082E2LogY) := pow_two q11EdgeS002G020082E2LogY
  have hBridge8 : (q11EdgeS002G020082E2LogY ^ 2) = N3.frac (84305273703517049843529) (3643019455200842033655625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G020082E2LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G020082E2LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3643019455200842033655625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (84305273703517049843529 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3643019455200842033655625 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G020082E2LogY ^ 2) * q11EdgeS002G020082E2LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G020082E2LogY ^ 2) * q11EdgeS002G020082E2LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G020082E2LogY ^ 2) * q11EdgeS002G020082E2LogH6)) = q11EdgeS002G020082E2LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G020082E2LogY ^ 2) 5 0 q11EdgeS002G020082E2LogH6 q11EdgeS002G020082E2LogH5 q11EdgeS002G020082E2LogH6_exact hBridge32
theorem q11EdgeS002G020082E2LogH4_exact : hsum (q11EdgeS002G020082E2LogY ^ 2) 4 2 = q11EdgeS002G020082E2LogH4 := by
  have hBridge1 : q11EdgeS002G020082E2LogY = N3.frac (-290353704477) (1908669551075) := rfl
  have hInt2 : (1908669551075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1908669551075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3643019455200842033655625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-290353704477 : Int) * (-290353704477 : Int) * (3643019455200842033655625 : Int) = (84305273703517049843529 : Int) * 1908669551075 * 1908669551075 := rfl
  have hBridge6 : (q11EdgeS002G020082E2LogY * q11EdgeS002G020082E2LogY) = N3.frac (84305273703517049843529) (3643019455200842033655625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082E2LogY ^ 2) = (q11EdgeS002G020082E2LogY * q11EdgeS002G020082E2LogY) := pow_two q11EdgeS002G020082E2LogY
  have hBridge8 : (q11EdgeS002G020082E2LogY ^ 2) = N3.frac (84305273703517049843529) (3643019455200842033655625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G020082E2LogH4 = N3.frac (40831961470540915818803636) (360658926064883361331906875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G020082E2LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3643019455200842033655625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (40073214007209262370211875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (84305273703517049843529 : Int) * (1 : Int) * (40073214007209262370211875 : Int) = (84305273703517049843529 : Int) * 3643019455200842033655625 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G020082E2LogY ^ 2) * q11EdgeS002G020082E2LogH5) = N3.frac (84305273703517049843529) (40073214007209262370211875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40073214007209262370211875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (360658926064883361331906875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 40073214007209262370211875 + (84305273703517049843529 : Int) * 9) * (360658926064883361331906875 : Int) = (40831961470540915818803636 : Int) * 9 * 40073214007209262370211875 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G020082E2LogY ^ 2) * q11EdgeS002G020082E2LogH5)) = N3.frac (40831961470540915818803636) (360658926064883361331906875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (360658926064883361331906875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (360658926064883361331906875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (40831961470540915818803636 : Int) * 360658926064883361331906875 = (40831961470540915818803636 : Int) * 360658926064883361331906875 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G020082E2LogY ^ 2) * q11EdgeS002G020082E2LogH5)) = q11EdgeS002G020082E2LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G020082E2LogY ^ 2) 4 1 q11EdgeS002G020082E2LogH5 q11EdgeS002G020082E2LogH4 q11EdgeS002G020082E2LogH5_exact hBridge32
theorem q11EdgeS002G020082E2LogH3_exact : hsum (q11EdgeS002G020082E2LogY ^ 2) 3 3 = q11EdgeS002G020082E2LogH3 := by
  have hBridge1 : q11EdgeS002G020082E2LogY = N3.frac (-290353704477) (1908669551075) := rfl
  have hInt2 : (1908669551075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1908669551075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3643019455200842033655625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-290353704477 : Int) * (-290353704477 : Int) * (3643019455200842033655625 : Int) = (84305273703517049843529 : Int) * 1908669551075 * 1908669551075 := rfl
  have hBridge6 : (q11EdgeS002G020082E2LogY * q11EdgeS002G020082E2LogY) = N3.frac (84305273703517049843529) (3643019455200842033655625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082E2LogY ^ 2) = (q11EdgeS002G020082E2LogY * q11EdgeS002G020082E2LogY) := pow_two q11EdgeS002G020082E2LogY
  have hBridge8 : (q11EdgeS002G020082E2LogY ^ 2) = N3.frac (84305273703517049843529) (3643019455200842033655625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G020082E2LogH3 = N3.frac (21237840193009365886933861397494077230750424663841) (145987498260690238867206258941368449257212035546875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G020082E2LogH4 = N3.frac (40831961470540915818803636) (360658926064883361331906875) := rfl
  have hInt19 : (3643019455200842033655625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (360658926064883361331906875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (145987498260690238867206258941368449257212035546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (84305273703517049843529 : Int) * (40831961470540915818803636 : Int) * (145987498260690238867206258941368449257212035546875 : Int) = (382483298625046048761538691584298765434419585716 : Int) * 3643019455200842033655625 * 360658926064883361331906875 := rfl
  have hBridge23 : ((q11EdgeS002G020082E2LogY ^ 2) * q11EdgeS002G020082E2LogH4) = N3.frac (382483298625046048761538691584298765434419585716) (145987498260690238867206258941368449257212035546875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (145987498260690238867206258941368449257212035546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (145987498260690238867206258941368449257212035546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 145987498260690238867206258941368449257212035546875 + (382483298625046048761538691584298765434419585716 : Int) * 7) * (145987498260690238867206258941368449257212035546875 : Int) = (21237840193009365886933861397494077230750424663841 : Int) * 7 * 145987498260690238867206258941368449257212035546875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G020082E2LogY ^ 2) * q11EdgeS002G020082E2LogH4)) = N3.frac (21237840193009365886933861397494077230750424663841) (145987498260690238867206258941368449257212035546875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (145987498260690238867206258941368449257212035546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (145987498260690238867206258941368449257212035546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (21237840193009365886933861397494077230750424663841 : Int) * 145987498260690238867206258941368449257212035546875 = (21237840193009365886933861397494077230750424663841 : Int) * 145987498260690238867206258941368449257212035546875 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G020082E2LogY ^ 2) * q11EdgeS002G020082E2LogH4)) = q11EdgeS002G020082E2LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G020082E2LogY ^ 2) 3 2 q11EdgeS002G020082E2LogH4 q11EdgeS002G020082E2LogH3 q11EdgeS002G020082E2LogH4_exact hBridge32
theorem q11EdgeS002G020082E2LogH2_exact : hsum (q11EdgeS002G020082E2LogY ^ 2) 2 4 = q11EdgeS002G020082E2LogH2 := by
  have hBridge1 : q11EdgeS002G020082E2LogY = N3.frac (-290353704477) (1908669551075) := rfl
  have hInt2 : (1908669551075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1908669551075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3643019455200842033655625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-290353704477 : Int) * (-290353704477 : Int) * (3643019455200842033655625 : Int) = (84305273703517049843529 : Int) * 1908669551075 * 1908669551075 := rfl
  have hBridge6 : (q11EdgeS002G020082E2LogY * q11EdgeS002G020082E2LogY) = N3.frac (84305273703517049843529) (3643019455200842033655625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082E2LogY ^ 2) = (q11EdgeS002G020082E2LogY * q11EdgeS002G020082E2LogY) := pow_two q11EdgeS002G020082E2LogY
  have hBridge8 : (q11EdgeS002G020082E2LogY ^ 2) = N3.frac (84305273703517049843529) (3643019455200842033655625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G020082E2LogH2 = N3.frac (108157521206301935552449841521502539902725923970618997846710368811933119264) (531835296379793627960803607925683324900624715226727684128687282602294921875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G020082E2LogH3 = N3.frac (21237840193009365886933861397494077230750424663841) (145987498260690238867206258941368449257212035546875) := rfl
  have hInt19 : (3643019455200842033655625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (145987498260690238867206258941368449257212035546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (531835296379793627960803607925683324900624715226727684128687282602294921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (84305273703517049843529 : Int) * (21237840193009365886933861397494077230750424663841 : Int) * (531835296379793627960803607925683324900624715226727684128687282602294921875 : Int) = (1790461930343209960289119936365874922600980925273461020972912291474134889 : Int) * 3643019455200842033655625 * 145987498260690238867206258941368449257212035546875 := rfl
  have hBridge23 : ((q11EdgeS002G020082E2LogY ^ 2) * q11EdgeS002G020082E2LogH3) = N3.frac (1790461930343209960289119936365874922600980925273461020972912291474134889) (531835296379793627960803607925683324900624715226727684128687282602294921875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (531835296379793627960803607925683324900624715226727684128687282602294921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (531835296379793627960803607925683324900624715226727684128687282602294921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 531835296379793627960803607925683324900624715226727684128687282602294921875 + (1790461930343209960289119936365874922600980925273461020972912291474134889 : Int) * 5) * (531835296379793627960803607925683324900624715226727684128687282602294921875 : Int) = (108157521206301935552449841521502539902725923970618997846710368811933119264 : Int) * 5 * 531835296379793627960803607925683324900624715226727684128687282602294921875 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G020082E2LogY ^ 2) * q11EdgeS002G020082E2LogH3)) = N3.frac (108157521206301935552449841521502539902725923970618997846710368811933119264) (531835296379793627960803607925683324900624715226727684128687282602294921875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (531835296379793627960803607925683324900624715226727684128687282602294921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (531835296379793627960803607925683324900624715226727684128687282602294921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (108157521206301935552449841521502539902725923970618997846710368811933119264 : Int) * 531835296379793627960803607925683324900624715226727684128687282602294921875 = (108157521206301935552449841521502539902725923970618997846710368811933119264 : Int) * 531835296379793627960803607925683324900624715226727684128687282602294921875 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G020082E2LogY ^ 2) * q11EdgeS002G020082E2LogH3)) = q11EdgeS002G020082E2LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G020082E2LogY ^ 2) 2 3 q11EdgeS002G020082E2LogH3 q11EdgeS002G020082E2LogH2 q11EdgeS002G020082E2LogH3_exact hBridge32
theorem q11EdgeS002G020082E2LogH1_exact : hsum (q11EdgeS002G020082E2LogY ^ 2) 1 5 = q11EdgeS002G020082E2LogH1 := by
  have hBridge1 : q11EdgeS002G020082E2LogY = N3.frac (-290353704477) (1908669551075) := rfl
  have hInt2 : (1908669551075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1908669551075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3643019455200842033655625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-290353704477 : Int) * (-290353704477 : Int) * (3643019455200842033655625 : Int) = (84305273703517049843529 : Int) * 1908669551075 * 1908669551075 := rfl
  have hBridge6 : (q11EdgeS002G020082E2LogY * q11EdgeS002G020082E2LogY) = N3.frac (84305273703517049843529) (3643019455200842033655625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082E2LogY ^ 2) = (q11EdgeS002G020082E2LogY * q11EdgeS002G020082E2LogY) := pow_two q11EdgeS002G020082E2LogY
  have hBridge8 : (q11EdgeS002G020082E2LogY ^ 2) = N3.frac (84305273703517049843529) (3643019455200842033655625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G020082E2LogH1 = N3.frac (1964841079959267840744871789606818293900513701813367660917060814421818192212902081802687172316224843) (5812458995022282414122997988969656555130178389674962429796169851208662460212873361068242340087890625) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G020082E2LogH2 = N3.frac (108157521206301935552449841521502539902725923970618997846710368811933119264) (531835296379793627960803607925683324900624715226727684128687282602294921875) := rfl
  have hInt19 : (3643019455200842033655625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (531835296379793627960803607925683324900624715226727684128687282602294921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1937486331674094138040999329656552185043392796558320809932056617069554153404291120356080780029296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (84305273703517049843529 : Int) * (108157521206301935552449841521502539902725923970618997846710368811933119264 : Int) * (1937486331674094138040999329656552185043392796558320809932056617069554153404291120356080780029296875 : Int) = (9118249428391234234624153316755369619040301751682283661668065784088012936203653815535464095642656 : Int) * 3643019455200842033655625 * 531835296379793627960803607925683324900624715226727684128687282602294921875 := rfl
  have hBridge23 : ((q11EdgeS002G020082E2LogY ^ 2) * q11EdgeS002G020082E2LogH2) = N3.frac (9118249428391234234624153316755369619040301751682283661668065784088012936203653815535464095642656) (1937486331674094138040999329656552185043392796558320809932056617069554153404291120356080780029296875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1937486331674094138040999329656552185043392796558320809932056617069554153404291120356080780029296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5812458995022282414122997988969656555130178389674962429796169851208662460212873361068242340087890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1937486331674094138040999329656552185043392796558320809932056617069554153404291120356080780029296875 + (9118249428391234234624153316755369619040301751682283661668065784088012936203653815535464095642656 : Int) * 3) * (5812458995022282414122997988969656555130178389674962429796169851208662460212873361068242340087890625 : Int) = (1964841079959267840744871789606818293900513701813367660917060814421818192212902081802687172316224843 : Int) * 3 * 1937486331674094138040999329656552185043392796558320809932056617069554153404291120356080780029296875 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G020082E2LogY ^ 2) * q11EdgeS002G020082E2LogH2)) = N3.frac (1964841079959267840744871789606818293900513701813367660917060814421818192212902081802687172316224843) (5812458995022282414122997988969656555130178389674962429796169851208662460212873361068242340087890625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5812458995022282414122997988969656555130178389674962429796169851208662460212873361068242340087890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5812458995022282414122997988969656555130178389674962429796169851208662460212873361068242340087890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1964841079959267840744871789606818293900513701813367660917060814421818192212902081802687172316224843 : Int) * 5812458995022282414122997988969656555130178389674962429796169851208662460212873361068242340087890625 = (1964841079959267840744871789606818293900513701813367660917060814421818192212902081802687172316224843 : Int) * 5812458995022282414122997988969656555130178389674962429796169851208662460212873361068242340087890625 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G020082E2LogY ^ 2) * q11EdgeS002G020082E2LogH2)) = q11EdgeS002G020082E2LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G020082E2LogY ^ 2) 1 4 q11EdgeS002G020082E2LogH2 q11EdgeS002G020082E2LogH1 q11EdgeS002G020082E2LogH2_exact hBridge32
theorem q11EdgeS002G020082E2LogH0_exact : hsum (q11EdgeS002G020082E2LogY ^ 2) 0 6 = q11EdgeS002G020082E2LogH0 := by
  have hBridge1 : q11EdgeS002G020082E2LogY = N3.frac (-290353704477) (1908669551075) := rfl
  have hInt2 : (1908669551075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1908669551075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3643019455200842033655625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-290353704477 : Int) * (-290353704477 : Int) * (3643019455200842033655625 : Int) = (84305273703517049843529 : Int) * 1908669551075 * 1908669551075 := rfl
  have hBridge6 : (q11EdgeS002G020082E2LogY * q11EdgeS002G020082E2LogY) = N3.frac (84305273703517049843529) (3643019455200842033655625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082E2LogY ^ 2) = (q11EdgeS002G020082E2LogY * q11EdgeS002G020082E2LogY) := pow_two q11EdgeS002G020082E2LogY
  have hBridge8 : (q11EdgeS002G020082E2LogY ^ 2) = N3.frac (84305273703517049843529) (3643019455200842033655625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G020082E2LogH0 = N3.frac (7113515888817729727477696156045875251866127853419927475985374784340635855353662327299554085350374478358302051390448349535524) (7058300400474436359418217981902142990308829295189603981511242440922380792882943410080486950560155299152468370342254638671875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G020082E2LogH1 = N3.frac (1964841079959267840744871789606818293900513701813367660917060814421818192212902081802687172316224843) (5812458995022282414122997988969656555130178389674962429796169851208662460212873361068242340087890625) := rfl
  have hInt19 : (3643019455200842033655625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5812458995022282414122997988969656555130178389674962429796169851208662460212873361068242340087890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7058300400474436359418217981902142990308829295189603981511242440922380792882943410080486950560155299152468370342254638671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (84305273703517049843529 : Int) * (1964841079959267840744871789606818293900513701813367660917060814421818192212902081802687172316224843 : Int) * (7058300400474436359418217981902142990308829295189603981511242440922380792882943410080486950560155299152468370342254638671875 : Int) = (55215488343293368059478174143732261557298558230323494474132343418255062470718917219067134790219179205833681048193710863649 : Int) * 3643019455200842033655625 * 5812458995022282414122997988969656555130178389674962429796169851208662460212873361068242340087890625 := rfl
  have hBridge23 : ((q11EdgeS002G020082E2LogY ^ 2) * q11EdgeS002G020082E2LogH1) = N3.frac (55215488343293368059478174143732261557298558230323494474132343418255062470718917219067134790219179205833681048193710863649) (7058300400474436359418217981902142990308829295189603981511242440922380792882943410080486950560155299152468370342254638671875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7058300400474436359418217981902142990308829295189603981511242440922380792882943410080486950560155299152468370342254638671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7058300400474436359418217981902142990308829295189603981511242440922380792882943410080486950560155299152468370342254638671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7058300400474436359418217981902142990308829295189603981511242440922380792882943410080486950560155299152468370342254638671875 + (55215488343293368059478174143732261557298558230323494474132343418255062470718917219067134790219179205833681048193710863649 : Int) * 1) * (7058300400474436359418217981902142990308829295189603981511242440922380792882943410080486950560155299152468370342254638671875 : Int) = (7113515888817729727477696156045875251866127853419927475985374784340635855353662327299554085350374478358302051390448349535524 : Int) * 1 * 7058300400474436359418217981902142990308829295189603981511242440922380792882943410080486950560155299152468370342254638671875 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G020082E2LogY ^ 2) * q11EdgeS002G020082E2LogH1)) = N3.frac (7113515888817729727477696156045875251866127853419927475985374784340635855353662327299554085350374478358302051390448349535524) (7058300400474436359418217981902142990308829295189603981511242440922380792882943410080486950560155299152468370342254638671875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7058300400474436359418217981902142990308829295189603981511242440922380792882943410080486950560155299152468370342254638671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7058300400474436359418217981902142990308829295189603981511242440922380792882943410080486950560155299152468370342254638671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7113515888817729727477696156045875251866127853419927475985374784340635855353662327299554085350374478358302051390448349535524 : Int) * 7058300400474436359418217981902142990308829295189603981511242440922380792882943410080486950560155299152468370342254638671875 = (7113515888817729727477696156045875251866127853419927475985374784340635855353662327299554085350374478358302051390448349535524 : Int) * 7058300400474436359418217981902142990308829295189603981511242440922380792882943410080486950560155299152468370342254638671875 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G020082E2LogY ^ 2) * q11EdgeS002G020082E2LogH1)) = q11EdgeS002G020082E2LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G020082E2LogY ^ 2) 0 5 q11EdgeS002G020082E2LogH1 q11EdgeS002G020082E2LogH0 q11EdgeS002G020082E2LogH1_exact hBridge32
theorem q11EdgeS002G020082E2LogP0_exact : (q11EdgeS002G020082E2LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G020082E2LogP0 := by
  have hBridge1 : q11EdgeS002G020082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G020082E2LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G020082E2LogP1_exact : (q11EdgeS002G020082E2LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G020082E2LogP1 := by
  have hBridge1 : q11EdgeS002G020082E2LogP1 = N3.frac (84305273703517049843529) (3643019455200842033655625) := rfl
  have hBridge2 : q11EdgeS002G020082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G020082E2LogY = N3.frac (-290353704477) (1908669551075) := rfl
  have hInt4 : (1908669551075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1908669551075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3643019455200842033655625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-290353704477 : Int) * (-290353704477 : Int) * (3643019455200842033655625 : Int) = (84305273703517049843529 : Int) * 1908669551075 * 1908669551075 := rfl
  have hBridge8 : (q11EdgeS002G020082E2LogY * q11EdgeS002G020082E2LogY) = N3.frac (84305273703517049843529) (3643019455200842033655625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G020082E2LogY ^ 2) = (q11EdgeS002G020082E2LogY * q11EdgeS002G020082E2LogY) := pow_two q11EdgeS002G020082E2LogY
  have hBridge10 : (q11EdgeS002G020082E2LogY ^ 2) = N3.frac (84305273703517049843529) (3643019455200842033655625) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3643019455200842033655625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3643019455200842033655625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (84305273703517049843529 : Int) * (3643019455200842033655625 : Int) = (84305273703517049843529 : Int) * 1 * 3643019455200842033655625 := rfl
  have hBridge15 : (q11EdgeS002G020082E2LogP0 * (q11EdgeS002G020082E2LogY ^ 2)) = N3.frac (84305273703517049843529) (3643019455200842033655625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3643019455200842033655625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3643019455200842033655625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (84305273703517049843529 : Int) * 3643019455200842033655625 = (84305273703517049843529 : Int) * 3643019455200842033655625 := rfl
  have hBridge19 : (q11EdgeS002G020082E2LogP0 * (q11EdgeS002G020082E2LogY ^ 2)) = q11EdgeS002G020082E2LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G020082E2LogY ^ 2) 0 q11EdgeS002G020082E2LogP0 q11EdgeS002G020082E2LogP1 q11EdgeS002G020082E2LogP0_exact hBridge19
theorem q11EdgeS002G020082E2LogP2_exact : (q11EdgeS002G020082E2LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G020082E2LogP2 := by
  have hBridge1 : q11EdgeS002G020082E2LogP2 = N3.frac (7107379174224923389362878677376467363383173841) (13271590750971839897018750812851677205201094140625) := rfl
  have hBridge2 : q11EdgeS002G020082E2LogP1 = N3.frac (84305273703517049843529) (3643019455200842033655625) := rfl
  have hBridge3 : q11EdgeS002G020082E2LogY = N3.frac (-290353704477) (1908669551075) := rfl
  have hInt4 : (1908669551075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1908669551075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3643019455200842033655625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-290353704477 : Int) * (-290353704477 : Int) * (3643019455200842033655625 : Int) = (84305273703517049843529 : Int) * 1908669551075 * 1908669551075 := rfl
  have hBridge8 : (q11EdgeS002G020082E2LogY * q11EdgeS002G020082E2LogY) = N3.frac (84305273703517049843529) (3643019455200842033655625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G020082E2LogY ^ 2) = (q11EdgeS002G020082E2LogY * q11EdgeS002G020082E2LogY) := pow_two q11EdgeS002G020082E2LogY
  have hBridge10 : (q11EdgeS002G020082E2LogY ^ 2) = N3.frac (84305273703517049843529) (3643019455200842033655625) := hBridge9.trans hBridge8
  have hInt11 : (3643019455200842033655625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3643019455200842033655625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13271590750971839897018750812851677205201094140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (84305273703517049843529 : Int) * (84305273703517049843529 : Int) * (13271590750971839897018750812851677205201094140625 : Int) = (7107379174224923389362878677376467363383173841 : Int) * 3643019455200842033655625 * 3643019455200842033655625 := rfl
  have hBridge15 : (q11EdgeS002G020082E2LogP1 * (q11EdgeS002G020082E2LogY ^ 2)) = N3.frac (7107379174224923389362878677376467363383173841) (13271590750971839897018750812851677205201094140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13271590750971839897018750812851677205201094140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13271590750971839897018750812851677205201094140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7107379174224923389362878677376467363383173841 : Int) * 13271590750971839897018750812851677205201094140625 = (7107379174224923389362878677376467363383173841 : Int) * 13271590750971839897018750812851677205201094140625 := rfl
  have hBridge19 : (q11EdgeS002G020082E2LogP1 * (q11EdgeS002G020082E2LogY ^ 2)) = q11EdgeS002G020082E2LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G020082E2LogY ^ 2) 1 q11EdgeS002G020082E2LogP1 q11EdgeS002G020082E2LogP2 q11EdgeS002G020082E2LogP1_exact hBridge19
theorem q11EdgeS002G020082E2LogP3_exact : (q11EdgeS002G020082E2LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G020082E2LogP3 := by
  have hBridge1 : q11EdgeS002G020082E2LogP3 = N3.frac (599189546597709158514378195552527803804403743652798848441560455924889) (48348663307253966178254873447789393172784065020611607648062480236572265625) := rfl
  have hBridge2 : q11EdgeS002G020082E2LogP2 = N3.frac (7107379174224923389362878677376467363383173841) (13271590750971839897018750812851677205201094140625) := rfl
  have hBridge3 : q11EdgeS002G020082E2LogY = N3.frac (-290353704477) (1908669551075) := rfl
  have hInt4 : (1908669551075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1908669551075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3643019455200842033655625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-290353704477 : Int) * (-290353704477 : Int) * (3643019455200842033655625 : Int) = (84305273703517049843529 : Int) * 1908669551075 * 1908669551075 := rfl
  have hBridge8 : (q11EdgeS002G020082E2LogY * q11EdgeS002G020082E2LogY) = N3.frac (84305273703517049843529) (3643019455200842033655625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G020082E2LogY ^ 2) = (q11EdgeS002G020082E2LogY * q11EdgeS002G020082E2LogY) := pow_two q11EdgeS002G020082E2LogY
  have hBridge10 : (q11EdgeS002G020082E2LogY ^ 2) = N3.frac (84305273703517049843529) (3643019455200842033655625) := hBridge9.trans hBridge8
  have hInt11 : (13271590750971839897018750812851677205201094140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3643019455200842033655625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (48348663307253966178254873447789393172784065020611607648062480236572265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7107379174224923389362878677376467363383173841 : Int) * (84305273703517049843529 : Int) * (48348663307253966178254873447789393172784065020611607648062480236572265625 : Int) = (599189546597709158514378195552527803804403743652798848441560455924889 : Int) * 13271590750971839897018750812851677205201094140625 * 3643019455200842033655625 := rfl
  have hBridge15 : (q11EdgeS002G020082E2LogP2 * (q11EdgeS002G020082E2LogY ^ 2)) = N3.frac (599189546597709158514378195552527803804403743652798848441560455924889) (48348663307253966178254873447789393172784065020611607648062480236572265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (48348663307253966178254873447789393172784065020611607648062480236572265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (48348663307253966178254873447789393172784065020611607648062480236572265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (599189546597709158514378195552527803804403743652798848441560455924889 : Int) * 48348663307253966178254873447789393172784065020611607648062480236572265625 = (599189546597709158514378195552527803804403743652798848441560455924889 : Int) * 48348663307253966178254873447789393172784065020611607648062480236572265625 := rfl
  have hBridge19 : (q11EdgeS002G020082E2LogP2 * (q11EdgeS002G020082E2LogY ^ 2)) = q11EdgeS002G020082E2LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G020082E2LogY ^ 2) 2 q11EdgeS002G020082E2LogP2 q11EdgeS002G020082E2LogP3 q11EdgeS002G020082E2LogP2_exact hBridge19
theorem q11EdgeS002G020082E2LogP4_exact : (q11EdgeS002G020082E2LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G020082E2LogP4 := by
  have hBridge1 : q11EdgeS002G020082E2LogP4 = N3.frac (50514838726206153902657024611630823317354906150024544886445790708658855374130524758426693281) (176135121061281285276454484514232016822126617868938255448368783369959468491299192759643707275390625) := rfl
  have hBridge2 : q11EdgeS002G020082E2LogP3 = N3.frac (599189546597709158514378195552527803804403743652798848441560455924889) (48348663307253966178254873447789393172784065020611607648062480236572265625) := rfl
  have hBridge3 : q11EdgeS002G020082E2LogY = N3.frac (-290353704477) (1908669551075) := rfl
  have hInt4 : (1908669551075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1908669551075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3643019455200842033655625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-290353704477 : Int) * (-290353704477 : Int) * (3643019455200842033655625 : Int) = (84305273703517049843529 : Int) * 1908669551075 * 1908669551075 := rfl
  have hBridge8 : (q11EdgeS002G020082E2LogY * q11EdgeS002G020082E2LogY) = N3.frac (84305273703517049843529) (3643019455200842033655625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G020082E2LogY ^ 2) = (q11EdgeS002G020082E2LogY * q11EdgeS002G020082E2LogY) := pow_two q11EdgeS002G020082E2LogY
  have hBridge10 : (q11EdgeS002G020082E2LogY ^ 2) = N3.frac (84305273703517049843529) (3643019455200842033655625) := hBridge9.trans hBridge8
  have hInt11 : (48348663307253966178254873447789393172784065020611607648062480236572265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3643019455200842033655625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (176135121061281285276454484514232016822126617868938255448368783369959468491299192759643707275390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (599189546597709158514378195552527803804403743652798848441560455924889 : Int) * (84305273703517049843529 : Int) * (176135121061281285276454484514232016822126617868938255448368783369959468491299192759643707275390625 : Int) = (50514838726206153902657024611630823317354906150024544886445790708658855374130524758426693281 : Int) * 48348663307253966178254873447789393172784065020611607648062480236572265625 * 3643019455200842033655625 := rfl
  have hBridge15 : (q11EdgeS002G020082E2LogP3 * (q11EdgeS002G020082E2LogY ^ 2)) = N3.frac (50514838726206153902657024611630823317354906150024544886445790708658855374130524758426693281) (176135121061281285276454484514232016822126617868938255448368783369959468491299192759643707275390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (176135121061281285276454484514232016822126617868938255448368783369959468491299192759643707275390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (176135121061281285276454484514232016822126617868938255448368783369959468491299192759643707275390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (50514838726206153902657024611630823317354906150024544886445790708658855374130524758426693281 : Int) * 176135121061281285276454484514232016822126617868938255448368783369959468491299192759643707275390625 = (50514838726206153902657024611630823317354906150024544886445790708658855374130524758426693281 : Int) * 176135121061281285276454484514232016822126617868938255448368783369959468491299192759643707275390625 := rfl
  have hBridge19 : (q11EdgeS002G020082E2LogP3 * (q11EdgeS002G020082E2LogY ^ 2)) = q11EdgeS002G020082E2LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G020082E2LogY ^ 2) 3 q11EdgeS002G020082E2LogP3 q11EdgeS002G020082E2LogP4 q11EdgeS002G020082E2LogP3_exact hBridge19
theorem q11EdgeS002G020082E2LogP5_exact : (q11EdgeS002G020082E2LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G020082E2LogP5 := by
  have hBridge1 : q11EdgeS002G020082E2LogP5 = N3.frac (4258667304901832373025719640366309544233636212157449035754852111298785367529619098602814761296703271828157925628649) (641663672770403305401656180172922090028075390471782180137385676447489162989358491825498813687286845377497124576568603515625) := rfl
  have hBridge2 : q11EdgeS002G020082E2LogP4 = N3.frac (50514838726206153902657024611630823317354906150024544886445790708658855374130524758426693281) (176135121061281285276454484514232016822126617868938255448368783369959468491299192759643707275390625) := rfl
  have hBridge3 : q11EdgeS002G020082E2LogY = N3.frac (-290353704477) (1908669551075) := rfl
  have hInt4 : (1908669551075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1908669551075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3643019455200842033655625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-290353704477 : Int) * (-290353704477 : Int) * (3643019455200842033655625 : Int) = (84305273703517049843529 : Int) * 1908669551075 * 1908669551075 := rfl
  have hBridge8 : (q11EdgeS002G020082E2LogY * q11EdgeS002G020082E2LogY) = N3.frac (84305273703517049843529) (3643019455200842033655625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G020082E2LogY ^ 2) = (q11EdgeS002G020082E2LogY * q11EdgeS002G020082E2LogY) := pow_two q11EdgeS002G020082E2LogY
  have hBridge10 : (q11EdgeS002G020082E2LogY ^ 2) = N3.frac (84305273703517049843529) (3643019455200842033655625) := hBridge9.trans hBridge8
  have hInt11 : (176135121061281285276454484514232016822126617868938255448368783369959468491299192759643707275390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3643019455200842033655625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (641663672770403305401656180172922090028075390471782180137385676447489162989358491825498813687286845377497124576568603515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (50514838726206153902657024611630823317354906150024544886445790708658855374130524758426693281 : Int) * (84305273703517049843529 : Int) * (641663672770403305401656180172922090028075390471782180137385676447489162989358491825498813687286845377497124576568603515625 : Int) = (4258667304901832373025719640366309544233636212157449035754852111298785367529619098602814761296703271828157925628649 : Int) * 176135121061281285276454484514232016822126617868938255448368783369959468491299192759643707275390625 * 3643019455200842033655625 := rfl
  have hBridge15 : (q11EdgeS002G020082E2LogP4 * (q11EdgeS002G020082E2LogY ^ 2)) = N3.frac (4258667304901832373025719640366309544233636212157449035754852111298785367529619098602814761296703271828157925628649) (641663672770403305401656180172922090028075390471782180137385676447489162989358491825498813687286845377497124576568603515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (641663672770403305401656180172922090028075390471782180137385676447489162989358491825498813687286845377497124576568603515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (641663672770403305401656180172922090028075390471782180137385676447489162989358491825498813687286845377497124576568603515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4258667304901832373025719640366309544233636212157449035754852111298785367529619098602814761296703271828157925628649 : Int) * 641663672770403305401656180172922090028075390471782180137385676447489162989358491825498813687286845377497124576568603515625 = (4258667304901832373025719640366309544233636212157449035754852111298785367529619098602814761296703271828157925628649 : Int) * 641663672770403305401656180172922090028075390471782180137385676447489162989358491825498813687286845377497124576568603515625 := rfl
  have hBridge19 : (q11EdgeS002G020082E2LogP4 * (q11EdgeS002G020082E2LogY ^ 2)) = q11EdgeS002G020082E2LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G020082E2LogY ^ 2) 4 q11EdgeS002G020082E2LogP4 q11EdgeS002G020082E2LogP5 q11EdgeS002G020082E2LogP4_exact hBridge19
theorem q11EdgeS002G020082E2LogP6_exact : (q11EdgeS002G020082E2LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G020082E2LogP6 := by
  have hBridge1 : q11EdgeS002G020082E2LogP6 = N3.frac (359028112751968275017800849102802788406981908746955097997300957724780357431585559334295387649532735917895895014274263692339841184409662321) (2337593243598206026736685341137824614068444940933143844537089082206565257087266369050886842691151488058934420042498672701837126278936862945556640625) := rfl
  have hBridge2 : q11EdgeS002G020082E2LogP5 = N3.frac (4258667304901832373025719640366309544233636212157449035754852111298785367529619098602814761296703271828157925628649) (641663672770403305401656180172922090028075390471782180137385676447489162989358491825498813687286845377497124576568603515625) := rfl
  have hBridge3 : q11EdgeS002G020082E2LogY = N3.frac (-290353704477) (1908669551075) := rfl
  have hInt4 : (1908669551075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1908669551075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3643019455200842033655625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-290353704477 : Int) * (-290353704477 : Int) * (3643019455200842033655625 : Int) = (84305273703517049843529 : Int) * 1908669551075 * 1908669551075 := rfl
  have hBridge8 : (q11EdgeS002G020082E2LogY * q11EdgeS002G020082E2LogY) = N3.frac (84305273703517049843529) (3643019455200842033655625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G020082E2LogY ^ 2) = (q11EdgeS002G020082E2LogY * q11EdgeS002G020082E2LogY) := pow_two q11EdgeS002G020082E2LogY
  have hBridge10 : (q11EdgeS002G020082E2LogY ^ 2) = N3.frac (84305273703517049843529) (3643019455200842033655625) := hBridge9.trans hBridge8
  have hInt11 : (641663672770403305401656180172922090028075390471782180137385676447489162989358491825498813687286845377497124576568603515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3643019455200842033655625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2337593243598206026736685341137824614068444940933143844537089082206565257087266369050886842691151488058934420042498672701837126278936862945556640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4258667304901832373025719640366309544233636212157449035754852111298785367529619098602814761296703271828157925628649 : Int) * (84305273703517049843529 : Int) * (2337593243598206026736685341137824614068444940933143844537089082206565257087266369050886842691151488058934420042498672701837126278936862945556640625 : Int) = (359028112751968275017800849102802788406981908746955097997300957724780357431585559334295387649532735917895895014274263692339841184409662321 : Int) * 641663672770403305401656180172922090028075390471782180137385676447489162989358491825498813687286845377497124576568603515625 * 3643019455200842033655625 := rfl
  have hBridge15 : (q11EdgeS002G020082E2LogP5 * (q11EdgeS002G020082E2LogY ^ 2)) = N3.frac (359028112751968275017800849102802788406981908746955097997300957724780357431585559334295387649532735917895895014274263692339841184409662321) (2337593243598206026736685341137824614068444940933143844537089082206565257087266369050886842691151488058934420042498672701837126278936862945556640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2337593243598206026736685341137824614068444940933143844537089082206565257087266369050886842691151488058934420042498672701837126278936862945556640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2337593243598206026736685341137824614068444940933143844537089082206565257087266369050886842691151488058934420042498672701837126278936862945556640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (359028112751968275017800849102802788406981908746955097997300957724780357431585559334295387649532735917895895014274263692339841184409662321 : Int) * 2337593243598206026736685341137824614068444940933143844537089082206565257087266369050886842691151488058934420042498672701837126278936862945556640625 = (359028112751968275017800849102802788406981908746955097997300957724780357431585559334295387649532735917895895014274263692339841184409662321 : Int) * 2337593243598206026736685341137824614068444940933143844537089082206565257087266369050886842691151488058934420042498672701837126278936862945556640625 := rfl
  have hBridge19 : (q11EdgeS002G020082E2LogP5 * (q11EdgeS002G020082E2LogY ^ 2)) = q11EdgeS002G020082E2LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G020082E2LogY ^ 2) 5 q11EdgeS002G020082E2LogP5 q11EdgeS002G020082E2LogP6 q11EdgeS002G020082E2LogP5_exact hBridge19
def q11EdgeS002G020082E2LogPositive : QI := ⟨((-1861387028725 : Rat) / 1099511627776), ((-930693514309 : Rat) / 549755813888)⟩
theorem q11EdgeS002G020082E2LogPositive_exact : logPos q11EdgeS002G020082E2LogArgument q11EdgeS002G020082E2LogK = q11EdgeS002G020082E2LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G020082E2LogArgument q11EdgeS002G020082E2LogK q11EdgeS002G020082E2LogDown q11EdgeS002G020082E2LogUp q11EdgeS002G020082E2LogY q11EdgeS002G020082E2LogH0 q11EdgeS002G020082E2LogP6 q11EdgeS002G020082E2LogPositive
    q11EdgeS002G020082E2LogDown_exact q11EdgeS002G020082E2LogUp_exact q11EdgeS002G020082E2LogY_exact q11EdgeS002G020082E2LogH0_exact q11EdgeS002G020082E2LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G020082E2LogDown = N3.frac (809157923299) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G020082E2LogUp = N3.frac (202289480825) (274877906944) := rfl
  have hBridge6 : q11EdgeS002G020082E2LogY = N3.frac (-290353704477) (1908669551075) := rfl
  have hBridge7 : q11EdgeS002G020082E2LogH0 = N3.frac (7113515888817729727477696156045875251866127853419927475985374784340635855353662327299554085350374478358302051390448349535524) (7058300400474436359418217981902142990308829295189603981511242440922380792882943410080486950560155299152468370342254638671875) := rfl
  have hBridge8 : q11EdgeS002G020082E2LogP6 = N3.frac (359028112751968275017800849102802788406981908746955097997300957724780357431585559334295387649532735917895895014274263692339841184409662321) (2337593243598206026736685341137824614068444940933143844537089082206565257087266369050886842691151488058934420042498672701837126278936862945556640625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (809157923299 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 809157923298 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G020082E2LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1908669551075 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1908669551074 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-290353704477 : Int) * 1 < (0 : Int) * 1908669551075 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 290353704476 rfl
  have hBridge16 : q11EdgeS002G020082E2LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G020082E2LogY) = N3.frac (290353704477) (1908669551075) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-290353704477) (1908669551075))
  have hInt18 : (1908669551075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (7058300400474436359418217981902142990308829295189603981511242440922380792882943410080486950560155299152468370342254638671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (13471963056726035163144427463693655735893211286458350088398095709780807756872090153542952657543047334615624132399288005297183990478515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-290353704477 : Int) * (7113515888817729727477696156045875251866127853419927475985374784340635855353662327299554085350374478358302051390448349535524 : Int) * (13471963056726035163144427463693655735893211286458350088398095709780807756872090153542952657543047334615624132399288005297183990478515625 : Int) = (-2065435690174227086210116736301342939735145629518187996145030024506528590447627389700382776351700666290529465948925107021569935709340948 : Int) * 1908669551075 * 7058300400474436359418217981902142990308829295189603981511242440922380792882943410080486950560155299152468370342254638671875 := rfl
  have hBridge22 : (q11EdgeS002G020082E2LogY * q11EdgeS002G020082E2LogH0) = N3.frac (-2065435690174227086210116736301342939735145629518187996145030024506528590447627389700382776351700666290529465948925107021569935709340948) (13471963056726035163144427463693655735893211286458350088398095709780807756872090153542952657543047334615624132399288005297183990478515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (13471963056726035163144427463693655735893211286458350088398095709780807756872090153542952657543047334615624132399288005297183990478515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13471963056726035163144427463693655735893211286458350088398095709780807756872090153542952657543047334615624132399288005297183990478515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-2065435690174227086210116736301342939735145629518187996145030024506528590447627389700382776351700666290529465948925107021569935709340948 : Int) * (13471963056726035163144427463693655735893211286458350088398095709780807756872090153542952657543047334615624132399288005297183990478515625 : Int) = (-4130871380348454172420233472602685879470291259036375992290060049013057180895254779400765552703401332581058931897850214043139871418681896 : Int) * 1 * 13471963056726035163144427463693655735893211286458350088398095709780807756872090153542952657543047334615624132399288005297183990478515625 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G020082E2LogY * q11EdgeS002G020082E2LogH0)) = N3.frac (-4130871380348454172420233472602685879470291259036375992290060049013057180895254779400765552703401332581058931897850214043139871418681896) (13471963056726035163144427463693655735893211286458350088398095709780807756872090153542952657543047334615624132399288005297183990478515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1908669551075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2337593243598206026736685341137824614068444940933143844537089082206565257087266369050886842691151488058934420042498672701837126278936862945556640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4461693046854541014726868657303064935836103934734218553341005409722488679662444662715301463869944255588264582645381424047098825142586507426564395427703857421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (290353704477 : Int) * (359028112751968275017800849102802788406981908746955097997300957724780357431585559334295387649532735917895895014274263692339841184409662321 : Int) * (4461693046854541014726868657303064935836103934734218553341005409722488679662444662715301463869944255588264582645381424047098825142586507426564395427703857421875 : Int) = (104245142548920031724598009654834871417532386735798781897496896822849946201425024240490751836616583651842028036626007256752413095911196753254995911117 : Int) * 1908669551075 * 2337593243598206026736685341137824614068444940933143844537089082206565257087266369050886842691151488058934420042498672701837126278936862945556640625 := rfl
  have hBridge32 : ((-q11EdgeS002G020082E2LogY) * q11EdgeS002G020082E2LogP6) = N3.frac (104245142548920031724598009654834871417532386735798781897496896822849946201425024240490751836616583651842028036626007256752413095911196753254995911117) (4461693046854541014726868657303064935836103934734218553341005409722488679662444662715301463869944255588264582645381424047098825142586507426564395427703857421875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1908669551075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1908669551075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3643019455200842033655625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-290353704477 : Int) * (-290353704477 : Int) * (3643019455200842033655625 : Int) = (84305273703517049843529 : Int) * 1908669551075 * 1908669551075 := rfl
  have hBridge37 : (q11EdgeS002G020082E2LogY * q11EdgeS002G020082E2LogY) = N3.frac (84305273703517049843529) (3643019455200842033655625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G020082E2LogY ^ 2) = (q11EdgeS002G020082E2LogY * q11EdgeS002G020082E2LogY) := pow_two q11EdgeS002G020082E2LogY
  have hBridge39 : (q11EdgeS002G020082E2LogY ^ 2) = N3.frac (84305273703517049843529) (3643019455200842033655625) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3643019455200842033655625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3643019455200842033655625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3643019455200842033655625 - (84305273703517049843529 : Int) * 1) * (3643019455200842033655625 : Int) = (3558714181497324983812096 : Int) * 1 * 3643019455200842033655625 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G020082E2LogY ^ 2)) = N3.frac (3558714181497324983812096) (3643019455200842033655625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (4461693046854541014726868657303064935836103934734218553341005409722488679662444662715301463869944255588264582645381424047098825142586507426564395427703857421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3643019455200842033655625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4358442362052635688735468486350515106711843557124117324254013379690957516863850956133328021810917492105899300270105175471469758013956423680000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3558714181497324983812096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (104245142548920031724598009654834871417532386735798781897496896822849946201425024240490751836616583651842028036626007256752413095911196753254995911117 : Int) * 3643019455200842033655625 * (4358442362052635688735468486350515106711843557124117324254013379690957516863850956133328021810917492105899300270105175471469758013956423680000000000000000000000 : Int) = (104245142548920031724598009654834871417532386735798781897496896822849946201425024240490751836616583651842028036626007256752413095911196753254995911117 : Int) * 4461693046854541014726868657303064935836103934734218553341005409722488679662444662715301463869944255588264582645381424047098825142586507426564395427703857421875 * (3558714181497324983812096 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G020082E2LogY) * q11EdgeS002G020082E2LogP6) / ((1 : Rat) - (q11EdgeS002G020082E2LogY ^ 2))) = N3.frac (104245142548920031724598009654834871417532386735798781897496896822849946201425024240490751836616583651842028036626007256752413095911196753254995911117) (4358442362052635688735468486350515106711843557124117324254013379690957516863850956133328021810917492105899300270105175471469758013956423680000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4358442362052635688735468486350515106711843557124117324254013379690957516863850956133328021810917492105899300270105175471469758013956423680000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2179221181026317844367734243175257553355921778562058662127006689845478758431925478066664010905458746052949650135052587735734879006978211840000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (104245142548920031724598009654834871417532386735798781897496896822849946201425024240490751836616583651842028036626007256752413095911196753254995911117 : Int) * (2179221181026317844367734243175257553355921778562058662127006689845478758431925478066664010905458746052949650135052587735734879006978211840000000000000000000000 : Int) = (104245142548920031724598009654834871417532386735798781897496896822849946201425024240490751836616583651842028036626007256752413095911196753254995911117 : Int) * 1 * 4358442362052635688735468486350515106711843557124117324254013379690957516863850956133328021810917492105899300270105175471469758013956423680000000000000000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G020082E2LogY) * q11EdgeS002G020082E2LogP6) / ((1 : Rat) - (q11EdgeS002G020082E2LogY ^ 2)))) = N3.frac (104245142548920031724598009654834871417532386735798781897496896822849946201425024240490751836616583651842028036626007256752413095911196753254995911117) (2179221181026317844367734243175257553355921778562058662127006689845478758431925478066664010905458746052949650135052587735734879006978211840000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (-2 : Rat) = N3.frac (-2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-2 : Int)
  have hBridge61 : (q11EdgeS002G020082E2LogK : Rat) = (-2 : Rat) := by simp only [q11EdgeS002G020082E2LogK, Int.cast_ofNat, Int.cast_neg]
  have hBridge62 : (q11EdgeS002G020082E2LogK : Rat) = N3.frac (-2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (-2 : Int) * 1 < (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hBridge66 : (q11EdgeS002G020082E2LogK : Rat) < (0 : Rat) := by simpa only [hBridge62, hBridge1] using N3.lt hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((202289480825 : Int) * 1099511627776 - (809157923299 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS002G020082E2LogUp - q11EdgeS002G020082E2LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (809157923299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (809157923299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (809157923299 : Int) = (1 : Int) * 1099511627776 * (809157923299 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G020082E2LogUp - q11EdgeS002G020082E2LogDown) / q11EdgeS002G020082E2LogDown) = N3.frac (1) (809157923299) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (13471963056726035163144427463693655735893211286458350088398095709780807756872090153542952657543047334615624132399288005297183990478515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2179221181026317844367734243175257553355921778562058662127006689845478758431925478066664010905458746052949650135052587735734879006978211840000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (435844236205263568873546848635051510671184355712411732425401337969095751686385095613332802181091749210589930027010517547146975801395642368000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-4130871380348454172420233472602685879470291259036375992290060049013057180895254779400765552703401332581058931897850214043139871418681896 : Int) * 2179221181026317844367734243175257553355921778562058662127006689845478758431925478066664010905458746052949650135052587735734879006978211840000000000000000000000 - (104245142548920031724598009654834871417532386735798781897496896822849946201425024240490751836616583651842028036626007256752413095911196753254995911117 : Int) * 13471963056726035163144427463693655735893211286458350088398095709780807756872090153542952657543047334615624132399288005297183990478515625) * (435844236205263568873546848635051510671184355712411732425401337969095751686385095613332802181091749210589930027010517547146975801395642368000000000000000000000 : Int) = (-133641732413462429665985366164489448641724482598613287165252513641408367424524642821117725275228736851032048793985375499516577414789094590697358012744032464169 : Int) * 13471963056726035163144427463693655735893211286458350088398095709780807756872090153542952657543047334615624132399288005297183990478515625 * 2179221181026317844367734243175257553355921778562058662127006689845478758431925478066664010905458746052949650135052587735734879006978211840000000000000000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G020082E2LogY * q11EdgeS002G020082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS002G020082E2LogY) * q11EdgeS002G020082E2LogP6) / ((1 : Rat) - (q11EdgeS002G020082E2LogY ^ 2))))) = N3.frac (-133641732413462429665985366164489448641724482598613287165252513641408367424524642821117725275228736851032048793985375499516577414789094590697358012744032464169) (435844236205263568873546848635051510671184355712411732425401337969095751686385095613332802181091749210589930027010517547146975801395642368000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (-2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (-346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G020082E2LogK : Rat) * L2.hi) = N3.frac (-346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (435844236205263568873546848635051510671184355712411732425401337969095751686385095613332802181091749210589930027010517547146975801395642368000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (435844236205263568873546848635051510671184355712411732425401337969095751686385095613332802181091749210589930027010517547146975801395642368000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-133641732413462429665985366164489448641724482598613287165252513641408367424524642821117725275228736851032048793985375499516577414789094590697358012744032464169 : Int) * 250000000000000000000 + (-346573590279972654709 : Int) * 435844236205263568873546848635051510671184355712411732425401337969095751686385095613332802181091749210589930027010517547146975801395642368000000000000000000000) * (435844236205263568873546848635051510671184355712411732425401337969095751686385095613332802181091749210589930027010517547146975801395642368000000000000000000000 : Int) = (-737850139391424988908871290089317343942812627649252759656230235876329213871193814457346125064094228231208130624765974858386210750275417270503685456717292907817 : Int) * 435844236205263568873546848635051510671184355712411732425401337969095751686385095613332802181091749210589930027010517547146975801395642368000000000000000000000 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G020082E2LogY * q11EdgeS002G020082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS002G020082E2LogY) * q11EdgeS002G020082E2LogP6) / ((1 : Rat) - (q11EdgeS002G020082E2LogY ^ 2))))) + ((q11EdgeS002G020082E2LogK : Rat) * L2.hi)) = N3.frac (-737850139391424988908871290089317343942812627649252759656230235876329213871193814457346125064094228231208130624765974858386210750275417270503685456717292907817) (435844236205263568873546848635051510671184355712411732425401337969095751686385095613332802181091749210589930027010517547146975801395642368000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (13471963056726035163144427463693655735893211286458350088398095709780807756872090153542952657543047334615624132399288005297183990478515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2179221181026317844367734243175257553355921778562058662127006689845478758431925478066664010905458746052949650135052587735734879006978211840000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (2179221181026317844367734243175257553355921778562058662127006689845478758431925478066664010905458746052949650135052587735734879006978211840000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-4130871380348454172420233472602685879470291259036375992290060049013057180895254779400765552703401332581058931897850214043139871418681896 : Int) * 2179221181026317844367734243175257553355921778562058662127006689845478758431925478066664010905458746052949650135052587735734879006978211840000000000000000000000 + (104245142548920031724598009654834871417532386735798781897496896822849946201425024240490751836616583651842028036626007256752413095911196753254995911117 : Int) * 13471963056726035163144427463693655735893211286458350088398095709780807756872090153542952657543047334615624132399288005297183990478515625) * (2179221181026317844367734243175257553355921778562058662127006689845478758431925478066664010905458746052949650135052587735734879006978211840000000000000000000000 : Int) = (-668208661858821863232086767373251223898952670158001662354665004412048043476923321702738577895162180581927076666242821424330872560440646761664396557210170498611 : Int) * 13471963056726035163144427463693655735893211286458350088398095709780807756872090153542952657543047334615624132399288005297183990478515625 * 2179221181026317844367734243175257553355921778562058662127006689845478758431925478066664010905458746052949650135052587735734879006978211840000000000000000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G020082E2LogY * q11EdgeS002G020082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS002G020082E2LogY) * q11EdgeS002G020082E2LogP6) / ((1 : Rat) - (q11EdgeS002G020082E2LogY ^ 2))))) = N3.frac (-668208661858821863232086767373251223898952670158001662354665004412048043476923321702738577895162180581927076666242821424330872560440646761664396557210170498611) (2179221181026317844367734243175257553355921778562058662127006689845478758431925478066664010905458746052949650135052587735734879006978211840000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (2179221181026317844367734243175257553355921778562058662127006689845478758431925478066664010905458746052949650135052587735734879006978211840000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (809157923299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (2179221181026317844367734243175257553355921778562058662127006689845478758431925478066664010905458746052949650135052587735734879006978211840000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-668208661858821863232086767373251223898952670158001662354665004412048043476923321702738577895162180581927076666242821424330872560440646761664396557210170498611 : Int) * 809157923299 + (1 : Int) * 2179221181026317844367734243175257553355921778562058662127006689845478758431925478066664010905458746052949650135052587735734879006978211840000000000000000000000) * (2179221181026317844367734243175257553355921778562058662127006689845478758431925478066664010905458746052949650135052587735734879006978211840000000000000000000000 : Int) = (-668208661856128666863025134728249852414736420965351461647231965224462250075803369335298112605172101736467356473574704507767867306788330601664396557210170498611 : Int) * 2179221181026317844367734243175257553355921778562058662127006689845478758431925478066664010905458746052949650135052587735734879006978211840000000000000000000000 * 809157923299 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G020082E2LogY * q11EdgeS002G020082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS002G020082E2LogY) * q11EdgeS002G020082E2LogP6) / ((1 : Rat) - (q11EdgeS002G020082E2LogY ^ 2))))) + ((q11EdgeS002G020082E2LogUp - q11EdgeS002G020082E2LogDown) / q11EdgeS002G020082E2LogDown)) = N3.frac (-668208661856128666863025134728249852414736420965351461647231965224462250075803369335298112605172101736467356473574704507767867306788330601664396557210170498611) (2179221181026317844367734243175257553355921778562058662127006689845478758431925478066664010905458746052949650135052587735734879006978211840000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (-2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (-693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G020082E2LogK : Rat) * L2.lo) = N3.frac (-693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (2179221181026317844367734243175257553355921778562058662127006689845478758431925478066664010905458746052949650135052587735734879006978211840000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (2179221181026317844367734243175257553355921778562058662127006689845478758431925478066664010905458746052949650135052587735734879006978211840000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-668208661856128666863025134728249852414736420965351461647231965224462250075803369335298112605172101736467356473574704507767867306788330601664396557210170498611 : Int) * 500000000000000000000 + (-693147180559945309417 : Int) * 2179221181026317844367734243175257553355921778562058662127006689845478758431925478066664010905458746052949650135052587735734879006978211840000000000000000000000) * (2179221181026317844367734243175257553355921778562058662127006689845478758431925478066664010905458746052949650135052587735734879006978211840000000000000000000000 : Int) = (-3689250696745941463073096311990336693231441677732198308995408732841942364984895214136749154032635707681214437605666783810010134683949838825224564019062516293171 : Int) * 2179221181026317844367734243175257553355921778562058662127006689845478758431925478066664010905458746052949650135052587735734879006978211840000000000000000000000 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G020082E2LogY * q11EdgeS002G020082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS002G020082E2LogY) * q11EdgeS002G020082E2LogP6) / ((1 : Rat) - (q11EdgeS002G020082E2LogY ^ 2))))) + ((q11EdgeS002G020082E2LogUp - q11EdgeS002G020082E2LogDown) / q11EdgeS002G020082E2LogDown)) + ((q11EdgeS002G020082E2LogK : Rat) * L2.lo)) = N3.frac (-3689250696745941463073096311990336693231441677732198308995408732841942364984895214136749154032635707681214437605666783810010134683949838825224564019062516293171) (2179221181026317844367734243175257553355921778562058662127006689845478758431925478066664010905458746052949650135052587735734879006978211840000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (435844236205263568873546848635051510671184355712411732425401337969095751686385095613332802181091749210589930027010517547146975801395642368000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (-1861387028725 : Int) * 435844236205263568873546848635051510671184355712411732425401337969095751686385095613332802181091749210589930027010517547146975801395642368000000000000000000000 ≤ (-737850139391424988908871290089317343942812627649252759656230235876329213871193814457346125064094228231208130624765974858386210750275417270503685456717292907817 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18436099624945539907444068367712273831869063465725369723499335362011829447416056172253226170749171100293375804670721321396172125112912877671281477950015275008 rfl
  have hInt115 : (-737850139391424988908871290089317343942812627649252759656230235876329213871193814457346125064094228231208130624765974858386210750275417270503685456717292907817 : Int) * 1099511627776 < ((-1861387028725 : Int)+1) * 435844236205263568873546848635051510671184355712411732425401337969095751686385095613332802181091749210589930027010517547146975801395642368000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 417408136580318028966102780267339236839315292246686362701902002607083922238969039441079576010342578110296554222339796225750803676282729490328718522049984724991 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G020082E2LogY * q11EdgeS002G020082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS002G020082E2LogY) * q11EdgeS002G020082E2LogP6) / ((1 : Rat) - (q11EdgeS002G020082E2LogY ^ 2))))) + ((q11EdgeS002G020082E2LogK : Rat) * L2.hi))) = N3.frac (-1861387028725) 1099511627776 := root129_rdn_cert (-1861387028725 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (2179221181026317844367734243175257553355921778562058662127006689845478758431925478066664010905458746052949650135052587735734879006978211840000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((-1861387028618 : Int)-1) * 2179221181026317844367734243175257553355921778562058662127006689845478758431925478066664010905458746052949650135052587735734879006978211840000000000000000000000 < (-3689250696745941463073096311990336693231441677732198308995408732841942364984895214136749154032635707681214437605666783810010134683949838825224564019062516293171 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1293428781203006392531992944011490538882292657782973646721066158965814857059631045722225462391850916982094873927421329751972515076020695620652016989032157282303 rfl
  have hInt119 : (-3689250696745941463073096311990336693231441677732198308995408732841942364984895214136749154032635707681214437605666783810010134683949838825224564019062516293171 : Int) * 1099511627776 ≤ (-1861387028618 : Int) * 2179221181026317844367734243175257553355921778562058662127006689845478758431925478066664010905458746052949650135052587735734879006978211840000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 885792399823311451835741299163767014473629120779085015405940530879663901372294432344438548513607829070854776207631257983762363930957516219347983010967842717696 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G020082E2LogY * q11EdgeS002G020082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS002G020082E2LogY) * q11EdgeS002G020082E2LogP6) / ((1 : Rat) - (q11EdgeS002G020082E2LogY ^ 2))))) + ((q11EdgeS002G020082E2LogUp - q11EdgeS002G020082E2LogDown) / q11EdgeS002G020082E2LogDown)) + ((q11EdgeS002G020082E2LogK : Rat) * L2.lo))) = N3.frac (-1861387028618) 1099511627776 := root129_rup_cert (-1861387028618 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G020082E2LogPositive.lo = N3.frac (-1861387028725) (1099511627776) := rfl
  have hBridge122 : q11EdgeS002G020082E2LogPositive.hi = N3.frac (-930693514309) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (-1861387028725 : Int) * 1099511627776 = (-1861387028725 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G020082E2LogY * q11EdgeS002G020082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS002G020082E2LogY) * q11EdgeS002G020082E2LogP6) / ((1 : Rat) - (q11EdgeS002G020082E2LogY ^ 2))))) + ((q11EdgeS002G020082E2LogK : Rat) * L2.hi))) = q11EdgeS002G020082E2LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (-1861387028618 : Int) * 549755813888 = (-930693514309 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G020082E2LogY * q11EdgeS002G020082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS002G020082E2LogY) * q11EdgeS002G020082E2LogP6) / ((1 : Rat) - (q11EdgeS002G020082E2LogY ^ 2))))) + ((q11EdgeS002G020082E2LogUp - q11EdgeS002G020082E2LogDown) / q11EdgeS002G020082E2LogDown)) + ((q11EdgeS002G020082E2LogK : Rat) * L2.lo))) = q11EdgeS002G020082E2LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge66), abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G020082E2LogValue : QI := ⟨((-1861387028725 : Rat) / 1099511627776), ((-930693514309 : Rat) / 549755813888)⟩
theorem q11EdgeS002G020082E2LogValue_exact : logI q11EdgeS002G020082E2LogArgument = q11EdgeS002G020082E2LogValue := by
  refine q11LogI082_exact q11EdgeS002G020082E2LogArgument q11EdgeS002G020082E2LogK q11EdgeS002G020082E2LogPositive q11EdgeS002G020082E2LogValue q11EdgeS002G020082E2LogK_exact q11EdgeS002G020082E2LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G020082E2LogArgument = N3.frac (290910587959453612045637549853951848501921) (1581197266413077471910230259690948025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1581197266413077471910230259690948025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1581197266413077471910230259690948024999999 rfl
  have hInt7 : (0 : Int) * 1581197266413077471910230259690948025000000 < (290910587959453612045637549853951848501921 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 290910587959453612045637549853951848501920 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G020082E2LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G020082E2LogPositive.lo = N3.frac (-1861387028725) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G020082E2LogPositive.hi = N3.frac (-930693514309) (549755813888) := rfl
  have hBridge11 : q11EdgeS002G020082E2LogValue.lo = N3.frac (-1861387028725) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G020082E2LogValue.hi = N3.frac (-930693514309) (549755813888) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (-1861387028725 : Int) * 1099511627776 = (-1861387028725 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G020082E2LogPositive.lo = q11EdgeS002G020082E2LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (-930693514309 : Int) * 549755813888 = (-930693514309 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS002G020082E2LogPositive.hi = q11EdgeS002G020082E2LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G020082E2AtanMagnitude : Rat := ((491966677155608958161 : Rat) / 221086807675000000000)
def q11EdgeS002G020082E2AtanReduced : Rat := ((221086807675000000000 : Rat) / 491966677155608958161)
def q11EdgeS002G020082E2AtanRatio : Rat := ((-49793061805608958161 : Rat) / 1205020161986217916322)
def q11EdgeS002G020082E2AtanDown : Rat := ((-45433306567 : Rat) / 1099511627776)
def q11EdgeS002G020082E2AtanUp : Rat := ((-22716653283 : Rat) / 549755813888)
def q11EdgeS002G020082E2AtanIndex : Nat := 2
theorem q11EdgeS002G020082E2AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G020082E2AtanArgument = q11EdgeS002G020082E2AtanMagnitude := by
  have hBridge1 : q11EdgeS002G020082E2AtanArgument = N3.frac (491966677155608958161) (221086807675000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (221086807675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 221086807674999999999 rfl
  have hInt5 : (0 : Int) * 221086807675000000000 ≤ (491966677155608958161 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 491966677155608958161 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G020082E2AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G020082E2AtanMagnitude = N3.frac (491966677155608958161) (221086807675000000000) := rfl
  have hInt8 : (221086807675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (221086807675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (491966677155608958161 : Int) * 221086807675000000000 = (491966677155608958161 : Int) * 221086807675000000000 := rfl
  have hBridge11 : q11EdgeS002G020082E2AtanArgument = q11EdgeS002G020082E2AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G020082E2AtanReduced_exact : q11AtanPArg082 q11EdgeS002G020082E2AtanMagnitude = q11EdgeS002G020082E2AtanReduced := by
  have hBridge1 : q11EdgeS002G020082E2AtanMagnitude = N3.frac (491966677155608958161) (221086807675000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (221086807675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 221086807674999999999 rfl
  have hInt5 : (1 : Int) * 221086807675000000000 < (491966677155608958161 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 270879869480608958160 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G020082E2AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (221086807675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (491966677155608958161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (491966677155608958161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 221086807675000000000 * (491966677155608958161 : Int) = (221086807675000000000 : Int) * 1 * (491966677155608958161 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G020082E2AtanMagnitude) = N3.frac (221086807675000000000) (491966677155608958161) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G020082E2AtanReduced = N3.frac (221086807675000000000) (491966677155608958161) := rfl
  have hInt14 : (491966677155608958161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (491966677155608958161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (221086807675000000000 : Int) * 491966677155608958161 = (221086807675000000000 : Int) * 491966677155608958161 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G020082E2AtanMagnitude) = q11EdgeS002G020082E2AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G020082E2AtanIndex_exact : atIdx q11EdgeS002G020082E2AtanReduced = q11EdgeS002G020082E2AtanIndex := by
  have hBridge1 : q11EdgeS002G020082E2AtanReduced = N3.frac (221086807675000000000) (491966677155608958161) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (491966677155608958161 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 491966677155608958160 rfl
  have hInt12 : (1 : Int) * 491966677155608958161 ≤ (221086807675000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1276727784244391041839 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS002G020082E2AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (491966677155608958161 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 491966677155608958160 rfl
  have hInt24 : (3 : Int) * 491966677155608958161 ≤ (221086807675000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 292794429933173125517 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS002G020082E2AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (491966677155608958161 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 491966677155608958160 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (221086807675000000000 : Int) * 8 < (5 : Int) * 491966677155608958161 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 691138924378044790804 rfl
  have hBridge37 : q11EdgeS002G020082E2AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS002G020082E2AtanIndex]
theorem q11EdgeS002G020082E2AtanRatio_exact : (q11EdgeS002G020082E2AtanReduced - (q11EdgeS002G020082E2AtanIndex : Rat) / 4) / (1 + q11EdgeS002G020082E2AtanReduced * ((q11EdgeS002G020082E2AtanIndex : Rat) / 4)) = q11EdgeS002G020082E2AtanRatio := by
  have hBridge1 : q11EdgeS002G020082E2AtanReduced = N3.frac (221086807675000000000) (491966677155608958161) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS002G020082E2AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS002G020082E2AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS002G020082E2AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G020082E2AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (491966677155608958161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (983933354311217916322 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((221086807675000000000 : Int) * 2 - (1 : Int) * 491966677155608958161) * (983933354311217916322 : Int) = (-49793061805608958161 : Int) * 491966677155608958161 * 2 := rfl
  have hBridge16 : (q11EdgeS002G020082E2AtanReduced - ((q11EdgeS002G020082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (-49793061805608958161) (983933354311217916322) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (491966677155608958161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (491966677155608958161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (221086807675000000000 : Int) * (1 : Int) * (491966677155608958161 : Int) = (110543403837500000000 : Int) * 491966677155608958161 * 2 := rfl
  have hBridge22 : (q11EdgeS002G020082E2AtanReduced * ((q11EdgeS002G020082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (110543403837500000000) (491966677155608958161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (491966677155608958161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (491966677155608958161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 491966677155608958161 + (110543403837500000000 : Int) * 1) * (491966677155608958161 : Int) = (602510080993108958161 : Int) * 1 * 491966677155608958161 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G020082E2AtanReduced * ((q11EdgeS002G020082E2AtanIndex : Rat) / (4 : Rat)))) = N3.frac (602510080993108958161) (491966677155608958161) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (983933354311217916322 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (491966677155608958161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1205020161986217916322 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (602510080993108958161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-49793061805608958161 : Int) * 491966677155608958161 * (1205020161986217916322 : Int) = (-49793061805608958161 : Int) * 983933354311217916322 * (602510080993108958161 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G020082E2AtanReduced - ((q11EdgeS002G020082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G020082E2AtanReduced * ((q11EdgeS002G020082E2AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-49793061805608958161) (1205020161986217916322) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G020082E2AtanRatio = N3.frac (-49793061805608958161) (1205020161986217916322) := rfl
  have hInt35 : (1205020161986217916322 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1205020161986217916322 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-49793061805608958161 : Int) * 1205020161986217916322 = (-49793061805608958161 : Int) * 1205020161986217916322 := rfl
  have hBridge38 : ((q11EdgeS002G020082E2AtanReduced - ((q11EdgeS002G020082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G020082E2AtanReduced * ((q11EdgeS002G020082E2AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G020082E2AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G020082E2AtanDown_exact : rdn q11EdgeS002G020082E2AtanRatio = q11EdgeS002G020082E2AtanDown := by
  have hBridge1 : q11EdgeS002G020082E2AtanRatio = N3.frac (-49793061805608958161) (1205020161986217916322) := rfl
  have hInt2 : 0 < (1205020161986217916322 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-45433306567 : Int) * 1205020161986217916322 ≤ (-49793061805608958161 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1099758946596789606638 rfl
  have hInt4 : (-49793061805608958161 : Int) * 1099511627776 < ((-45433306567 : Int)+1) * 1205020161986217916322 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 105261215389428309683 rfl
  have hBridge5 : (rdn q11EdgeS002G020082E2AtanRatio) = N3.frac (-45433306567) 1099511627776 := root129_rdn_cert (-45433306567 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G020082E2AtanDown = N3.frac (-45433306567) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-45433306567 : Int) * 1099511627776 = (-45433306567 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G020082E2AtanRatio) = q11EdgeS002G020082E2AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G020082E2AtanUp_exact : rup q11EdgeS002G020082E2AtanRatio = q11EdgeS002G020082E2AtanUp := by
  have hBridge1 : q11EdgeS002G020082E2AtanRatio = N3.frac (-49793061805608958161) (1205020161986217916322) := rfl
  have hInt2 : 0 < (1205020161986217916322 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-45433306566 : Int)-1) * 1205020161986217916322 < (-49793061805608958161 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099758946596789606637 rfl
  have hInt4 : (-49793061805608958161 : Int) * 1099511627776 ≤ (-45433306566 : Int) * 1205020161986217916322 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 105261215389428309684 rfl
  have hBridge5 : (rup q11EdgeS002G020082E2AtanRatio) = N3.frac (-45433306566) 1099511627776 := root129_rup_cert (-45433306566 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G020082E2AtanUp = N3.frac (-22716653283) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-45433306566 : Int) * 549755813888 = (-22716653283 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G020082E2AtanRatio) = q11EdgeS002G020082E2AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G020082E2AtanH0 : Rat := ((812946232622487790050685273283751784475737686136087324928062874513806431712568028022254168332522906819116314349073204273663 : Rat) / (315 * 2 ^ 400))
def q11EdgeS002G020082E2AtanH1 : Rat := ((224049151337967892747769026063293692152069473407343583340200489833404192019283967135460064133043793 : Rat) / (315 * 2 ^ 320))
def q11EdgeS002G020082E2AtanH2 : Rat := ((111175788654645692572158543111474479032968300253435818274695363944354469983 : Rat) / (315 * 2 ^ 240))
def q11EdgeS002G020082E2AtanH3 : Rat := ((13136071010366478972606163662132476524121525484029 : Rat) / (63 * 2 ^ 160))
def q11EdgeS002G020082E2AtanH4 : Rat := ((1207236940695492897621685 : Rat) / (9 * 2 ^ 80))
def q11EdgeS002G020082E2AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G020082E2AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G020082E2AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G020082E2AtanP1 : Rat := ((2064185345611005325489 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G020082E2AtanP2 : Rat := ((4260861141035225502556025025185918833089121 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G020082E2AtanP3 : Rat := ((8795207127008299459488066791045787227593816406482898439949905169 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G020082E2AtanP4 : Rat := ((18154937663184003831027567246506780238161638414580760668594748475003270433639528552641 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G020082E2AtanP5 : Rat := ((37475156274825730342557207914116519893532574514229985309560125141854793208395969482716023564347923275566449 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G020082E2AtanP6 : Rat := ((77355668406977585059479454505143649276798711587813843952650536950454182944491051384760412579584262644298857396518582212092918561 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G020082E2AtanH6_exact : hsum (-q11EdgeS002G020082E2AtanDown ^ 2) 6 0 = q11EdgeS002G020082E2AtanH6 := by
  have hBridge1 : q11EdgeS002G020082E2AtanDown = N3.frac (-45433306567) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-45433306567 : Int) * (-45433306567 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2064185345611005325489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G020082E2AtanDown * q11EdgeS002G020082E2AtanDown) = N3.frac (2064185345611005325489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082E2AtanDown ^ 2) = (q11EdgeS002G020082E2AtanDown * q11EdgeS002G020082E2AtanDown) := pow_two q11EdgeS002G020082E2AtanDown
  have hBridge8 : (q11EdgeS002G020082E2AtanDown ^ 2) = N3.frac (2064185345611005325489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G020082E2AtanDown ^ 2)) = N3.frac (-2064185345611005325489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2064185345611005325489) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G020082E2AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G020082E2AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G020082E2AtanH5_exact : hsum (-q11EdgeS002G020082E2AtanDown ^ 2) 5 1 = q11EdgeS002G020082E2AtanH5 := by
  have hBridge1 : q11EdgeS002G020082E2AtanDown = N3.frac (-45433306567) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-45433306567 : Int) * (-45433306567 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2064185345611005325489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G020082E2AtanDown * q11EdgeS002G020082E2AtanDown) = N3.frac (2064185345611005325489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082E2AtanDown ^ 2) = (q11EdgeS002G020082E2AtanDown * q11EdgeS002G020082E2AtanDown) := pow_two q11EdgeS002G020082E2AtanDown
  have hBridge8 : (q11EdgeS002G020082E2AtanDown ^ 2) = N3.frac (2064185345611005325489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G020082E2AtanDown ^ 2)) = N3.frac (-2064185345611005325489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2064185345611005325489) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G020082E2AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G020082E2AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-2064185345611005325489 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G020082E2AtanDown ^ 2)) * q11EdgeS002G020082E2AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G020082E2AtanDown ^ 2)) * q11EdgeS002G020082E2AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G020082E2AtanDown ^ 2)) * q11EdgeS002G020082E2AtanH6)) = q11EdgeS002G020082E2AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G020082E2AtanDown ^ 2) 5 0 q11EdgeS002G020082E2AtanH6 q11EdgeS002G020082E2AtanH5 q11EdgeS002G020082E2AtanH6_exact hBridge33
private theorem root158SharedFracBridge_a9d2473125dbd301 : q11EdgeS002G020082E2AtanH4 = N3.frac (1207236940695492897621685) (((9 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G020082E2AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G020082E2AtanH4_exact : hsum (-q11EdgeS002G020082E2AtanDown ^ 2) 4 2 = q11EdgeS002G020082E2AtanH4 := by
  have hBridge1 : q11EdgeS002G020082E2AtanDown = N3.frac (-45433306567) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-45433306567 : Int) * (-45433306567 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2064185345611005325489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G020082E2AtanDown * q11EdgeS002G020082E2AtanDown) = N3.frac (2064185345611005325489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082E2AtanDown ^ 2) = (q11EdgeS002G020082E2AtanDown * q11EdgeS002G020082E2AtanDown) := pow_two q11EdgeS002G020082E2AtanDown
  have hBridge8 : (q11EdgeS002G020082E2AtanDown ^ 2) = N3.frac (2064185345611005325489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G020082E2AtanDown ^ 2)) = N3.frac (-2064185345611005325489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2064185345611005325489) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G020082E2AtanH4 = N3.frac (1207236940695492897621685) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a9d2473125dbd301
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G020082E2AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-2064185345611005325489 : Int) * (1 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (-187653213237364120499 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G020082E2AtanDown ^ 2)) * q11EdgeS002G020082E2AtanH5) = N3.frac (-187653213237364120499) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 80 : Nat) : Int) + (-187653213237364120499 : Int) * 9) * (((9 * 2 ^ 80 : Nat) : Int) : Int) = (1207236940695492897621685 : Int) * 9 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G020082E2AtanDown ^ 2)) * q11EdgeS002G020082E2AtanH5)) = N3.frac (1207236940695492897621685) (((9 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (1207236940695492897621685 : Int) * ((9 * 2 ^ 80 : Nat) : Int) = (1207236940695492897621685 : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G020082E2AtanDown ^ 2)) * q11EdgeS002G020082E2AtanH5)) = q11EdgeS002G020082E2AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G020082E2AtanDown ^ 2) 4 1 q11EdgeS002G020082E2AtanH5 q11EdgeS002G020082E2AtanH4 q11EdgeS002G020082E2AtanH5_exact hBridge33
private theorem root158SharedFracBridge_09b7f8b3a000417a : q11EdgeS002G020082E2AtanH3 = N3.frac (13136071010366478972606163662132476524121525484029) (((63 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G020082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G020082E2AtanH3_exact : hsum (-q11EdgeS002G020082E2AtanDown ^ 2) 3 3 = q11EdgeS002G020082E2AtanH3 := by
  have hBridge1 : q11EdgeS002G020082E2AtanDown = N3.frac (-45433306567) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-45433306567 : Int) * (-45433306567 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2064185345611005325489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G020082E2AtanDown * q11EdgeS002G020082E2AtanDown) = N3.frac (2064185345611005325489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082E2AtanDown ^ 2) = (q11EdgeS002G020082E2AtanDown * q11EdgeS002G020082E2AtanDown) := pow_two q11EdgeS002G020082E2AtanDown
  have hBridge8 : (q11EdgeS002G020082E2AtanDown ^ 2) = N3.frac (2064185345611005325489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G020082E2AtanDown ^ 2)) = N3.frac (-2064185345611005325489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2064185345611005325489) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G020082E2AtanH3 = N3.frac (13136071010366478972606163662132476524121525484029) (((63 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_09b7f8b3a000417a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G020082E2AtanH4 = N3.frac (1207236940695492897621685) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a9d2473125dbd301
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-2064185345611005325489 : Int) * (1207236940695492897621685 : Int) * (((9 * 2 ^ 160 : Nat) : Int) : Int) = (-2491960801663898746714261759152950397409628965 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G020082E2AtanDown ^ 2)) * q11EdgeS002G020082E2AtanH4) = N3.frac (-2491960801663898746714261759152950397409628965) (((9 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((9 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 160 : Nat) : Int) + (-2491960801663898746714261759152950397409628965 : Int) * 7) * (((63 * 2 ^ 160 : Nat) : Int) : Int) = (13136071010366478972606163662132476524121525484029 : Int) * 7 * ((9 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G020082E2AtanDown ^ 2)) * q11EdgeS002G020082E2AtanH4)) = N3.frac (13136071010366478972606163662132476524121525484029) (((63 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (13136071010366478972606163662132476524121525484029 : Int) * ((63 * 2 ^ 160 : Nat) : Int) = (13136071010366478972606163662132476524121525484029 : Int) * ((63 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G020082E2AtanDown ^ 2)) * q11EdgeS002G020082E2AtanH4)) = q11EdgeS002G020082E2AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G020082E2AtanDown ^ 2) 3 2 q11EdgeS002G020082E2AtanH4 q11EdgeS002G020082E2AtanH3 q11EdgeS002G020082E2AtanH4_exact hBridge33
private theorem root158SharedFracBridge_55c8856f63680865 : q11EdgeS002G020082E2AtanH2 = N3.frac (111175788654645692572158543111474479032968300253435818274695363944354469983) (((315 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G020082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G020082E2AtanH2_exact : hsum (-q11EdgeS002G020082E2AtanDown ^ 2) 2 4 = q11EdgeS002G020082E2AtanH2 := by
  have hBridge1 : q11EdgeS002G020082E2AtanDown = N3.frac (-45433306567) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-45433306567 : Int) * (-45433306567 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2064185345611005325489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G020082E2AtanDown * q11EdgeS002G020082E2AtanDown) = N3.frac (2064185345611005325489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082E2AtanDown ^ 2) = (q11EdgeS002G020082E2AtanDown * q11EdgeS002G020082E2AtanDown) := pow_two q11EdgeS002G020082E2AtanDown
  have hBridge8 : (q11EdgeS002G020082E2AtanDown ^ 2) = N3.frac (2064185345611005325489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G020082E2AtanDown ^ 2)) = N3.frac (-2064185345611005325489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2064185345611005325489) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G020082E2AtanH2 = N3.frac (111175788654645692572158543111474479032968300253435818274695363944354469983) (((315 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_55c8856f63680865
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G020082E2AtanH3 = N3.frac (13136071010366478972606163662132476524121525484029) (((63 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_09b7f8b3a000417a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-2064185345611005325489 : Int) * (13136071010366478972606163662132476524121525484029 : Int) * (((63 * 2 ^ 240 : Nat) : Int) : Int) = (-27115285278504038317839887065877492832637049945635217393165347416115181 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((63 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G020082E2AtanDown ^ 2)) * q11EdgeS002G020082E2AtanH3) = N3.frac (-27115285278504038317839887065877492832637049945635217393165347416115181) (((63 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 240 : Nat) : Int) + (-27115285278504038317839887065877492832637049945635217393165347416115181 : Int) * 5) * (((315 * 2 ^ 240 : Nat) : Int) : Int) = (111175788654645692572158543111474479032968300253435818274695363944354469983 : Int) * 5 * ((63 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G020082E2AtanDown ^ 2)) * q11EdgeS002G020082E2AtanH3)) = N3.frac (111175788654645692572158543111474479032968300253435818274695363944354469983) (((315 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (111175788654645692572158543111474479032968300253435818274695363944354469983 : Int) * ((315 * 2 ^ 240 : Nat) : Int) = (111175788654645692572158543111474479032968300253435818274695363944354469983 : Int) * ((315 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G020082E2AtanDown ^ 2)) * q11EdgeS002G020082E2AtanH3)) = q11EdgeS002G020082E2AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G020082E2AtanDown ^ 2) 2 3 q11EdgeS002G020082E2AtanH3 q11EdgeS002G020082E2AtanH2 q11EdgeS002G020082E2AtanH3_exact hBridge33
private theorem root158SharedFracBridge_915df8f61c19e9fd : q11EdgeS002G020082E2AtanH1 = N3.frac (224049151337967892747769026063293692152069473407343583340200489833404192019283967135460064133043793) (((315 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G020082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G020082E2AtanH1_exact : hsum (-q11EdgeS002G020082E2AtanDown ^ 2) 1 5 = q11EdgeS002G020082E2AtanH1 := by
  have hBridge1 : q11EdgeS002G020082E2AtanDown = N3.frac (-45433306567) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-45433306567 : Int) * (-45433306567 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2064185345611005325489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G020082E2AtanDown * q11EdgeS002G020082E2AtanDown) = N3.frac (2064185345611005325489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082E2AtanDown ^ 2) = (q11EdgeS002G020082E2AtanDown * q11EdgeS002G020082E2AtanDown) := pow_two q11EdgeS002G020082E2AtanDown
  have hBridge8 : (q11EdgeS002G020082E2AtanDown ^ 2) = N3.frac (2064185345611005325489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G020082E2AtanDown ^ 2)) = N3.frac (-2064185345611005325489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2064185345611005325489) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G020082E2AtanH1 = N3.frac (224049151337967892747769026063293692152069473407343583340200489833404192019283967135460064133043793) (((315 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_915df8f61c19e9fd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G020082E2AtanH2 = N3.frac (111175788654645692572158543111474479032968300253435818274695363944354469983) (((315 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_55c8856f63680865
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-2064185345611005325489 : Int) * (111175788654645692572158543111474479032968300253435818274695363944354469983 : Int) * (((315 * 2 ^ 320 : Nat) : Int) : Int) = (-229487433727665903708253084509279881214501440104957504238878987928879187683290616950954995296687 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((315 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G020082E2AtanDown ^ 2)) * q11EdgeS002G020082E2AtanH2) = N3.frac (-229487433727665903708253084509279881214501440104957504238878987928879187683290616950954995296687) (((315 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 320 : Nat) : Int) + (-229487433727665903708253084509279881214501440104957504238878987928879187683290616950954995296687 : Int) * 3) * (((315 * 2 ^ 320 : Nat) : Int) : Int) = (224049151337967892747769026063293692152069473407343583340200489833404192019283967135460064133043793 : Int) * 3 * ((315 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G020082E2AtanDown ^ 2)) * q11EdgeS002G020082E2AtanH2)) = N3.frac (224049151337967892747769026063293692152069473407343583340200489833404192019283967135460064133043793) (((315 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (224049151337967892747769026063293692152069473407343583340200489833404192019283967135460064133043793 : Int) * ((315 * 2 ^ 320 : Nat) : Int) = (224049151337967892747769026063293692152069473407343583340200489833404192019283967135460064133043793 : Int) * ((315 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G020082E2AtanDown ^ 2)) * q11EdgeS002G020082E2AtanH2)) = q11EdgeS002G020082E2AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G020082E2AtanDown ^ 2) 1 4 q11EdgeS002G020082E2AtanH2 q11EdgeS002G020082E2AtanH1 q11EdgeS002G020082E2AtanH2_exact hBridge33
private theorem root158SharedFracBridge_eb1a65d5c7b8b510 : q11EdgeS002G020082E2AtanH0 = N3.frac (812946232622487790050685273283751784475737686136087324928062874513806431712568028022254168332522906819116314349073204273663) (((315 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G020082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G020082E2AtanH0_exact : hsum (-q11EdgeS002G020082E2AtanDown ^ 2) 0 6 = q11EdgeS002G020082E2AtanH0 := by
  have hBridge1 : q11EdgeS002G020082E2AtanDown = N3.frac (-45433306567) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-45433306567 : Int) * (-45433306567 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2064185345611005325489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G020082E2AtanDown * q11EdgeS002G020082E2AtanDown) = N3.frac (2064185345611005325489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082E2AtanDown ^ 2) = (q11EdgeS002G020082E2AtanDown * q11EdgeS002G020082E2AtanDown) := pow_two q11EdgeS002G020082E2AtanDown
  have hBridge8 : (q11EdgeS002G020082E2AtanDown ^ 2) = N3.frac (2064185345611005325489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G020082E2AtanDown ^ 2)) = N3.frac (-2064185345611005325489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2064185345611005325489) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G020082E2AtanH0 = N3.frac (812946232622487790050685273283751784475737686136087324928062874513806431712568028022254168332522906819116314349073204273663) (((315 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_eb1a65d5c7b8b510
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G020082E2AtanH1 = N3.frac (224049151337967892747769026063293692152069473407343583340200489833404192019283967135460064133043793) (((315 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_915df8f61c19e9fd
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-2064185345611005325489 : Int) * (224049151337967892747769026063293692152069473407343583340200489833404192019283967135460064133043793 : Int) * (((315 * 2 ^ 400 : Nat) : Int) : Int) = (-462478974888415690929265897196955938119638605118081613594822796497569222736948286084117950720510083193184822342256139777 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((315 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G020082E2AtanDown ^ 2)) * q11EdgeS002G020082E2AtanH1) = N3.frac (-462478974888415690929265897196955938119638605118081613594822796497569222736948286084117950720510083193184822342256139777) (((315 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 400 : Nat) : Int) + (-462478974888415690929265897196955938119638605118081613594822796497569222736948286084117950720510083193184822342256139777 : Int) * 1) * (((315 * 2 ^ 400 : Nat) : Int) : Int) = (812946232622487790050685273283751784475737686136087324928062874513806431712568028022254168332522906819116314349073204273663 : Int) * 1 * ((315 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G020082E2AtanDown ^ 2)) * q11EdgeS002G020082E2AtanH1)) = N3.frac (812946232622487790050685273283751784475737686136087324928062874513806431712568028022254168332522906819116314349073204273663) (((315 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (812946232622487790050685273283751784475737686136087324928062874513806431712568028022254168332522906819116314349073204273663 : Int) * ((315 * 2 ^ 400 : Nat) : Int) = (812946232622487790050685273283751784475737686136087324928062874513806431712568028022254168332522906819116314349073204273663 : Int) * ((315 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G020082E2AtanDown ^ 2)) * q11EdgeS002G020082E2AtanH1)) = q11EdgeS002G020082E2AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G020082E2AtanDown ^ 2) 0 5 q11EdgeS002G020082E2AtanH1 q11EdgeS002G020082E2AtanH0 q11EdgeS002G020082E2AtanH1_exact hBridge33
theorem q11EdgeS002G020082E2AtanP0_exact : (q11EdgeS002G020082E2AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G020082E2AtanP0 := by
  have hBridge1 : q11EdgeS002G020082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G020082E2AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_133a03c12c0451e8 : q11EdgeS002G020082E2AtanP1 = N3.frac (2064185345611005325489) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G020082E2AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G020082E2AtanP1_exact : (q11EdgeS002G020082E2AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G020082E2AtanP1 := by
  have hBridge1 : q11EdgeS002G020082E2AtanP1 = N3.frac (2064185345611005325489) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_133a03c12c0451e8
  have hBridge2 : q11EdgeS002G020082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G020082E2AtanDown = N3.frac (-45433306567) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-45433306567 : Int) * (-45433306567 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2064185345611005325489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G020082E2AtanDown * q11EdgeS002G020082E2AtanDown) = N3.frac (2064185345611005325489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G020082E2AtanDown ^ 2) = (q11EdgeS002G020082E2AtanDown * q11EdgeS002G020082E2AtanDown) := pow_two q11EdgeS002G020082E2AtanDown
  have hBridge10 : (q11EdgeS002G020082E2AtanDown ^ 2) = N3.frac (2064185345611005325489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2064185345611005325489 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2064185345611005325489 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G020082E2AtanP0 * (q11EdgeS002G020082E2AtanDown ^ 2)) = N3.frac (2064185345611005325489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2064185345611005325489 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (2064185345611005325489 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G020082E2AtanP0 * (q11EdgeS002G020082E2AtanDown ^ 2)) = q11EdgeS002G020082E2AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G020082E2AtanDown ^ 2) 0 q11EdgeS002G020082E2AtanP0 q11EdgeS002G020082E2AtanP1 q11EdgeS002G020082E2AtanP0_exact hBridge19
private theorem root158SharedFracBridge_6c87b6382e7e116f : q11EdgeS002G020082E2AtanP2 = N3.frac (4260861141035225502556025025185918833089121) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G020082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G020082E2AtanP2_exact : (q11EdgeS002G020082E2AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G020082E2AtanP2 := by
  have hBridge1 : q11EdgeS002G020082E2AtanP2 = N3.frac (4260861141035225502556025025185918833089121) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6c87b6382e7e116f
  have hBridge2 : q11EdgeS002G020082E2AtanP1 = N3.frac (2064185345611005325489) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_133a03c12c0451e8
  have hBridge3 : q11EdgeS002G020082E2AtanDown = N3.frac (-45433306567) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-45433306567 : Int) * (-45433306567 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2064185345611005325489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G020082E2AtanDown * q11EdgeS002G020082E2AtanDown) = N3.frac (2064185345611005325489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G020082E2AtanDown ^ 2) = (q11EdgeS002G020082E2AtanDown * q11EdgeS002G020082E2AtanDown) := pow_two q11EdgeS002G020082E2AtanDown
  have hBridge10 : (q11EdgeS002G020082E2AtanDown ^ 2) = N3.frac (2064185345611005325489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2064185345611005325489 : Int) * (2064185345611005325489 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (4260861141035225502556025025185918833089121 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G020082E2AtanP1 * (q11EdgeS002G020082E2AtanDown ^ 2)) = N3.frac (4260861141035225502556025025185918833089121) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4260861141035225502556025025185918833089121 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (4260861141035225502556025025185918833089121 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G020082E2AtanP1 * (q11EdgeS002G020082E2AtanDown ^ 2)) = q11EdgeS002G020082E2AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G020082E2AtanDown ^ 2) 1 q11EdgeS002G020082E2AtanP1 q11EdgeS002G020082E2AtanP2 q11EdgeS002G020082E2AtanP1_exact hBridge19
private theorem root158SharedFracBridge_5babb22edf74f2c0 : q11EdgeS002G020082E2AtanP3 = N3.frac (8795207127008299459488066791045787227593816406482898439949905169) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G020082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G020082E2AtanP3_exact : (q11EdgeS002G020082E2AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G020082E2AtanP3 := by
  have hBridge1 : q11EdgeS002G020082E2AtanP3 = N3.frac (8795207127008299459488066791045787227593816406482898439949905169) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_5babb22edf74f2c0
  have hBridge2 : q11EdgeS002G020082E2AtanP2 = N3.frac (4260861141035225502556025025185918833089121) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6c87b6382e7e116f
  have hBridge3 : q11EdgeS002G020082E2AtanDown = N3.frac (-45433306567) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-45433306567 : Int) * (-45433306567 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2064185345611005325489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G020082E2AtanDown * q11EdgeS002G020082E2AtanDown) = N3.frac (2064185345611005325489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G020082E2AtanDown ^ 2) = (q11EdgeS002G020082E2AtanDown * q11EdgeS002G020082E2AtanDown) := pow_two q11EdgeS002G020082E2AtanDown
  have hBridge10 : (q11EdgeS002G020082E2AtanDown ^ 2) = N3.frac (2064185345611005325489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4260861141035225502556025025185918833089121 : Int) * (2064185345611005325489 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (8795207127008299459488066791045787227593816406482898439949905169 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G020082E2AtanP2 * (q11EdgeS002G020082E2AtanDown ^ 2)) = N3.frac (8795207127008299459488066791045787227593816406482898439949905169) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8795207127008299459488066791045787227593816406482898439949905169 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (8795207127008299459488066791045787227593816406482898439949905169 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G020082E2AtanP2 * (q11EdgeS002G020082E2AtanDown ^ 2)) = q11EdgeS002G020082E2AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G020082E2AtanDown ^ 2) 2 q11EdgeS002G020082E2AtanP2 q11EdgeS002G020082E2AtanP3 q11EdgeS002G020082E2AtanP2_exact hBridge19
private theorem root158SharedFracBridge_45e047ea192d6465 : q11EdgeS002G020082E2AtanP4 = N3.frac (18154937663184003831027567246506780238161638414580760668594748475003270433639528552641) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G020082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G020082E2AtanP4_exact : (q11EdgeS002G020082E2AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G020082E2AtanP4 := by
  have hBridge1 : q11EdgeS002G020082E2AtanP4 = N3.frac (18154937663184003831027567246506780238161638414580760668594748475003270433639528552641) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_45e047ea192d6465
  have hBridge2 : q11EdgeS002G020082E2AtanP3 = N3.frac (8795207127008299459488066791045787227593816406482898439949905169) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_5babb22edf74f2c0
  have hBridge3 : q11EdgeS002G020082E2AtanDown = N3.frac (-45433306567) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-45433306567 : Int) * (-45433306567 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2064185345611005325489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G020082E2AtanDown * q11EdgeS002G020082E2AtanDown) = N3.frac (2064185345611005325489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G020082E2AtanDown ^ 2) = (q11EdgeS002G020082E2AtanDown * q11EdgeS002G020082E2AtanDown) := pow_two q11EdgeS002G020082E2AtanDown
  have hBridge10 : (q11EdgeS002G020082E2AtanDown ^ 2) = N3.frac (2064185345611005325489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8795207127008299459488066791045787227593816406482898439949905169 : Int) * (2064185345611005325489 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (18154937663184003831027567246506780238161638414580760668594748475003270433639528552641 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G020082E2AtanP3 * (q11EdgeS002G020082E2AtanDown ^ 2)) = N3.frac (18154937663184003831027567246506780238161638414580760668594748475003270433639528552641) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (18154937663184003831027567246506780238161638414580760668594748475003270433639528552641 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (18154937663184003831027567246506780238161638414580760668594748475003270433639528552641 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G020082E2AtanP3 * (q11EdgeS002G020082E2AtanDown ^ 2)) = q11EdgeS002G020082E2AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G020082E2AtanDown ^ 2) 3 q11EdgeS002G020082E2AtanP3 q11EdgeS002G020082E2AtanP4 q11EdgeS002G020082E2AtanP3_exact hBridge19
private theorem root158SharedFracBridge_902701d4e3e78fd2 : q11EdgeS002G020082E2AtanP5 = N3.frac (37475156274825730342557207914116519893532574514229985309560125141854793208395969482716023564347923275566449) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G020082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G020082E2AtanP5_exact : (q11EdgeS002G020082E2AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G020082E2AtanP5 := by
  have hBridge1 : q11EdgeS002G020082E2AtanP5 = N3.frac (37475156274825730342557207914116519893532574514229985309560125141854793208395969482716023564347923275566449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_902701d4e3e78fd2
  have hBridge2 : q11EdgeS002G020082E2AtanP4 = N3.frac (18154937663184003831027567246506780238161638414580760668594748475003270433639528552641) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_45e047ea192d6465
  have hBridge3 : q11EdgeS002G020082E2AtanDown = N3.frac (-45433306567) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-45433306567 : Int) * (-45433306567 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2064185345611005325489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G020082E2AtanDown * q11EdgeS002G020082E2AtanDown) = N3.frac (2064185345611005325489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G020082E2AtanDown ^ 2) = (q11EdgeS002G020082E2AtanDown * q11EdgeS002G020082E2AtanDown) := pow_two q11EdgeS002G020082E2AtanDown
  have hBridge10 : (q11EdgeS002G020082E2AtanDown ^ 2) = N3.frac (2064185345611005325489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (18154937663184003831027567246506780238161638414580760668594748475003270433639528552641 : Int) * (2064185345611005325489 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (37475156274825730342557207914116519893532574514229985309560125141854793208395969482716023564347923275566449 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G020082E2AtanP4 * (q11EdgeS002G020082E2AtanDown ^ 2)) = N3.frac (37475156274825730342557207914116519893532574514229985309560125141854793208395969482716023564347923275566449) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (37475156274825730342557207914116519893532574514229985309560125141854793208395969482716023564347923275566449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (37475156274825730342557207914116519893532574514229985309560125141854793208395969482716023564347923275566449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G020082E2AtanP4 * (q11EdgeS002G020082E2AtanDown ^ 2)) = q11EdgeS002G020082E2AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G020082E2AtanDown ^ 2) 4 q11EdgeS002G020082E2AtanP4 q11EdgeS002G020082E2AtanP5 q11EdgeS002G020082E2AtanP4_exact hBridge19
private theorem root158SharedFracBridge_ea2dd69cf6ef59dd : q11EdgeS002G020082E2AtanP6 = N3.frac (77355668406977585059479454505143649276798711587813843952650536950454182944491051384760412579584262644298857396518582212092918561) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G020082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G020082E2AtanP6_exact : (q11EdgeS002G020082E2AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G020082E2AtanP6 := by
  have hBridge1 : q11EdgeS002G020082E2AtanP6 = N3.frac (77355668406977585059479454505143649276798711587813843952650536950454182944491051384760412579584262644298857396518582212092918561) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_ea2dd69cf6ef59dd
  have hBridge2 : q11EdgeS002G020082E2AtanP5 = N3.frac (37475156274825730342557207914116519893532574514229985309560125141854793208395969482716023564347923275566449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_902701d4e3e78fd2
  have hBridge3 : q11EdgeS002G020082E2AtanDown = N3.frac (-45433306567) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-45433306567 : Int) * (-45433306567 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2064185345611005325489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G020082E2AtanDown * q11EdgeS002G020082E2AtanDown) = N3.frac (2064185345611005325489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G020082E2AtanDown ^ 2) = (q11EdgeS002G020082E2AtanDown * q11EdgeS002G020082E2AtanDown) := pow_two q11EdgeS002G020082E2AtanDown
  have hBridge10 : (q11EdgeS002G020082E2AtanDown ^ 2) = N3.frac (2064185345611005325489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (37475156274825730342557207914116519893532574514229985309560125141854793208395969482716023564347923275566449 : Int) * (2064185345611005325489 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (77355668406977585059479454505143649276798711587813843952650536950454182944491051384760412579584262644298857396518582212092918561 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G020082E2AtanP5 * (q11EdgeS002G020082E2AtanDown ^ 2)) = N3.frac (77355668406977585059479454505143649276798711587813843952650536950454182944491051384760412579584262644298857396518582212092918561) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (77355668406977585059479454505143649276798711587813843952650536950454182944491051384760412579584262644298857396518582212092918561 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (77355668406977585059479454505143649276798711587813843952650536950454182944491051384760412579584262644298857396518582212092918561 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G020082E2AtanP5 * (q11EdgeS002G020082E2AtanDown ^ 2)) = q11EdgeS002G020082E2AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G020082E2AtanDown ^ 2) 5 q11EdgeS002G020082E2AtanP5 q11EdgeS002G020082E2AtanP6 q11EdgeS002G020082E2AtanP5_exact hBridge19
def q11EdgeS002G020082E2AtanSeries : QI := ⟨((-580469190202576784029076061511210017161144550514123080900291607015419000162668853393365622283795299584649073282182060825498156888549101486909498187904283094653 : Rat) / (4095 * 2 ^ 520)), ((-580469190189793221501382080943174615845212673330906533047546616683200872827696303305996586398526896840863164818879862762498077163570380809350144946418206069123 : Rat) / (4095 * 2 ^ 520))⟩
def q11EdgeS002G020082E2AtanShifted : QI := ⟨((566140183076992423793655027235232953828983620895984160035374933975898199501716140743262653179818870630340781194290293615941441342062034562754816314728315177937103279255460883 : Rat) / (390529632568359375 * 2 ^ 520)), ((113228036615642311864095798342881567433341228708564959838822121177604214660030798987963204074098446357942752821796377476703838765897620721266599716801473140982475383842693321 : Rat) / (78105926513671875 * 2 ^ 520))⟩
def q11EdgeS002G020082E2AtanPositive : QI := ⟨((307887835720003086862685449436489313601739367908379159395501193852807006325145594695829631338626778214542280378164587876209419697006599195226196137355162207080886793105415991 : Rat) / (78105926513671875 * 2 ^ 520)), ((1539439178601234569846953478931288801825271368092990945400405215765431080580632866751878357831945823383207880319551821910391291458210244265100535288832561904656397765724333037 : Rat) / (390529632568359375 * 2 ^ 520))⟩
def q11EdgeS002G020082E2AtanValue : QI := ⟨((39460323859 : Rat) / 34359738368), ((631365181745 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_f7bebddad8acae6a : q11EdgeS002G020082E2AtanSeries.lo = N3.frac (-580469190202576784029076061511210017161144550514123080900291607015419000162668853393365622283795299584649073282182060825498156888549101486909498187904283094653) (((4095 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G020082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8c591bf455e771b9 : q11EdgeS002G020082E2AtanSeries.hi = N3.frac (-580469190189793221501382080943174615845212673330906533047546616683200872827696303305996586398526896840863164818879862762498077163570380809350144946418206069123) (((4095 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G020082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G020082E2AtanSeries_exact : atser q11EdgeS002G020082E2AtanRatio = q11EdgeS002G020082E2AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G020082E2AtanRatio q11EdgeS002G020082E2AtanDown q11EdgeS002G020082E2AtanUp q11EdgeS002G020082E2AtanH0 q11EdgeS002G020082E2AtanP6 q11EdgeS002G020082E2AtanSeries
    q11EdgeS002G020082E2AtanDown_exact q11EdgeS002G020082E2AtanUp_exact q11EdgeS002G020082E2AtanH0_exact q11EdgeS002G020082E2AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G020082E2AtanDown = N3.frac (-45433306567) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G020082E2AtanUp = N3.frac (-22716653283) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G020082E2AtanH0 = N3.frac (812946232622487790050685273283751784475737686136087324928062874513806431712568028022254168332522906819116314349073204273663) (((315 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_eb1a65d5c7b8b510
  have hBridge7 : q11EdgeS002G020082E2AtanP6 = N3.frac (77355668406977585059479454505143649276798711587813843952650536950454182944491051384760412579584262644298857396518582212092918561) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_ea2dd69cf6ef59dd
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-45433306567 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 45433306566 rfl
  have hBridge11 : q11EdgeS002G020082E2AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt14 : (((315 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt15 : (-45433306567 : Int) * (812946232622487790050685273283751784475737686136087324928062874513806431712568028022254168332522906819116314349073204273663 : Int) * (((315 * 2 ^ 440 : Nat) : Int) : Int) = (-36934835409225184143587116489532869604019501667696081115339621799237018686093454043977720328245136422062886325852583942090345643044921 : Int) * 1099511627776 * ((315 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G020082E2AtanDown * q11EdgeS002G020082E2AtanH0) = N3.frac (-36934835409225184143587116489532869604019501667696081115339621799237018686093454043977720328245136422062886325852583942090345643044921) (((315 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS002G020082E2AtanDown) = N3.frac (45433306567) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-45433306567) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (45433306567 : Int) * (77355668406977585059479454505143649276798711587813843952650536950454182944491051384760412579584262644298857396518582212092918561 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (3514523797429409143904648985970120695965923703919761713627470877487146183604564681351969696573655090127076062863844224154210583671677490087 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS002G020082E2AtanDown) * q11EdgeS002G020082E2AtanP6) = N3.frac (3514523797429409143904648985970120695965923703919761713627470877487146183604564681351969696573655090127076062863844224154210583671677490087) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (3514523797429409143904648985970120695965923703919761713627470877487146183604564681351969696573655090127076062863844224154210583671677490087 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (3514523797429409143904648985970120695965923703919761713627470877487146183604564681351969696573655090127076062863844224154210583671677490087 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS002G020082E2AtanDown) * q11EdgeS002G020082E2AtanP6) / (13 : Rat)) = N3.frac (3514523797429409143904648985970120695965923703919761713627470877487146183604564681351969696573655090127076062863844224154210583671677490087) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((315 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt33 : ((-36934835409225184143587116489532869604019501667696081115339621799237018686093454043977720328245136422062886325852583942090345643044921 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (3514523797429409143904648985970120695965923703919761713627470877487146183604564681351969696573655090127076062863844224154210583671677490087 : Int) * ((315 * 2 ^ 440 : Nat) : Int)) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (-580469190202576784029076061511210017161144550514123080900291607015419000162668853393365622283795299584649073282182060825498156888549101486909498187904283094653 : Int) * ((315 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS002G020082E2AtanDown * q11EdgeS002G020082E2AtanH0) - (((-q11EdgeS002G020082E2AtanDown) * q11EdgeS002G020082E2AtanP6) / (13 : Rat))) = N3.frac (-580469190202576784029076061511210017161144550514123080900291607015419000162668853393365622283795299584649073282182060825498156888549101486909498187904283094653) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((315 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt38 : ((-36934835409225184143587116489532869604019501667696081115339621799237018686093454043977720328245136422062886325852583942090345643044921 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (3514523797429409143904648985970120695965923703919761713627470877487146183604564681351969696573655090127076062863844224154210583671677490087 : Int) * ((315 * 2 ^ 440 : Nat) : Int)) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (-580469190202576781814926069130682256501215689352947042441759673545969120577362200576463526612919550332908164440779354045440237284327240269756830474747464339843 : Int) * ((315 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS002G020082E2AtanDown * q11EdgeS002G020082E2AtanH0) + (((-q11EdgeS002G020082E2AtanDown) * q11EdgeS002G020082E2AtanP6) / (13 : Rat))) = N3.frac (-580469190202576781814926069130682256501215689352947042441759673545969120577362200576463526612919550332908164440779354045440237284327240269756830474747464339843) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-22716653283 : Int) * 1099511627776 - (-45433306567 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS002G020082E2AtanUp - q11EdgeS002G020082E2AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt48 : ((-580469190202576781814926069130682256501215689352947042441759673545969120577362200576463526612919550332908164440779354045440237284327240269756830474747464339843 : Int) * 1099511627776 + (1 : Int) * ((4095 * 2 ^ 520 : Nat) : Int)) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (-580469190189793221501382080943174615845212673330906533047546616683200872827696303305996586398526896840863164818879862762498077163570380809350144946418206069123 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS002G020082E2AtanDown * q11EdgeS002G020082E2AtanH0) + (((-q11EdgeS002G020082E2AtanDown) * q11EdgeS002G020082E2AtanP6) / (13 : Rat))) + (q11EdgeS002G020082E2AtanUp - q11EdgeS002G020082E2AtanDown)) = N3.frac (-580469190189793221501382080943174615845212673330906533047546616683200872827696303305996586398526896840863164818879862762498077163570380809350144946418206069123) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS002G020082E2AtanSeries.lo = N3.frac (-580469190202576784029076061511210017161144550514123080900291607015419000162668853393365622283795299584649073282182060825498156888549101486909498187904283094653) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f7bebddad8acae6a
  have hBridge53 : q11EdgeS002G020082E2AtanSeries.hi = N3.frac (-580469190189793221501382080943174615845212673330906533047546616683200872827696303305996586398526896840863164818879862762498077163570380809350144946418206069123) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8c591bf455e771b9
  have hInt54 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt55 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt56 : (-580469190202576784029076061511210017161144550514123080900291607015419000162668853393365622283795299584649073282182060825498156888549101486909498187904283094653 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) = (-580469190202576784029076061511210017161144550514123080900291607015419000162668853393365622283795299584649073282182060825498156888549101486909498187904283094653 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS002G020082E2AtanDown * q11EdgeS002G020082E2AtanH0) - (((-q11EdgeS002G020082E2AtanDown) * q11EdgeS002G020082E2AtanP6) / (13 : Rat))) = q11EdgeS002G020082E2AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt59 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt60 : (-580469190189793221501382080943174615845212673330906533047546616683200872827696303305996586398526896840863164818879862762498077163570380809350144946418206069123 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) = (-580469190189793221501382080943174615845212673330906533047546616683200872827696303305996586398526896840863164818879862762498077163570380809350144946418206069123 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS002G020082E2AtanDown * q11EdgeS002G020082E2AtanH0) + (((-q11EdgeS002G020082E2AtanDown) * q11EdgeS002G020082E2AtanP6) / (13 : Rat))) + (q11EdgeS002G020082E2AtanUp - q11EdgeS002G020082E2AtanDown)) = q11EdgeS002G020082E2AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_f8440aa36438bef9 : q11EdgeS002G020082E2AtanShifted.lo = N3.frac (566140183076992423793655027235232953828983620895984160035374933975898199501716140743262653179818870630340781194290293615941441342062034562754816314728315177937103279255460883) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G020082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_fc51ba87ee0c21bd : q11EdgeS002G020082E2AtanShifted.hi = N3.frac (113228036615642311864095798342881567433341228708564959838822121177604214660030798987963204074098446357942752821796377476703838765897620721266599716801473140982475383842693321) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G020082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G020082E2AtanShifted_exact : atanS q11EdgeS002G020082E2AtanReduced = q11EdgeS002G020082E2AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G020082E2AtanReduced q11EdgeS002G020082E2AtanRatio q11EdgeS002G020082E2AtanIndex q11EdgeS002G020082E2AtanSeries q11EdgeS002G020082E2AtanShifted
    q11EdgeS002G020082E2AtanIndex_exact q11EdgeS002G020082E2AtanRatio_exact q11EdgeS002G020082E2AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS002G020082E2AtanSeries.lo = N3.frac (-580469190202576784029076061511210017161144550514123080900291607015419000162668853393365622283795299584649073282182060825498156888549101486909498187904283094653) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f7bebddad8acae6a
  have hBridge9 : q11EdgeS002G020082E2AtanSeries.hi = N3.frac (-580469190189793221501382080943174615845212673330906533047546616683200872827696303305996586398526896840863164818879862762498077163570380809350144946418206069123) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8c591bf455e771b9
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt12 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt13 : ((463647609000806116214 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) + (-580469190202576784029076061511210017161144550514123080900291607015419000162668853393365622283795299584649073282182060825498156888549101486909498187904283094653 : Int) * 1000000000000000000000) * (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) = (566140183076992423793655027235232953828983620895984160035374933975898199501716140743262653179818870630340781194290293615941441342062034562754816314728315177937103279255460883 : Int) * 1000000000000000000000 * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS002G020082E2AtanSeries.lo) = N3.frac (566140183076992423793655027235232953828983620895984160035374933975898199501716140743262653179818870630340781194290293615941441342062034562754816314728315177937103279255460883) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt17 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt18 : ((463647609000806116215 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) + (-580469190189793221501382080943174615845212673330906533047546616683200872827696303305996586398526896840863164818879862762498077163570380809350144946418206069123 : Int) * 1000000000000000000000) * (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) = (113228036615642311864095798342881567433341228708564959838822121177604214660030798987963204074098446357942752821796377476703838765897620721266599716801473140982475383842693321 : Int) * 1000000000000000000000 * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS002G020082E2AtanSeries.hi) = N3.frac (113228036615642311864095798342881567433341228708564959838822121177604214660030798987963204074098446357942752821796377476703838765897620721266599716801473140982475383842693321) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS002G020082E2AtanShifted.lo = N3.frac (566140183076992423793655027235232953828983620895984160035374933975898199501716140743262653179818870630340781194290293615941441342062034562754816314728315177937103279255460883) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f8440aa36438bef9
  have hBridge21 : q11EdgeS002G020082E2AtanShifted.hi = N3.frac (113228036615642311864095798342881567433341228708564959838822121177604214660030798987963204074098446357942752821796377476703838765897620721266599716801473140982475383842693321) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fc51ba87ee0c21bd
  have hInt22 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt23 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt24 : (566140183076992423793655027235232953828983620895984160035374933975898199501716140743262653179818870630340781194290293615941441342062034562754816314728315177937103279255460883 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) = (566140183076992423793655027235232953828983620895984160035374933975898199501716140743262653179818870630340781194290293615941441342062034562754816314728315177937103279255460883 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS002G020082E2AtanSeries.lo) = q11EdgeS002G020082E2AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt27 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt28 : (113228036615642311864095798342881567433341228708564959838822121177604214660030798987963204074098446357942752821796377476703838765897620721266599716801473140982475383842693321 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) = (113228036615642311864095798342881567433341228708564959838822121177604214660030798987963204074098446357942752821796377476703838765897620721266599716801473140982475383842693321 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS002G020082E2AtanSeries.hi) = q11EdgeS002G020082E2AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS002G020082E2AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_adfbd6fbff7be826 : q11EdgeS002G020082E2AtanPositive.lo = N3.frac (307887835720003086862685449436489313601739367908379159395501193852807006325145594695829631338626778214542280378164587876209419697006599195226196137355162207080886793105415991) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G020082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_02a653a29848b0d1 : q11EdgeS002G020082E2AtanPositive.hi = N3.frac (1539439178601234569846953478931288801825271368092990945400405215765431080580632866751878357831945823383207880319551821910391291458210244265100535288832561904656397765724333037) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G020082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G020082E2AtanPositive_exact : atanP q11EdgeS002G020082E2AtanMagnitude = q11EdgeS002G020082E2AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G020082E2AtanMagnitude q11EdgeS002G020082E2AtanReduced q11EdgeS002G020082E2AtanShifted q11EdgeS002G020082E2AtanPositive
    q11EdgeS002G020082E2AtanReduced_exact q11EdgeS002G020082E2AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G020082E2AtanMagnitude = N3.frac (491966677155608958161) (221086807675000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (221086807675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 221086807674999999999 rfl
  have hInt7 : (1 : Int) * 221086807675000000000 < (491966677155608958161 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 270879869480608958160 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G020082E2AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G020082E2AtanShifted.lo = N3.frac (566140183076992423793655027235232953828983620895984160035374933975898199501716140743262653179818870630340781194290293615941441342062034562754816314728315177937103279255460883) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f8440aa36438bef9
  have hBridge24 : q11EdgeS002G020082E2AtanShifted.hi = N3.frac (113228036615642311864095798342881567433341228708564959838822121177604214660030798987963204074098446357942752821796377476703838765897620721266599716801473140982475383842693321) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fc51ba87ee0c21bd
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt32 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt33 : ((157079632679489661923 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) - (113228036615642311864095798342881567433341228708564959838822121177604214660030798987963204074098446357942752821796377476703838765897620721266599716801473140982475383842693321 : Int) * 100000000000000000000) * (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) = (307887835720003086862685449436489313601739367908379159395501193852807006325145594695829631338626778214542280378164587876209419697006599195226196137355162207080886793105415991 : Int) * 100000000000000000000 * ((78105926513671875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G020082E2AtanShifted.hi) = N3.frac (307887835720003086862685449436489313601739367908379159395501193852807006325145594695829631338626778214542280378164587876209419697006599195226196137355162207080886793105415991) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt42 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt43 : ((314159265358979323847 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) - (566140183076992423793655027235232953828983620895984160035374933975898199501716140743262653179818870630340781194290293615941441342062034562754816314728315177937103279255460883 : Int) * 200000000000000000000) * (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) = (1539439178601234569846953478931288801825271368092990945400405215765431080580632866751878357831945823383207880319551821910391291458210244265100535288832561904656397765724333037 : Int) * 200000000000000000000 * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G020082E2AtanShifted.lo) = N3.frac (1539439178601234569846953478931288801825271368092990945400405215765431080580632866751878357831945823383207880319551821910391291458210244265100535288832561904656397765724333037) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G020082E2AtanPositive.lo = N3.frac (307887835720003086862685449436489313601739367908379159395501193852807006325145594695829631338626778214542280378164587876209419697006599195226196137355162207080886793105415991) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_adfbd6fbff7be826
  have hBridge46 : q11EdgeS002G020082E2AtanPositive.hi = N3.frac (1539439178601234569846953478931288801825271368092990945400405215765431080580632866751878357831945823383207880319551821910391291458210244265100535288832561904656397765724333037) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_02a653a29848b0d1
  have hInt47 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt48 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt49 : (307887835720003086862685449436489313601739367908379159395501193852807006325145594695829631338626778214542280378164587876209419697006599195226196137355162207080886793105415991 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) = (307887835720003086862685449436489313601739367908379159395501193852807006325145594695829631338626778214542280378164587876209419697006599195226196137355162207080886793105415991 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G020082E2AtanShifted.hi) = q11EdgeS002G020082E2AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt52 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt53 : (1539439178601234569846953478931288801825271368092990945400405215765431080580632866751878357831945823383207880319551821910391291458210244265100535288832561904656397765724333037 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) = (1539439178601234569846953478931288801825271368092990945400405215765431080580632866751878357831945823383207880319551821910391291458210244265100535288832561904656397765724333037 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G020082E2AtanShifted.lo) = q11EdgeS002G020082E2AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G020082E2AtanValue_exact : atanI q11EdgeS002G020082E2AtanArgument = q11EdgeS002G020082E2AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G020082E2AtanArgument q11EdgeS002G020082E2AtanMagnitude q11EdgeS002G020082E2AtanPositive q11EdgeS002G020082E2AtanValue
    q11EdgeS002G020082E2AtanMagnitude_exact q11EdgeS002G020082E2AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G020082E2AtanArgument = N3.frac (491966677155608958161) (221086807675000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (221086807675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 221086807674999999999 rfl
  have hInt7 : (0 : Int) * 221086807675000000000 ≤ (491966677155608958161 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 491966677155608958161 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G020082E2AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G020082E2AtanPositive.lo = N3.frac (307887835720003086862685449436489313601739367908379159395501193852807006325145594695829631338626778214542280378164587876209419697006599195226196137355162207080886793105415991) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_adfbd6fbff7be826
  have hBridge10 : q11EdgeS002G020082E2AtanPositive.hi = N3.frac (1539439178601234569846953478931288801825271368092990945400405215765431080580632866751878357831945823383207880319551821910391291458210244265100535288832561904656397765724333037) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_02a653a29848b0d1
  have hInt11 : 0 < ((78105926513671875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt12 : (1262730363488 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) ≤ (307887835720003086862685449436489313601739367908379159395501193852807006325145594695829631338626778214542280378164587876209419697006599195226196137355162207080886793105415991 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 99119519868628607095762777064031657750635134601460762376226363416917118162306751209788997959724392070496732703648452218800599605687343161706720290246963984916470226030166016 rfl
  have hInt13 : (307887835720003086862685449436489313601739367908379159395501193852807006325145594695829631338626778214542280378164587876209419697006599195226196137355162207080886793105415991 : Int) * 1099511627776 < ((1262730363488 : Int)+1) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 168971170918065412058317459106148712815907848969466243882455199630156239763236094835150822601767158400160886726398717596854293705420670529360886119322930415083529773969833983 rfl
  have hBridge14 : (rdn q11EdgeS002G020082E2AtanPositive.lo) = N3.frac (1262730363488) 1099511627776 := root129_rdn_cert (1262730363488 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((390529632568359375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt16 : ((1262730363490 : Int)-1) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) < (1539439178601234569846953478931288801825271368092990945400405215765431080580632866751878357831945823383207880319551821910391291458210244265100535288832561904656397765724333037 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 495597840356662231073348411547109331554874185070938534581566844711681622750954891635242512437075855886559998792728113726905904246322453566325635184315013364090917203803635711 rfl
  have hInt17 : (1539439178601234569846953478931288801825271368092990945400405215765431080580632866751878357831945823383207880319551821910391291458210244265100535288832561904656397765724333037 : Int) * 1099511627776 ≤ (1262730363490 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 844855613576807864697052769303792521277840732783696496711840970523685166876759338589456590370381896466728098357507735351368562309217614889012396863534458635909082796196364288 rfl
  have hBridge18 : (rup q11EdgeS002G020082E2AtanPositive.hi) = N3.frac (1262730363490) 1099511627776 := root129_rup_cert (1262730363490 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G020082E2AtanValue.lo = N3.frac (39460323859) (34359738368) := rfl
  have hBridge20 : q11EdgeS002G020082E2AtanValue.hi = N3.frac (631365181745) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1262730363488 : Int) * 34359738368 = (39460323859 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G020082E2AtanPositive.lo) = q11EdgeS002G020082E2AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1262730363490 : Int) * 549755813888 = (631365181745 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G020082E2AtanPositive.hi) = q11EdgeS002G020082E2AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G020082E2 : EV := ⟨⟨((-143070586897 : Rat) / 274877906944), ((-572282347565 : Rat) / 1099511627776)⟩, ⟨((-1861387028725 : Rat) / 2199023255552), ((-930693514309 : Rat) / 1099511627776)⟩, ⟨((39460323859 : Rat) / 34359738368), ((631365181745 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS002G020082E2AtU_exact : edge q11EdgeS002G020082E2U q11EdgeS002G020082Y = q11EdgeS002G020082E2 := by
  refine q11Edge082_exact q11EdgeS002G020082E2U q11EdgeS002G020082Y q11EdgeS002G020082E2LogArgument q11EdgeS002G020082E2AtanArgument q11EdgeS002G020082E2LogValue q11EdgeS002G020082E2AtanValue q11EdgeS002G020082E2
    q11EdgeS002G020082E2LogArgument_exact q11EdgeS002G020082E2AtanArgument_exact q11EdgeS002G020082E2LogValue_exact q11EdgeS002G020082E2AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G020082E2U = N3.frac (491966677155608958161) (1257456665819175445000) := rfl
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
  have hInt18 : (0 : Int) * 1257456665819175445000 ≤ (491966677155608958161 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 491966677155608958161 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G020082E2U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (251491333163835089 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 251491333163835088 rfl
  have hInt22 : (0 : Int) * 251491333163835089 ≤ (44217361535000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 44217361535000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G020082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G020082E2LogValue.lo = N3.frac (-1861387028725) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G020082E2LogValue.hi = N3.frac (-930693514309) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (-1861387028725 : Int) * (2199023255552 : Int) = (-1861387028725 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G020082E2LogValue.lo) = N3.frac (-1861387028725) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (-930693514309 : Int) * (1099511627776 : Int) = (-930693514309 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G020082E2LogValue.hi) = N3.frac (-930693514309) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G020082E2AtanValue.lo = N3.frac (39460323859) (34359738368) := rfl
  have hBridge37 : q11EdgeS002G020082E2AtanValue.hi = N3.frac (631365181745) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((-1861387028725 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-4060410284277 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G020082E2LogValue.lo) - (1 : Rat)) = N3.frac (-4060410284277) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1257456665819175445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2765176450985246508012158320640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (491966677155608958161 : Int) * (-4060410284277 : Int) * (2765176450985246508012158320640000 : Int) = (-1997586555444217251571553809134597 : Int) * 1257456665819175445000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G020082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G020082E2LogValue.lo) - (1 : Rat))) = N3.frac (-1997586555444217251571553809134597) (2765176450985246508012158320640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (251491333163835089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (135018381395763989649031168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (44217361535000000 : Int) * (39460323859 : Int) * (135018381395763989649031168 : Int) = (27262990724399833805703125 : Int) * 251491333163835089 * 34359738368 := rfl
  have hBridge52 : (q11EdgeS002G020082Y * q11EdgeS002G020082E2AtanValue.lo) = N3.frac (27262990724399833805703125) (135018381395763989649031168) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2765176450985246508012158320640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (135018381395763989649031168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (212705880845018962154781409280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1997586555444217251571553809134597 : Int) * 135018381395763989649031168 + (27262990724399833805703125 : Int) * 2765176450985246508012158320640000) * (212705880845018962154781409280000 : Int) = (-110710808108346819633134908394969 : Int) * 2765176450985246508012158320640000 * 135018381395763989649031168 := rfl
  have hBridge57 : ((q11EdgeS002G020082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G020082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS002G020082Y * q11EdgeS002G020082E2AtanValue.lo)) = N3.frac (-110710808108346819633134908394969) (212705880845018962154781409280000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((-930693514309 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-2030205142085 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G020082E2LogValue.hi) - (1 : Rat)) = N3.frac (-2030205142085) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1257456665819175445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (276517645098524650801215832064000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (491966677155608958161 : Int) * (-2030205142085 : Int) * (276517645098524650801215832064000 : Int) = (-199758655539157681711590365061137 : Int) * 1257456665819175445000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS002G020082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G020082E2LogValue.hi) - (1 : Rat))) = N3.frac (-199758655539157681711590365061137) (276517645098524650801215832064000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (251491333163835089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2160294102332223834384498688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (44217361535000000 : Int) * (631365181745 : Int) * (2160294102332223834384498688 : Int) = (436207851591088237165234375 : Int) * 251491333163835089 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS002G020082Y * q11EdgeS002G020082E2AtanValue.hi) = N3.frac (436207851591088237165234375) (2160294102332223834384498688) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (276517645098524650801215832064000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2160294102332223834384498688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (276517645098524650801215832064000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-199758655539157681711590365061137 : Int) * 2160294102332223834384498688 + (436207851591088237165234375 : Int) * 276517645098524650801215832064000) * (276517645098524650801215832064000 : Int) = (-143924050535498387354440365061137 : Int) * 276517645098524650801215832064000 * 2160294102332223834384498688 := rfl
  have hBridge77 : ((q11EdgeS002G020082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G020082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS002G020082Y * q11EdgeS002G020082E2AtanValue.hi)) = N3.frac (-143924050535498387354440365061137) (276517645098524650801215832064000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (212705880845018962154781409280000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-572282347588 : Int) * 212705880845018962154781409280000 ≤ (-110710808108346819633134908394969 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 156061831132793646576436097581056 rfl
  have hInt80 : (-110710808108346819633134908394969 : Int) * 1099511627776 < ((-572282347588 : Int)+1) * 212705880845018962154781409280000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 56644049712225315578345311698943 rfl
  have hBridge81 : (rdn ((q11EdgeS002G020082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G020082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS002G020082Y * q11EdgeS002G020082E2AtanValue.lo))) = N3.frac (-572282347588) 1099511627776 := root129_rdn_cert (-572282347588 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (276517645098524650801215832064000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-572282347565 : Int)-1) * 276517645098524650801215832064000 < (-143924050535498387354440365061137 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4604172136479130741514528882687 rfl
  have hInt84 : (-143924050535498387354440365061137 : Int) * 1099511627776 ≤ (-572282347565 : Int) * 276517645098524650801215832064000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 271913472962045520059701303181312 rfl
  have hBridge85 : (rup ((q11EdgeS002G020082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G020082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS002G020082Y * q11EdgeS002G020082E2AtanValue.hi))) = N3.frac (-572282347565) 1099511627776 := root129_rup_cert (-572282347565 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G020082E2.g.lo = N3.frac (-143070586897) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-572282347588 : Int) * 274877906944 = (-143070586897 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G020082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G020082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS002G020082Y * q11EdgeS002G020082E2AtanValue.lo))) = q11EdgeS002G020082E2.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G020082E2.g.hi = N3.frac (-572282347565) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-572282347565 : Int) * 1099511627776 = (-572282347565 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G020082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G020082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS002G020082Y * q11EdgeS002G020082E2AtanValue.hi))) = q11EdgeS002G020082E2.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G020082E2.l.lo = N3.frac (-1861387028725) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (-1861387028725 : Int) * 2199023255552 = (-1861387028725 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G020082E2LogValue.lo) = q11EdgeS002G020082E2.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G020082E2.l.hi = N3.frac (-930693514309) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (-930693514309 : Int) * 1099511627776 = (-930693514309 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G020082E2LogValue.hi) = q11EdgeS002G020082E2.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G020082E2.a.lo = N3.frac (39460323859) (34359738368) := rfl
  have hInt107 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (39460323859 : Int) * 34359738368 = (39460323859 : Int) * 34359738368 := rfl
  have hBridge110 : q11EdgeS002G020082E2AtanValue.lo = q11EdgeS002G020082E2.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G020082E2.a.hi = N3.frac (631365181745) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (631365181745 : Int) * 549755813888 = (631365181745 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS002G020082E2AtanValue.hi = q11EdgeS002G020082E2.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G020082E2_exact : edge (q11EdgeS002G020082X - 2) q11EdgeS002G020082Y = q11EdgeS002G020082E2 := by
  rw [q11EdgeS002G020082E2U_exact]
  exact q11EdgeS002G020082E2AtU_exact

end Li2Lean.P0.Q11Data
end
