/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G015.Coordinates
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
def q11EdgeS004G015082P01U : Rat := ((4798472379062467087 : Rat) / 2747956663533002500)
def q11EdgeS004G015082P01LogArgument : Rat := ((26950095531044403083535496145458265569 : Rat) / 7551265824655431111825406665006250000)
def q11EdgeS004G015082P01AtanArgument : Rat := ((4798472379062467087 : Rat) / 1981100289843750000)
theorem q11EdgeS004G015082P01U_exact : q11EdgeS004G015082X - pinnedEdge 1 = q11EdgeS004G015082P01U := by
  have hBridge1 : q11EdgeS004G015082X = N3.frac (11657912255774686049) (5495913327066005000) := rfl
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5495913327066005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2747956663533002500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11657912255774686049 : Int) * 32 - (12 : Int) * 5495913327066005000) * (2747956663533002500 : Int) = (4798472379062467087 : Int) * 5495913327066005000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G015082X - pinnedEdge 1) = N3.frac (4798472379062467087) (2747956663533002500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G015082P01U = N3.frac (4798472379062467087) (2747956663533002500) := rfl
  have hInt9 : (2747956663533002500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2747956663533002500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (4798472379062467087 : Int) * 2747956663533002500 = (4798472379062467087 : Int) * 2747956663533002500 := rfl
  have hBridge12 : (q11EdgeS004G015082X - pinnedEdge 1) = q11EdgeS004G015082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G015082P01LogArgument_exact : q11EdgeS004G015082P01U ^ 2 + q11EdgeS004G015082Y ^ 2 = q11EdgeS004G015082P01LogArgument := by
  have hBridge1 : q11EdgeS004G015082P01U = N3.frac (4798472379062467087) (2747956663533002500) := rfl
  have hInt2 : (2747956663533002500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2747956663533002500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (7551265824655431111825406665006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4798472379062467087 : Int) * (4798472379062467087 : Int) * (7551265824655431111825406665006250000 : Int) = (23025337172625412824136082082958265569 : Int) * 2747956663533002500 * 2747956663533002500 := rfl
  have hBridge6 : (q11EdgeS004G015082P01U * q11EdgeS004G015082P01U) = N3.frac (23025337172625412824136082082958265569) (7551265824655431111825406665006250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082P01U ^ 2) = (q11EdgeS004G015082P01U * q11EdgeS004G015082P01U) := pow_two q11EdgeS004G015082P01U
  have hBridge8 : (q11EdgeS004G015082P01U ^ 2) = N3.frac (23025337172625412824136082082958265569) (7551265824655431111825406665006250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G015082Y = N3.frac (792440115937500) (1099182665413201) := rfl
  have hInt10 : (1099182665413201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099182665413201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1208202531944868977892065066401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (792440115937500 : Int) * (792440115937500 : Int) * (1208202531944868977892065066401 : Int) = (627961337347038441503906250000 : Int) * 1099182665413201 * 1099182665413201 := rfl
  have hBridge14 : (q11EdgeS004G015082Y * q11EdgeS004G015082Y) = N3.frac (627961337347038441503906250000) (1208202531944868977892065066401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G015082Y ^ 2) = (q11EdgeS004G015082Y * q11EdgeS004G015082Y) := pow_two q11EdgeS004G015082Y
  have hBridge16 : (q11EdgeS004G015082Y ^ 2) = N3.frac (627961337347038441503906250000) (1208202531944868977892065066401) := hBridge15.trans hBridge14
  have hInt17 : (7551265824655431111825406665006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1208202531944868977892065066401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (7551265824655431111825406665006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((23025337172625412824136082082958265569 : Int) * 1208202531944868977892065066401 + (627961337347038441503906250000 : Int) * 7551265824655431111825406665006250000) * (7551265824655431111825406665006250000 : Int) = (26950095531044403083535496145458265569 : Int) * 7551265824655431111825406665006250000 * 1208202531944868977892065066401 := rfl
  have hBridge21 : ((q11EdgeS004G015082P01U ^ 2) + (q11EdgeS004G015082Y ^ 2)) = N3.frac (26950095531044403083535496145458265569) (7551265824655431111825406665006250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G015082P01LogArgument = N3.frac (26950095531044403083535496145458265569) (7551265824655431111825406665006250000) := rfl
  have hInt23 : (7551265824655431111825406665006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (7551265824655431111825406665006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (26950095531044403083535496145458265569 : Int) * 7551265824655431111825406665006250000 = (26950095531044403083535496145458265569 : Int) * 7551265824655431111825406665006250000 := rfl
  have hBridge26 : ((q11EdgeS004G015082P01U ^ 2) + (q11EdgeS004G015082Y ^ 2)) = q11EdgeS004G015082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G015082P01AtanArgument_exact : q11EdgeS004G015082P01U / q11EdgeS004G015082Y = q11EdgeS004G015082P01AtanArgument := by
  have hBridge1 : q11EdgeS004G015082P01U = N3.frac (4798472379062467087) (2747956663533002500) := rfl
  have hBridge2 : q11EdgeS004G015082Y = N3.frac (792440115937500) (1099182665413201) := rfl
  have hInt3 : (2747956663533002500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1099182665413201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1981100289843750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (792440115937500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (4798472379062467087 : Int) * 1099182665413201 * (1981100289843750000 : Int) = (4798472379062467087 : Int) * 2747956663533002500 * (792440115937500 : Int) := rfl
  have hBridge8 : (q11EdgeS004G015082P01U / q11EdgeS004G015082Y) = N3.frac (4798472379062467087) (1981100289843750000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G015082P01AtanArgument = N3.frac (4798472379062467087) (1981100289843750000) := rfl
  have hInt10 : (1981100289843750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1981100289843750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4798472379062467087 : Int) * 1981100289843750000 = (4798472379062467087 : Int) * 1981100289843750000 := rfl
  have hBridge13 : (q11EdgeS004G015082P01U / q11EdgeS004G015082Y) = q11EdgeS004G015082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G015082P01LogK : Int := 2
def q11EdgeS004G015082P01LogDown : Rat := ((981025701323 : Rat) / 1099511627776)
def q11EdgeS004G015082P01LogUp : Rat := ((245256425331 : Rat) / 274877906944)
def q11EdgeS004G015082P01LogY : Rat := ((-118485926453 : Rat) / 2080537329099)
theorem q11EdgeS004G015082P01LogK_exact : logRed q11EdgeS004G015082P01LogArgument = q11EdgeS004G015082P01LogK := by
  have hBridge1 : q11EdgeS004G015082P01LogArgument = N3.frac (26950095531044403083535496145458265569) (7551265824655431111825406665006250000) := rfl
  have hInt2 : (7551265824655431111825406665006250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-682935026857877202147301163679843471 : Int) * 26950095531044403083535496145458265569 + (2437361449417125333882538231076285131 : Int) * 7551265824655431111825406665006250000 = 1 := rfl
  have hBridge4 : q11EdgeS004G015082P01LogArgument.num = (26950095531044403083535496145458265569 : Int) ∧ q11EdgeS004G015082P01LogArgument.den = (7551265824655431111825406665006250000 : Nat) := N3.canonical hInt2 (-682935026857877202147301163679843471) (2437361449417125333882538231076285131) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 124 ≤ 26950095531044403083535496145458265569 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (26950095531044403083535496145458265569 : Nat) < 2 ^ (124 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 26950095531044403083535496145458265569 = 124 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 122 ≤ 7551265824655431111825406665006250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (7551265824655431111825406665006250000 : Nat) < 2 ^ (122 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 7551265824655431111825406665006250000 = 122 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (7551265824655431111825406665006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (30205063298621724447301626660025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (26950095531044403083535496145458265569 : Int) * 1 * (30205063298621724447301626660025000000 : Int) = (26950095531044403083535496145458265569 : Int) * 7551265824655431111825406665006250000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS004G015082P01LogArgument / pow2z (2 : Int)) = N3.frac (26950095531044403083535496145458265569) (30205063298621724447301626660025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (30205063298621724447301626660025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30205063298621724447301626660024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (26950095531044403083535496145458265569 : Int) * 3 ≤ (4 : Int) * 30205063298621724447301626660025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 39969966601353688538600018203725203293 rfl
  have hBridge42 : (q11EdgeS004G015082P01LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (30205063298621724447301626660025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30205063298621724447301626660024999999 rfl
  have hInt45 : (2 : Int) * 30205063298621724447301626660025000000 ≤ (26950095531044403083535496145458265569 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20440159995889760356003235116324796707 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G015082P01LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (124 : Int) - 122 = 2 := rfl
  have he : (Nat.log2 q11EdgeS004G015082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G015082P01LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 26950095531044403083535496145458265569 : Int) - (Nat.log2 7551265824655431111825406665006250000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G015082P01LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS004G015082P01LogDown_exact : rdn (q11EdgeS004G015082P01LogArgument / pow2z q11EdgeS004G015082P01LogK) = q11EdgeS004G015082P01LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G015082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G015082P01LogK]
  have hBridge8 : pow2z q11EdgeS004G015082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G015082P01LogArgument = N3.frac (26950095531044403083535496145458265569) (7551265824655431111825406665006250000) := rfl
  have hInt10 : (7551265824655431111825406665006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (30205063298621724447301626660025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (26950095531044403083535496145458265569 : Int) * 1 * (30205063298621724447301626660025000000 : Int) = (26950095531044403083535496145458265569 : Int) * 7551265824655431111825406665006250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G015082P01LogArgument / pow2z q11EdgeS004G015082P01LogK) = N3.frac (26950095531044403083535496145458265569) (30205063298621724447301626660025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (30205063298621724447301626660025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (981025701323 : Int) * 30205063298621724447301626660025000000 ≤ (26950095531044403083535496145458265569 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21349770514654222898851531531809844544 rfl
  have hInt18 : (26950095531044403083535496145458265569 : Int) * 1099511627776 < ((981025701323 : Int)+1) * 30205063298621724447301626660025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8855292783967501548450095128215155455 rfl
  have hBridge19 : (rdn (q11EdgeS004G015082P01LogArgument / pow2z q11EdgeS004G015082P01LogK)) = N3.frac (981025701323) 1099511627776 := root129_rdn_cert (981025701323 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G015082P01LogDown = N3.frac (981025701323) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (981025701323 : Int) * 1099511627776 = (981025701323 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G015082P01LogArgument / pow2z q11EdgeS004G015082P01LogK)) = q11EdgeS004G015082P01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G015082P01LogUp_exact : rup (q11EdgeS004G015082P01LogArgument / pow2z q11EdgeS004G015082P01LogK) = q11EdgeS004G015082P01LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G015082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G015082P01LogK]
  have hBridge8 : pow2z q11EdgeS004G015082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G015082P01LogArgument = N3.frac (26950095531044403083535496145458265569) (7551265824655431111825406665006250000) := rfl
  have hInt10 : (7551265824655431111825406665006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (30205063298621724447301626660025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (26950095531044403083535496145458265569 : Int) * 1 * (30205063298621724447301626660025000000 : Int) = (26950095531044403083535496145458265569 : Int) * 7551265824655431111825406665006250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G015082P01LogArgument / pow2z q11EdgeS004G015082P01LogK) = N3.frac (26950095531044403083535496145458265569) (30205063298621724447301626660025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (30205063298621724447301626660025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((981025701324 : Int)-1) * 30205063298621724447301626660025000000 < (26950095531044403083535496145458265569 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21349770514654222898851531531809844543 rfl
  have hInt18 : (26950095531044403083535496145458265569 : Int) * 1099511627776 ≤ (981025701324 : Int) * 30205063298621724447301626660025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8855292783967501548450095128215155456 rfl
  have hBridge19 : (rup (q11EdgeS004G015082P01LogArgument / pow2z q11EdgeS004G015082P01LogK)) = N3.frac (981025701324) 1099511627776 := root129_rup_cert (981025701324 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G015082P01LogUp = N3.frac (245256425331) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (981025701324 : Int) * 274877906944 = (245256425331 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G015082P01LogArgument / pow2z q11EdgeS004G015082P01LogK)) = q11EdgeS004G015082P01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G015082P01LogY_exact : logCoordinate q11EdgeS004G015082P01LogDown = q11EdgeS004G015082P01LogY := by
  have hBridge1 : q11EdgeS004G015082P01LogDown = N3.frac (981025701323) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((981025701323 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-118485926453 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G015082P01LogDown - (1 : Rat)) = N3.frac (-118485926453) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((981025701323 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2080537329099 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G015082P01LogDown + (1 : Rat)) = N3.frac (2080537329099) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2080537329099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2080537329099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-118485926453 : Int) * 1099511627776 * (2080537329099 : Int) = (-118485926453 : Int) * 1099511627776 * (2080537329099 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G015082P01LogDown - (1 : Rat)) / (q11EdgeS004G015082P01LogDown + (1 : Rat))) = N3.frac (-118485926453) (2080537329099) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G015082P01LogDown = ((q11EdgeS004G015082P01LogDown - (1 : Rat)) / (q11EdgeS004G015082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G015082P01LogDown = N3.frac (-118485926453) (2080537329099) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G015082P01LogY = N3.frac (-118485926453) (2080537329099) := rfl
  have hInt23 : (2080537329099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2080537329099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-118485926453 : Int) * 2080537329099 = (-118485926453 : Int) * 2080537329099 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G015082P01LogDown = q11EdgeS004G015082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G015082P01LogH0 : Rat := ((195238188774797511614613927869917344172437445972689563410343944875793411365974298386650239151630947517294724510036420322986084 : Rat) / 195026936150243579935662155303625533490608298009244526983539583550864382676746130657124868949395509979658388581866295522071795)
def q11EdgeS004G015082P01LogH1 : Rat := ((15047646349709156068397022089729524388228115211809599225124169323073077444808753088634750169689112121 : Rat) / 45055060109845997531281673475234164650059483453030904738570749162913386870694463778723213797559390795)
def q11EdgeS004G015082P01LogH2 : Rat := ((2086555851771268561195999391244107020531695879545939314653324207916892266784 : Rat) / 10408605506359438871131887679763760139566196220952655083323202393892132509795)
def q11EdgeS004G015082P01LogH3 : Rat := ((68876413590013141194909069092389296458350206787885 : Rat) / 480918539772807525721815767528486883787287360285759)
def q11EdgeS004G015082P01LogH4 : Rat := ((1768197836608342165930396 : Rat) / 15871663785172802317889937)
def q11EdgeS004G015082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G015082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G015082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G015082P01LogP1 : Rat := ((14038914767425725161209 : Rat) / 4328635577774400632151801)
def q11EdgeS004G015082P01LogP2 : Rat := ((197091127847044102793942213259492429038341681 : Rat) / 18737085965174319183966848085525463004699507543601)
def q11EdgeS004G015082P01LogP3 : Rat := ((2766945545260459024189687775629435280999602306284366331985749052329 : Rat) / 81106016932670952242586137764392936152463866656773935714206771900458175401)
def q11EdgeS004G015082P01LogP4 : Rat := ((38844912676019883394207551246369955345171329295272035305860156854778898870736382501905761 : Rat) / 351078390466332448295701351755071412857606364569071984975875967503221196395021795678362704916047201)
def q11EdgeS004G015082P01LogP5 : Rat := ((545340418206738284479706565902060813091622335103791475141540029297588612775791397593960948238438003851450825049 : Rat) / 1519690411560339583914250560807471689537207516955152158313295456240501683195424394730843134670614363477857573365191913159001)
def q11EdgeS004G015082P01LogP6 : Rat := ((7655987650436698898341246554719495405101674346434393154352686377929281458454345207002363095959174368697795385914750663965521580324241 : Rat) / 6578185982682707220519959498886507580024482779204758644511925209330371362307586489661983758739954522123785337399121882543039428224605988498081510801)
theorem q11EdgeS004G015082P01LogH6_exact : hsum (q11EdgeS004G015082P01LogY ^ 2) 6 0 = q11EdgeS004G015082P01LogH6 := by
  have hBridge1 : q11EdgeS004G015082P01LogY = N3.frac (-118485926453) (2080537329099) := rfl
  have hInt2 : (2080537329099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2080537329099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4328635577774400632151801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-118485926453 : Int) * (-118485926453 : Int) * (4328635577774400632151801 : Int) = (14038914767425725161209 : Int) * 2080537329099 * 2080537329099 := rfl
  have hBridge6 : (q11EdgeS004G015082P01LogY * q11EdgeS004G015082P01LogY) = N3.frac (14038914767425725161209) (4328635577774400632151801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082P01LogY ^ 2) = (q11EdgeS004G015082P01LogY * q11EdgeS004G015082P01LogY) := pow_two q11EdgeS004G015082P01LogY
  have hBridge8 : (q11EdgeS004G015082P01LogY ^ 2) = N3.frac (14038914767425725161209) (4328635577774400632151801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G015082P01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G015082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G015082P01LogH5_exact : hsum (q11EdgeS004G015082P01LogY ^ 2) 5 1 = q11EdgeS004G015082P01LogH5 := by
  have hBridge1 : q11EdgeS004G015082P01LogY = N3.frac (-118485926453) (2080537329099) := rfl
  have hInt2 : (2080537329099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2080537329099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4328635577774400632151801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-118485926453 : Int) * (-118485926453 : Int) * (4328635577774400632151801 : Int) = (14038914767425725161209 : Int) * 2080537329099 * 2080537329099 := rfl
  have hBridge6 : (q11EdgeS004G015082P01LogY * q11EdgeS004G015082P01LogY) = N3.frac (14038914767425725161209) (4328635577774400632151801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082P01LogY ^ 2) = (q11EdgeS004G015082P01LogY * q11EdgeS004G015082P01LogY) := pow_two q11EdgeS004G015082P01LogY
  have hBridge8 : (q11EdgeS004G015082P01LogY ^ 2) = N3.frac (14038914767425725161209) (4328635577774400632151801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G015082P01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G015082P01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4328635577774400632151801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (14038914767425725161209 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4328635577774400632151801 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G015082P01LogY ^ 2) * q11EdgeS004G015082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G015082P01LogY ^ 2) * q11EdgeS004G015082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G015082P01LogY ^ 2) * q11EdgeS004G015082P01LogH6)) = q11EdgeS004G015082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G015082P01LogY ^ 2) 5 0 q11EdgeS004G015082P01LogH6 q11EdgeS004G015082P01LogH5 q11EdgeS004G015082P01LogH6_exact hBridge32
theorem q11EdgeS004G015082P01LogH4_exact : hsum (q11EdgeS004G015082P01LogY ^ 2) 4 2 = q11EdgeS004G015082P01LogH4 := by
  have hBridge1 : q11EdgeS004G015082P01LogY = N3.frac (-118485926453) (2080537329099) := rfl
  have hInt2 : (2080537329099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2080537329099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4328635577774400632151801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-118485926453 : Int) * (-118485926453 : Int) * (4328635577774400632151801 : Int) = (14038914767425725161209 : Int) * 2080537329099 * 2080537329099 := rfl
  have hBridge6 : (q11EdgeS004G015082P01LogY * q11EdgeS004G015082P01LogY) = N3.frac (14038914767425725161209) (4328635577774400632151801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082P01LogY ^ 2) = (q11EdgeS004G015082P01LogY * q11EdgeS004G015082P01LogY) := pow_two q11EdgeS004G015082P01LogY
  have hBridge8 : (q11EdgeS004G015082P01LogY ^ 2) = N3.frac (14038914767425725161209) (4328635577774400632151801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G015082P01LogH4 = N3.frac (1768197836608342165930396) (15871663785172802317889937) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G015082P01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4328635577774400632151801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (47614991355518406953669811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (14038914767425725161209 : Int) * (1 : Int) * (47614991355518406953669811 : Int) = (14038914767425725161209 : Int) * 4328635577774400632151801 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G015082P01LogY ^ 2) * q11EdgeS004G015082P01LogH5) = N3.frac (14038914767425725161209) (47614991355518406953669811) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (47614991355518406953669811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (15871663785172802317889937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 47614991355518406953669811 + (14038914767425725161209 : Int) * 9) * (15871663785172802317889937 : Int) = (1768197836608342165930396 : Int) * 9 * 47614991355518406953669811 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G015082P01LogY ^ 2) * q11EdgeS004G015082P01LogH5)) = N3.frac (1768197836608342165930396) (15871663785172802317889937) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (15871663785172802317889937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (15871663785172802317889937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1768197836608342165930396 : Int) * 15871663785172802317889937 = (1768197836608342165930396 : Int) * 15871663785172802317889937 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G015082P01LogY ^ 2) * q11EdgeS004G015082P01LogH5)) = q11EdgeS004G015082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G015082P01LogY ^ 2) 4 1 q11EdgeS004G015082P01LogH5 q11EdgeS004G015082P01LogH4 q11EdgeS004G015082P01LogH5_exact hBridge32
theorem q11EdgeS004G015082P01LogH3_exact : hsum (q11EdgeS004G015082P01LogY ^ 2) 3 3 = q11EdgeS004G015082P01LogH3 := by
  have hBridge1 : q11EdgeS004G015082P01LogY = N3.frac (-118485926453) (2080537329099) := rfl
  have hInt2 : (2080537329099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2080537329099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4328635577774400632151801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-118485926453 : Int) * (-118485926453 : Int) * (4328635577774400632151801 : Int) = (14038914767425725161209 : Int) * 2080537329099 * 2080537329099 := rfl
  have hBridge6 : (q11EdgeS004G015082P01LogY * q11EdgeS004G015082P01LogY) = N3.frac (14038914767425725161209) (4328635577774400632151801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082P01LogY ^ 2) = (q11EdgeS004G015082P01LogY * q11EdgeS004G015082P01LogY) := pow_two q11EdgeS004G015082P01LogY
  have hBridge8 : (q11EdgeS004G015082P01LogY ^ 2) = N3.frac (14038914767425725161209) (4328635577774400632151801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G015082P01LogH3 = N3.frac (68876413590013141194909069092389296458350206787885) (480918539772807525721815767528486883787287360285759) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G015082P01LogH4 = N3.frac (1768197836608342165930396) (15871663785172802317889937) := rfl
  have hInt19 : (4328635577774400632151801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (15871663785172802317889937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (68702648538972503674545109646926697683898194326537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (14038914767425725161209 : Int) * (1768197836608342165930396 : Int) * (68702648538972503674545109646926697683898194326537 : Int) = (24823578720091074337708492208942682064573208764 : Int) * 4328635577774400632151801 * 15871663785172802317889937 := rfl
  have hBridge23 : ((q11EdgeS004G015082P01LogY ^ 2) * q11EdgeS004G015082P01LogH4) = N3.frac (24823578720091074337708492208942682064573208764) (68702648538972503674545109646926697683898194326537) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (68702648538972503674545109646926697683898194326537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (480918539772807525721815767528486883787287360285759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 68702648538972503674545109646926697683898194326537 + (24823578720091074337708492208942682064573208764 : Int) * 7) * (480918539772807525721815767528486883787287360285759 : Int) = (68876413590013141194909069092389296458350206787885 : Int) * 7 * 68702648538972503674545109646926697683898194326537 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G015082P01LogY ^ 2) * q11EdgeS004G015082P01LogH4)) = N3.frac (68876413590013141194909069092389296458350206787885) (480918539772807525721815767528486883787287360285759) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (480918539772807525721815767528486883787287360285759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (480918539772807525721815767528486883787287360285759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (68876413590013141194909069092389296458350206787885 : Int) * 480918539772807525721815767528486883787287360285759 = (68876413590013141194909069092389296458350206787885 : Int) * 480918539772807525721815767528486883787287360285759 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G015082P01LogY ^ 2) * q11EdgeS004G015082P01LogH4)) = q11EdgeS004G015082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G015082P01LogY ^ 2) 3 2 q11EdgeS004G015082P01LogH4 q11EdgeS004G015082P01LogH3 q11EdgeS004G015082P01LogH4_exact hBridge32
theorem q11EdgeS004G015082P01LogH2_exact : hsum (q11EdgeS004G015082P01LogY ^ 2) 2 4 = q11EdgeS004G015082P01LogH2 := by
  have hBridge1 : q11EdgeS004G015082P01LogY = N3.frac (-118485926453) (2080537329099) := rfl
  have hInt2 : (2080537329099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2080537329099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4328635577774400632151801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-118485926453 : Int) * (-118485926453 : Int) * (4328635577774400632151801 : Int) = (14038914767425725161209 : Int) * 2080537329099 * 2080537329099 := rfl
  have hBridge6 : (q11EdgeS004G015082P01LogY * q11EdgeS004G015082P01LogY) = N3.frac (14038914767425725161209) (4328635577774400632151801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082P01LogY ^ 2) = (q11EdgeS004G015082P01LogY * q11EdgeS004G015082P01LogY) := pow_two q11EdgeS004G015082P01LogY
  have hBridge8 : (q11EdgeS004G015082P01LogY ^ 2) = N3.frac (14038914767425725161209) (4328635577774400632151801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G015082P01LogH2 = N3.frac (2086555851771268561195999391244107020531695879545939314653324207916892266784) (10408605506359438871131887679763760139566196220952655083323202393892132509795) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G015082P01LogH3 = N3.frac (68876413590013141194909069092389296458350206787885) (480918539772807525721815767528486883787287360285759) := rfl
  have hInt19 : (4328635577774400632151801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (480918539772807525721815767528486883787287360285759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2081721101271887774226377535952752027913239244190531016664640478778426501959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (14038914767425725161209 : Int) * (68876413590013141194909069092389296458350206787885 : Int) * (2081721101271887774226377535952752027913239244190531016664640478778426501959 : Int) = (966950099876157393924371058270998523691327071081659597736745827693152965 : Int) * 4328635577774400632151801 * 480918539772807525721815767528486883787287360285759 := rfl
  have hBridge23 : ((q11EdgeS004G015082P01LogY ^ 2) * q11EdgeS004G015082P01LogH3) = N3.frac (966950099876157393924371058270998523691327071081659597736745827693152965) (2081721101271887774226377535952752027913239244190531016664640478778426501959) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2081721101271887774226377535952752027913239244190531016664640478778426501959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (10408605506359438871131887679763760139566196220952655083323202393892132509795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2081721101271887774226377535952752027913239244190531016664640478778426501959 + (966950099876157393924371058270998523691327071081659597736745827693152965 : Int) * 5) * (10408605506359438871131887679763760139566196220952655083323202393892132509795 : Int) = (2086555851771268561195999391244107020531695879545939314653324207916892266784 : Int) * 5 * 2081721101271887774226377535952752027913239244190531016664640478778426501959 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G015082P01LogY ^ 2) * q11EdgeS004G015082P01LogH3)) = N3.frac (2086555851771268561195999391244107020531695879545939314653324207916892266784) (10408605506359438871131887679763760139566196220952655083323202393892132509795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10408605506359438871131887679763760139566196220952655083323202393892132509795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10408605506359438871131887679763760139566196220952655083323202393892132509795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2086555851771268561195999391244107020531695879545939314653324207916892266784 : Int) * 10408605506359438871131887679763760139566196220952655083323202393892132509795 = (2086555851771268561195999391244107020531695879545939314653324207916892266784 : Int) * 10408605506359438871131887679763760139566196220952655083323202393892132509795 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G015082P01LogY ^ 2) * q11EdgeS004G015082P01LogH3)) = q11EdgeS004G015082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G015082P01LogY ^ 2) 2 3 q11EdgeS004G015082P01LogH3 q11EdgeS004G015082P01LogH2 q11EdgeS004G015082P01LogH3_exact hBridge32
theorem q11EdgeS004G015082P01LogH1_exact : hsum (q11EdgeS004G015082P01LogY ^ 2) 1 5 = q11EdgeS004G015082P01LogH1 := by
  have hBridge1 : q11EdgeS004G015082P01LogY = N3.frac (-118485926453) (2080537329099) := rfl
  have hInt2 : (2080537329099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2080537329099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4328635577774400632151801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-118485926453 : Int) * (-118485926453 : Int) * (4328635577774400632151801 : Int) = (14038914767425725161209 : Int) * 2080537329099 * 2080537329099 := rfl
  have hBridge6 : (q11EdgeS004G015082P01LogY * q11EdgeS004G015082P01LogY) = N3.frac (14038914767425725161209) (4328635577774400632151801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082P01LogY ^ 2) = (q11EdgeS004G015082P01LogY * q11EdgeS004G015082P01LogY) := pow_two q11EdgeS004G015082P01LogY
  have hBridge8 : (q11EdgeS004G015082P01LogY ^ 2) = N3.frac (14038914767425725161209) (4328635577774400632151801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G015082P01LogH1 = N3.frac (15047646349709156068397022089729524388228115211809599225124169323073077444808753088634750169689112121) (45055060109845997531281673475234164650059483453030904738570749162913386870694463778723213797559390795) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G015082P01LogH2 = N3.frac (2086555851771268561195999391244107020531695879545939314653324207916892266784) (10408605506359438871131887679763760139566196220952655083323202393892132509795) := rfl
  have hInt19 : (4328635577774400632151801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10408605506359438871131887679763760139566196220952655083323202393892132509795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (45055060109845997531281673475234164650059483453030904738570749162913386870694463778723213797559390795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (14038914767425725161209 : Int) * (2086555851771268561195999391244107020531695879545939314653324207916892266784 : Int) * (45055060109845997531281673475234164650059483453030904738570749162913386870694463778723213797559390795 : Int) = (29292979760490224636464264651469504874954060799297645600586268768615154577265162393678903835981856 : Int) * 4328635577774400632151801 * 10408605506359438871131887679763760139566196220952655083323202393892132509795 := rfl
  have hBridge23 : ((q11EdgeS004G015082P01LogY ^ 2) * q11EdgeS004G015082P01LogH2) = N3.frac (29292979760490224636464264651469504874954060799297645600586268768615154577265162393678903835981856) (45055060109845997531281673475234164650059483453030904738570749162913386870694463778723213797559390795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (45055060109845997531281673475234164650059483453030904738570749162913386870694463778723213797559390795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (45055060109845997531281673475234164650059483453030904738570749162913386870694463778723213797559390795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 45055060109845997531281673475234164650059483453030904738570749162913386870694463778723213797559390795 + (29292979760490224636464264651469504874954060799297645600586268768615154577265162393678903835981856 : Int) * 3) * (45055060109845997531281673475234164650059483453030904738570749162913386870694463778723213797559390795 : Int) = (15047646349709156068397022089729524388228115211809599225124169323073077444808753088634750169689112121 : Int) * 3 * 45055060109845997531281673475234164650059483453030904738570749162913386870694463778723213797559390795 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G015082P01LogY ^ 2) * q11EdgeS004G015082P01LogH2)) = N3.frac (15047646349709156068397022089729524388228115211809599225124169323073077444808753088634750169689112121) (45055060109845997531281673475234164650059483453030904738570749162913386870694463778723213797559390795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (45055060109845997531281673475234164650059483453030904738570749162913386870694463778723213797559390795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (45055060109845997531281673475234164650059483453030904738570749162913386870694463778723213797559390795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (15047646349709156068397022089729524388228115211809599225124169323073077444808753088634750169689112121 : Int) * 45055060109845997531281673475234164650059483453030904738570749162913386870694463778723213797559390795 = (15047646349709156068397022089729524388228115211809599225124169323073077444808753088634750169689112121 : Int) * 45055060109845997531281673475234164650059483453030904738570749162913386870694463778723213797559390795 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G015082P01LogY ^ 2) * q11EdgeS004G015082P01LogH2)) = q11EdgeS004G015082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G015082P01LogY ^ 2) 1 4 q11EdgeS004G015082P01LogH2 q11EdgeS004G015082P01LogH1 q11EdgeS004G015082P01LogH2_exact hBridge32
theorem q11EdgeS004G015082P01LogH0_exact : hsum (q11EdgeS004G015082P01LogY ^ 2) 0 6 = q11EdgeS004G015082P01LogH0 := by
  have hBridge1 : q11EdgeS004G015082P01LogY = N3.frac (-118485926453) (2080537329099) := rfl
  have hInt2 : (2080537329099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2080537329099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4328635577774400632151801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-118485926453 : Int) * (-118485926453 : Int) * (4328635577774400632151801 : Int) = (14038914767425725161209 : Int) * 2080537329099 * 2080537329099 := rfl
  have hBridge6 : (q11EdgeS004G015082P01LogY * q11EdgeS004G015082P01LogY) = N3.frac (14038914767425725161209) (4328635577774400632151801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082P01LogY ^ 2) = (q11EdgeS004G015082P01LogY * q11EdgeS004G015082P01LogY) := pow_two q11EdgeS004G015082P01LogY
  have hBridge8 : (q11EdgeS004G015082P01LogY ^ 2) = N3.frac (14038914767425725161209) (4328635577774400632151801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G015082P01LogH0 = N3.frac (195238188774797511614613927869917344172437445972689563410343944875793411365974298386650239151630947517294724510036420322986084) (195026936150243579935662155303625533490608298009244526983539583550864382676746130657124868949395509979658388581866295522071795) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G015082P01LogH1 = N3.frac (15047646349709156068397022089729524388228115211809599225124169323073077444808753088634750169689112121) (45055060109845997531281673475234164650059483453030904738570749162913386870694463778723213797559390795) := rfl
  have hInt19 : (4328635577774400632151801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (45055060109845997531281673475234164650059483453030904738570749162913386870694463778723213797559390795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (195026936150243579935662155303625533490608298009244526983539583550864382676746130657124868949395509979658388581866295522071795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (14038914767425725161209 : Int) * (15047646349709156068397022089729524388228115211809599225124169323073077444808753088634750169689112121 : Int) * (195026936150243579935662155303625533490608298009244526983539583550864382676746130657124868949395509979658388581866295522071795 : Int) = (211252624553931678951772566291810681829147963445036426804361324929028689228167729525370202235437537636335928170124800914289 : Int) * 4328635577774400632151801 * 45055060109845997531281673475234164650059483453030904738570749162913386870694463778723213797559390795 := rfl
  have hBridge23 : ((q11EdgeS004G015082P01LogY ^ 2) * q11EdgeS004G015082P01LogH1) = N3.frac (211252624553931678951772566291810681829147963445036426804361324929028689228167729525370202235437537636335928170124800914289) (195026936150243579935662155303625533490608298009244526983539583550864382676746130657124868949395509979658388581866295522071795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (195026936150243579935662155303625533490608298009244526983539583550864382676746130657124868949395509979658388581866295522071795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (195026936150243579935662155303625533490608298009244526983539583550864382676746130657124868949395509979658388581866295522071795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 195026936150243579935662155303625533490608298009244526983539583550864382676746130657124868949395509979658388581866295522071795 + (211252624553931678951772566291810681829147963445036426804361324929028689228167729525370202235437537636335928170124800914289 : Int) * 1) * (195026936150243579935662155303625533490608298009244526983539583550864382676746130657124868949395509979658388581866295522071795 : Int) = (195238188774797511614613927869917344172437445972689563410343944875793411365974298386650239151630947517294724510036420322986084 : Int) * 1 * 195026936150243579935662155303625533490608298009244526983539583550864382676746130657124868949395509979658388581866295522071795 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G015082P01LogY ^ 2) * q11EdgeS004G015082P01LogH1)) = N3.frac (195238188774797511614613927869917344172437445972689563410343944875793411365974298386650239151630947517294724510036420322986084) (195026936150243579935662155303625533490608298009244526983539583550864382676746130657124868949395509979658388581866295522071795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (195026936150243579935662155303625533490608298009244526983539583550864382676746130657124868949395509979658388581866295522071795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (195026936150243579935662155303625533490608298009244526983539583550864382676746130657124868949395509979658388581866295522071795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (195238188774797511614613927869917344172437445972689563410343944875793411365974298386650239151630947517294724510036420322986084 : Int) * 195026936150243579935662155303625533490608298009244526983539583550864382676746130657124868949395509979658388581866295522071795 = (195238188774797511614613927869917344172437445972689563410343944875793411365974298386650239151630947517294724510036420322986084 : Int) * 195026936150243579935662155303625533490608298009244526983539583550864382676746130657124868949395509979658388581866295522071795 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G015082P01LogY ^ 2) * q11EdgeS004G015082P01LogH1)) = q11EdgeS004G015082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G015082P01LogY ^ 2) 0 5 q11EdgeS004G015082P01LogH1 q11EdgeS004G015082P01LogH0 q11EdgeS004G015082P01LogH1_exact hBridge32
theorem q11EdgeS004G015082P01LogP0_exact : (q11EdgeS004G015082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G015082P01LogP0 := by
  have hBridge1 : q11EdgeS004G015082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G015082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G015082P01LogP1_exact : (q11EdgeS004G015082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G015082P01LogP1 := by
  have hBridge1 : q11EdgeS004G015082P01LogP1 = N3.frac (14038914767425725161209) (4328635577774400632151801) := rfl
  have hBridge2 : q11EdgeS004G015082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G015082P01LogY = N3.frac (-118485926453) (2080537329099) := rfl
  have hInt4 : (2080537329099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2080537329099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4328635577774400632151801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-118485926453 : Int) * (-118485926453 : Int) * (4328635577774400632151801 : Int) = (14038914767425725161209 : Int) * 2080537329099 * 2080537329099 := rfl
  have hBridge8 : (q11EdgeS004G015082P01LogY * q11EdgeS004G015082P01LogY) = N3.frac (14038914767425725161209) (4328635577774400632151801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G015082P01LogY ^ 2) = (q11EdgeS004G015082P01LogY * q11EdgeS004G015082P01LogY) := pow_two q11EdgeS004G015082P01LogY
  have hBridge10 : (q11EdgeS004G015082P01LogY ^ 2) = N3.frac (14038914767425725161209) (4328635577774400632151801) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4328635577774400632151801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4328635577774400632151801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (14038914767425725161209 : Int) * (4328635577774400632151801 : Int) = (14038914767425725161209 : Int) * 1 * 4328635577774400632151801 := rfl
  have hBridge15 : (q11EdgeS004G015082P01LogP0 * (q11EdgeS004G015082P01LogY ^ 2)) = N3.frac (14038914767425725161209) (4328635577774400632151801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4328635577774400632151801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4328635577774400632151801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14038914767425725161209 : Int) * 4328635577774400632151801 = (14038914767425725161209 : Int) * 4328635577774400632151801 := rfl
  have hBridge19 : (q11EdgeS004G015082P01LogP0 * (q11EdgeS004G015082P01LogY ^ 2)) = q11EdgeS004G015082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G015082P01LogY ^ 2) 0 q11EdgeS004G015082P01LogP0 q11EdgeS004G015082P01LogP1 q11EdgeS004G015082P01LogP0_exact hBridge19
theorem q11EdgeS004G015082P01LogP2_exact : (q11EdgeS004G015082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G015082P01LogP2 := by
  have hBridge1 : q11EdgeS004G015082P01LogP2 = N3.frac (197091127847044102793942213259492429038341681) (18737085965174319183966848085525463004699507543601) := rfl
  have hBridge2 : q11EdgeS004G015082P01LogP1 = N3.frac (14038914767425725161209) (4328635577774400632151801) := rfl
  have hBridge3 : q11EdgeS004G015082P01LogY = N3.frac (-118485926453) (2080537329099) := rfl
  have hInt4 : (2080537329099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2080537329099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4328635577774400632151801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-118485926453 : Int) * (-118485926453 : Int) * (4328635577774400632151801 : Int) = (14038914767425725161209 : Int) * 2080537329099 * 2080537329099 := rfl
  have hBridge8 : (q11EdgeS004G015082P01LogY * q11EdgeS004G015082P01LogY) = N3.frac (14038914767425725161209) (4328635577774400632151801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G015082P01LogY ^ 2) = (q11EdgeS004G015082P01LogY * q11EdgeS004G015082P01LogY) := pow_two q11EdgeS004G015082P01LogY
  have hBridge10 : (q11EdgeS004G015082P01LogY ^ 2) = N3.frac (14038914767425725161209) (4328635577774400632151801) := hBridge9.trans hBridge8
  have hInt11 : (4328635577774400632151801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4328635577774400632151801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (18737085965174319183966848085525463004699507543601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14038914767425725161209 : Int) * (14038914767425725161209 : Int) * (18737085965174319183966848085525463004699507543601 : Int) = (197091127847044102793942213259492429038341681 : Int) * 4328635577774400632151801 * 4328635577774400632151801 := rfl
  have hBridge15 : (q11EdgeS004G015082P01LogP1 * (q11EdgeS004G015082P01LogY ^ 2)) = N3.frac (197091127847044102793942213259492429038341681) (18737085965174319183966848085525463004699507543601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (18737085965174319183966848085525463004699507543601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (18737085965174319183966848085525463004699507543601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (197091127847044102793942213259492429038341681 : Int) * 18737085965174319183966848085525463004699507543601 = (197091127847044102793942213259492429038341681 : Int) * 18737085965174319183966848085525463004699507543601 := rfl
  have hBridge19 : (q11EdgeS004G015082P01LogP1 * (q11EdgeS004G015082P01LogY ^ 2)) = q11EdgeS004G015082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G015082P01LogY ^ 2) 1 q11EdgeS004G015082P01LogP1 q11EdgeS004G015082P01LogP2 q11EdgeS004G015082P01LogP1_exact hBridge19
theorem q11EdgeS004G015082P01LogP3_exact : (q11EdgeS004G015082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G015082P01LogP3 := by
  have hBridge1 : q11EdgeS004G015082P01LogP3 = N3.frac (2766945545260459024189687775629435280999602306284366331985749052329) (81106016932670952242586137764392936152463866656773935714206771900458175401) := rfl
  have hBridge2 : q11EdgeS004G015082P01LogP2 = N3.frac (197091127847044102793942213259492429038341681) (18737085965174319183966848085525463004699507543601) := rfl
  have hBridge3 : q11EdgeS004G015082P01LogY = N3.frac (-118485926453) (2080537329099) := rfl
  have hInt4 : (2080537329099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2080537329099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4328635577774400632151801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-118485926453 : Int) * (-118485926453 : Int) * (4328635577774400632151801 : Int) = (14038914767425725161209 : Int) * 2080537329099 * 2080537329099 := rfl
  have hBridge8 : (q11EdgeS004G015082P01LogY * q11EdgeS004G015082P01LogY) = N3.frac (14038914767425725161209) (4328635577774400632151801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G015082P01LogY ^ 2) = (q11EdgeS004G015082P01LogY * q11EdgeS004G015082P01LogY) := pow_two q11EdgeS004G015082P01LogY
  have hBridge10 : (q11EdgeS004G015082P01LogY ^ 2) = N3.frac (14038914767425725161209) (4328635577774400632151801) := hBridge9.trans hBridge8
  have hInt11 : (18737085965174319183966848085525463004699507543601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4328635577774400632151801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (81106016932670952242586137764392936152463866656773935714206771900458175401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (197091127847044102793942213259492429038341681 : Int) * (14038914767425725161209 : Int) * (81106016932670952242586137764392936152463866656773935714206771900458175401 : Int) = (2766945545260459024189687775629435280999602306284366331985749052329 : Int) * 18737085965174319183966848085525463004699507543601 * 4328635577774400632151801 := rfl
  have hBridge15 : (q11EdgeS004G015082P01LogP2 * (q11EdgeS004G015082P01LogY ^ 2)) = N3.frac (2766945545260459024189687775629435280999602306284366331985749052329) (81106016932670952242586137764392936152463866656773935714206771900458175401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (81106016932670952242586137764392936152463866656773935714206771900458175401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (81106016932670952242586137764392936152463866656773935714206771900458175401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2766945545260459024189687775629435280999602306284366331985749052329 : Int) * 81106016932670952242586137764392936152463866656773935714206771900458175401 = (2766945545260459024189687775629435280999602306284366331985749052329 : Int) * 81106016932670952242586137764392936152463866656773935714206771900458175401 := rfl
  have hBridge19 : (q11EdgeS004G015082P01LogP2 * (q11EdgeS004G015082P01LogY ^ 2)) = q11EdgeS004G015082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G015082P01LogY ^ 2) 2 q11EdgeS004G015082P01LogP2 q11EdgeS004G015082P01LogP3 q11EdgeS004G015082P01LogP2_exact hBridge19
theorem q11EdgeS004G015082P01LogP4_exact : (q11EdgeS004G015082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G015082P01LogP4 := by
  have hBridge1 : q11EdgeS004G015082P01LogP4 = N3.frac (38844912676019883394207551246369955345171329295272035305860156854778898870736382501905761) (351078390466332448295701351755071412857606364569071984975875967503221196395021795678362704916047201) := rfl
  have hBridge2 : q11EdgeS004G015082P01LogP3 = N3.frac (2766945545260459024189687775629435280999602306284366331985749052329) (81106016932670952242586137764392936152463866656773935714206771900458175401) := rfl
  have hBridge3 : q11EdgeS004G015082P01LogY = N3.frac (-118485926453) (2080537329099) := rfl
  have hInt4 : (2080537329099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2080537329099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4328635577774400632151801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-118485926453 : Int) * (-118485926453 : Int) * (4328635577774400632151801 : Int) = (14038914767425725161209 : Int) * 2080537329099 * 2080537329099 := rfl
  have hBridge8 : (q11EdgeS004G015082P01LogY * q11EdgeS004G015082P01LogY) = N3.frac (14038914767425725161209) (4328635577774400632151801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G015082P01LogY ^ 2) = (q11EdgeS004G015082P01LogY * q11EdgeS004G015082P01LogY) := pow_two q11EdgeS004G015082P01LogY
  have hBridge10 : (q11EdgeS004G015082P01LogY ^ 2) = N3.frac (14038914767425725161209) (4328635577774400632151801) := hBridge9.trans hBridge8
  have hInt11 : (81106016932670952242586137764392936152463866656773935714206771900458175401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4328635577774400632151801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (351078390466332448295701351755071412857606364569071984975875967503221196395021795678362704916047201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2766945545260459024189687775629435280999602306284366331985749052329 : Int) * (14038914767425725161209 : Int) * (351078390466332448295701351755071412857606364569071984975875967503221196395021795678362704916047201 : Int) = (38844912676019883394207551246369955345171329295272035305860156854778898870736382501905761 : Int) * 81106016932670952242586137764392936152463866656773935714206771900458175401 * 4328635577774400632151801 := rfl
  have hBridge15 : (q11EdgeS004G015082P01LogP3 * (q11EdgeS004G015082P01LogY ^ 2)) = N3.frac (38844912676019883394207551246369955345171329295272035305860156854778898870736382501905761) (351078390466332448295701351755071412857606364569071984975875967503221196395021795678362704916047201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (351078390466332448295701351755071412857606364569071984975875967503221196395021795678362704916047201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (351078390466332448295701351755071412857606364569071984975875967503221196395021795678362704916047201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (38844912676019883394207551246369955345171329295272035305860156854778898870736382501905761 : Int) * 351078390466332448295701351755071412857606364569071984975875967503221196395021795678362704916047201 = (38844912676019883394207551246369955345171329295272035305860156854778898870736382501905761 : Int) * 351078390466332448295701351755071412857606364569071984975875967503221196395021795678362704916047201 := rfl
  have hBridge19 : (q11EdgeS004G015082P01LogP3 * (q11EdgeS004G015082P01LogY ^ 2)) = q11EdgeS004G015082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G015082P01LogY ^ 2) 3 q11EdgeS004G015082P01LogP3 q11EdgeS004G015082P01LogP4 q11EdgeS004G015082P01LogP3_exact hBridge19
theorem q11EdgeS004G015082P01LogP5_exact : (q11EdgeS004G015082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G015082P01LogP5 := by
  have hBridge1 : q11EdgeS004G015082P01LogP5 = N3.frac (545340418206738284479706565902060813091622335103791475141540029297588612775791397593960948238438003851450825049) (1519690411560339583914250560807471689537207516955152158313295456240501683195424394730843134670614363477857573365191913159001) := rfl
  have hBridge2 : q11EdgeS004G015082P01LogP4 = N3.frac (38844912676019883394207551246369955345171329295272035305860156854778898870736382501905761) (351078390466332448295701351755071412857606364569071984975875967503221196395021795678362704916047201) := rfl
  have hBridge3 : q11EdgeS004G015082P01LogY = N3.frac (-118485926453) (2080537329099) := rfl
  have hInt4 : (2080537329099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2080537329099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4328635577774400632151801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-118485926453 : Int) * (-118485926453 : Int) * (4328635577774400632151801 : Int) = (14038914767425725161209 : Int) * 2080537329099 * 2080537329099 := rfl
  have hBridge8 : (q11EdgeS004G015082P01LogY * q11EdgeS004G015082P01LogY) = N3.frac (14038914767425725161209) (4328635577774400632151801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G015082P01LogY ^ 2) = (q11EdgeS004G015082P01LogY * q11EdgeS004G015082P01LogY) := pow_two q11EdgeS004G015082P01LogY
  have hBridge10 : (q11EdgeS004G015082P01LogY ^ 2) = N3.frac (14038914767425725161209) (4328635577774400632151801) := hBridge9.trans hBridge8
  have hInt11 : (351078390466332448295701351755071412857606364569071984975875967503221196395021795678362704916047201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4328635577774400632151801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1519690411560339583914250560807471689537207516955152158313295456240501683195424394730843134670614363477857573365191913159001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (38844912676019883394207551246369955345171329295272035305860156854778898870736382501905761 : Int) * (14038914767425725161209 : Int) * (1519690411560339583914250560807471689537207516955152158313295456240501683195424394730843134670614363477857573365191913159001 : Int) = (545340418206738284479706565902060813091622335103791475141540029297588612775791397593960948238438003851450825049 : Int) * 351078390466332448295701351755071412857606364569071984975875967503221196395021795678362704916047201 * 4328635577774400632151801 := rfl
  have hBridge15 : (q11EdgeS004G015082P01LogP4 * (q11EdgeS004G015082P01LogY ^ 2)) = N3.frac (545340418206738284479706565902060813091622335103791475141540029297588612775791397593960948238438003851450825049) (1519690411560339583914250560807471689537207516955152158313295456240501683195424394730843134670614363477857573365191913159001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1519690411560339583914250560807471689537207516955152158313295456240501683195424394730843134670614363477857573365191913159001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1519690411560339583914250560807471689537207516955152158313295456240501683195424394730843134670614363477857573365191913159001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (545340418206738284479706565902060813091622335103791475141540029297588612775791397593960948238438003851450825049 : Int) * 1519690411560339583914250560807471689537207516955152158313295456240501683195424394730843134670614363477857573365191913159001 = (545340418206738284479706565902060813091622335103791475141540029297588612775791397593960948238438003851450825049 : Int) * 1519690411560339583914250560807471689537207516955152158313295456240501683195424394730843134670614363477857573365191913159001 := rfl
  have hBridge19 : (q11EdgeS004G015082P01LogP4 * (q11EdgeS004G015082P01LogY ^ 2)) = q11EdgeS004G015082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G015082P01LogY ^ 2) 4 q11EdgeS004G015082P01LogP4 q11EdgeS004G015082P01LogP5 q11EdgeS004G015082P01LogP4_exact hBridge19
theorem q11EdgeS004G015082P01LogP6_exact : (q11EdgeS004G015082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G015082P01LogP6 := by
  have hBridge1 : q11EdgeS004G015082P01LogP6 = N3.frac (7655987650436698898341246554719495405101674346434393154352686377929281458454345207002363095959174368697795385914750663965521580324241) (6578185982682707220519959498886507580024482779204758644511925209330371362307586489661983758739954522123785337399121882543039428224605988498081510801) := rfl
  have hBridge2 : q11EdgeS004G015082P01LogP5 = N3.frac (545340418206738284479706565902060813091622335103791475141540029297588612775791397593960948238438003851450825049) (1519690411560339583914250560807471689537207516955152158313295456240501683195424394730843134670614363477857573365191913159001) := rfl
  have hBridge3 : q11EdgeS004G015082P01LogY = N3.frac (-118485926453) (2080537329099) := rfl
  have hInt4 : (2080537329099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2080537329099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4328635577774400632151801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-118485926453 : Int) * (-118485926453 : Int) * (4328635577774400632151801 : Int) = (14038914767425725161209 : Int) * 2080537329099 * 2080537329099 := rfl
  have hBridge8 : (q11EdgeS004G015082P01LogY * q11EdgeS004G015082P01LogY) = N3.frac (14038914767425725161209) (4328635577774400632151801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G015082P01LogY ^ 2) = (q11EdgeS004G015082P01LogY * q11EdgeS004G015082P01LogY) := pow_two q11EdgeS004G015082P01LogY
  have hBridge10 : (q11EdgeS004G015082P01LogY ^ 2) = N3.frac (14038914767425725161209) (4328635577774400632151801) := hBridge9.trans hBridge8
  have hInt11 : (1519690411560339583914250560807471689537207516955152158313295456240501683195424394730843134670614363477857573365191913159001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4328635577774400632151801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6578185982682707220519959498886507580024482779204758644511925209330371362307586489661983758739954522123785337399121882543039428224605988498081510801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (545340418206738284479706565902060813091622335103791475141540029297588612775791397593960948238438003851450825049 : Int) * (14038914767425725161209 : Int) * (6578185982682707220519959498886507580024482779204758644511925209330371362307586489661983758739954522123785337399121882543039428224605988498081510801 : Int) = (7655987650436698898341246554719495405101674346434393154352686377929281458454345207002363095959174368697795385914750663965521580324241 : Int) * 1519690411560339583914250560807471689537207516955152158313295456240501683195424394730843134670614363477857573365191913159001 * 4328635577774400632151801 := rfl
  have hBridge15 : (q11EdgeS004G015082P01LogP5 * (q11EdgeS004G015082P01LogY ^ 2)) = N3.frac (7655987650436698898341246554719495405101674346434393154352686377929281458454345207002363095959174368697795385914750663965521580324241) (6578185982682707220519959498886507580024482779204758644511925209330371362307586489661983758739954522123785337399121882543039428224605988498081510801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6578185982682707220519959498886507580024482779204758644511925209330371362307586489661983758739954522123785337399121882543039428224605988498081510801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6578185982682707220519959498886507580024482779204758644511925209330371362307586489661983758739954522123785337399121882543039428224605988498081510801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7655987650436698898341246554719495405101674346434393154352686377929281458454345207002363095959174368697795385914750663965521580324241 : Int) * 6578185982682707220519959498886507580024482779204758644511925209330371362307586489661983758739954522123785337399121882543039428224605988498081510801 = (7655987650436698898341246554719495405101674346434393154352686377929281458454345207002363095959174368697795385914750663965521580324241 : Int) * 6578185982682707220519959498886507580024482779204758644511925209330371362307586489661983758739954522123785337399121882543039428224605988498081510801 := rfl
  have hBridge19 : (q11EdgeS004G015082P01LogP5 * (q11EdgeS004G015082P01LogY ^ 2)) = q11EdgeS004G015082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G015082P01LogY ^ 2) 5 q11EdgeS004G015082P01LogP5 q11EdgeS004G015082P01LogP6 q11EdgeS004G015082P01LogP5_exact hBridge19
def q11EdgeS004G015082P01LogPositive : QI := ⟨((349719363817 : Rat) / 274877906944), ((1398877455271 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G015082P01LogPositive_exact : logPos q11EdgeS004G015082P01LogArgument q11EdgeS004G015082P01LogK = q11EdgeS004G015082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G015082P01LogArgument q11EdgeS004G015082P01LogK q11EdgeS004G015082P01LogDown q11EdgeS004G015082P01LogUp q11EdgeS004G015082P01LogY q11EdgeS004G015082P01LogH0 q11EdgeS004G015082P01LogP6 q11EdgeS004G015082P01LogPositive
    q11EdgeS004G015082P01LogDown_exact q11EdgeS004G015082P01LogUp_exact q11EdgeS004G015082P01LogY_exact q11EdgeS004G015082P01LogH0_exact q11EdgeS004G015082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G015082P01LogDown = N3.frac (981025701323) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G015082P01LogUp = N3.frac (245256425331) (274877906944) := rfl
  have hBridge6 : q11EdgeS004G015082P01LogY = N3.frac (-118485926453) (2080537329099) := rfl
  have hBridge7 : q11EdgeS004G015082P01LogH0 = N3.frac (195238188774797511614613927869917344172437445972689563410343944875793411365974298386650239151630947517294724510036420322986084) (195026936150243579935662155303625533490608298009244526983539583550864382676746130657124868949395509979658388581866295522071795) := rfl
  have hBridge8 : q11EdgeS004G015082P01LogP6 = N3.frac (7655987650436698898341246554719495405101674346434393154352686377929281458454345207002363095959174368697795385914750663965521580324241) (6578185982682707220519959498886507580024482779204758644511925209330371362307586489661983758739954522123785337399121882543039428224605988498081510801) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (981025701323 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 981025701322 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G015082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2080537329099 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2080537329098 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-118485926453 : Int) * 1 < (0 : Int) * 2080537329099 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 118485926452 rfl
  have hBridge16 : q11EdgeS004G015082P01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G015082P01LogY) = N3.frac (118485926453) (2080537329099) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-118485926453) (2080537329099))
  have hInt18 : (2080537329099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (195026936150243579935662155303625533490608298009244526983539583550864382676746130657124868949395509979658388581866295522071795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (405760820840388987177614646855418804839809162740959846981117080298058137147046838973457456598505732523661463600546380790220676172220662705 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-118485926453 : Int) * (195238188774797511614613927869917344172437445972689563410343944875793411365974298386650239151630947517294724510036420322986084 : Int) * (405760820840388987177614646855418804839809162740959846981117080298058137147046838973457456598505732523661463600546380790220676172220662705 : Int) = (-23132977675987588141136559137584473392804511373263256656838692511987144359130804985328916793155005562532885673821071758740723654166480052 : Int) * 2080537329099 * 195026936150243579935662155303625533490608298009244526983539583550864382676746130657124868949395509979658388581866295522071795 := rfl
  have hBridge22 : (q11EdgeS004G015082P01LogY * q11EdgeS004G015082P01LogH0) = N3.frac (-23132977675987588141136559137584473392804511373263256656838692511987144359130804985328916793155005562532885673821071758740723654166480052) (405760820840388987177614646855418804839809162740959846981117080298058137147046838973457456598505732523661463600546380790220676172220662705) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (405760820840388987177614646855418804839809162740959846981117080298058137147046838973457456598505732523661463600546380790220676172220662705 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (405760820840388987177614646855418804839809162740959846981117080298058137147046838973457456598505732523661463600546380790220676172220662705 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-23132977675987588141136559137584473392804511373263256656838692511987144359130804985328916793155005562532885673821071758740723654166480052 : Int) * (405760820840388987177614646855418804839809162740959846981117080298058137147046838973457456598505732523661463600546380790220676172220662705 : Int) = (-46265955351975176282273118275168946785609022746526513313677385023974288718261609970657833586310011125065771347642143517481447308332960104 : Int) * 1 * 405760820840388987177614646855418804839809162740959846981117080298058137147046838973457456598505732523661463600546380790220676172220662705 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G015082P01LogY * q11EdgeS004G015082P01LogH0)) = N3.frac (-46265955351975176282273118275168946785609022746526513313677385023974288718261609970657833586310011125065771347642143517481447308332960104) (405760820840388987177614646855418804839809162740959846981117080298058137147046838973457456598505732523661463600546380790220676172220662705) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2080537329099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (6578185982682707220519959498886507580024482779204758644511925209330371362307586489661983758739954522123785337399121882543039428224605988498081510801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13686161494727160347355198541832988945072155406475589089483772489474657308437224036506280864726741779156147250931987596854060045911869858781439220967507260098299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (118485926453 : Int) * (7655987650436698898341246554719495405101674346434393154352686377929281458454345207002363095959174368697795385914750663965521580324241 : Int) * (13686161494727160347355198541832988945072155406475589089483772489474657308437224036506280864726741779156147250931987596854060045911869858781439220967507260098299 : Int) = (907126789674718979000967062978833772614148427598782350076319074998303805321558121255155054385020115740129689478737899298451707294082351019047173 : Int) * 2080537329099 * 6578185982682707220519959498886507580024482779204758644511925209330371362307586489661983758739954522123785337399121882543039428224605988498081510801 := rfl
  have hBridge32 : ((-q11EdgeS004G015082P01LogY) * q11EdgeS004G015082P01LogP6) = N3.frac (907126789674718979000967062978833772614148427598782350076319074998303805321558121255155054385020115740129689478737899298451707294082351019047173) (13686161494727160347355198541832988945072155406475589089483772489474657308437224036506280864726741779156147250931987596854060045911869858781439220967507260098299) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2080537329099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2080537329099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4328635577774400632151801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-118485926453 : Int) * (-118485926453 : Int) * (4328635577774400632151801 : Int) = (14038914767425725161209 : Int) * 2080537329099 * 2080537329099 := rfl
  have hBridge37 : (q11EdgeS004G015082P01LogY * q11EdgeS004G015082P01LogY) = N3.frac (14038914767425725161209) (4328635577774400632151801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G015082P01LogY ^ 2) = (q11EdgeS004G015082P01LogY * q11EdgeS004G015082P01LogY) := pow_two q11EdgeS004G015082P01LogY
  have hBridge39 : (q11EdgeS004G015082P01LogY ^ 2) = N3.frac (14038914767425725161209) (4328635577774400632151801) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4328635577774400632151801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4328635577774400632151801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4328635577774400632151801 - (14038914767425725161209 : Int) * 1) * (4328635577774400632151801 : Int) = (4314596663006974906990592 : Int) * 1 * 4328635577774400632151801 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G015082P01LogY ^ 2)) = N3.frac (4314596663006974906990592) (4328635577774400632151801) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (13686161494727160347355198541832988945072155406475589089483772489474657308437224036506280864726741779156147250931987596854060045911869858781439220967507260098299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4328635577774400632151801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (13641773638261662262474861720903130601674620154268797360210271538337651345964442363911644056243516277143863471150031570992689778326581714145029966748707725508608 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4314596663006974906990592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (907126789674718979000967062978833772614148427598782350076319074998303805321558121255155054385020115740129689478737899298451707294082351019047173 : Int) * 4328635577774400632151801 * (13641773638261662262474861720903130601674620154268797360210271538337651345964442363911644056243516277143863471150031570992689778326581714145029966748707725508608 : Int) = (907126789674718979000967062978833772614148427598782350076319074998303805321558121255155054385020115740129689478737899298451707294082351019047173 : Int) * 13686161494727160347355198541832988945072155406475589089483772489474657308437224036506280864726741779156147250931987596854060045911869858781439220967507260098299 * (4314596663006974906990592 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G015082P01LogY) * q11EdgeS004G015082P01LogP6) / ((1 : Rat) - (q11EdgeS004G015082P01LogY ^ 2))) = N3.frac (907126789674718979000967062978833772614148427598782350076319074998303805321558121255155054385020115740129689478737899298451707294082351019047173) (13641773638261662262474861720903130601674620154268797360210271538337651345964442363911644056243516277143863471150031570992689778326581714145029966748707725508608) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (13641773638261662262474861720903130601674620154268797360210271538337651345964442363911644056243516277143863471150031570992689778326581714145029966748707725508608 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (6820886819130831131237430860451565300837310077134398680105135769168825672982221181955822028121758138571931735575015785496344889163290857072514983374353862754304 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (907126789674718979000967062978833772614148427598782350076319074998303805321558121255155054385020115740129689478737899298451707294082351019047173 : Int) * (6820886819130831131237430860451565300837310077134398680105135769168825672982221181955822028121758138571931735575015785496344889163290857072514983374353862754304 : Int) = (907126789674718979000967062978833772614148427598782350076319074998303805321558121255155054385020115740129689478737899298451707294082351019047173 : Int) * 1 * 13641773638261662262474861720903130601674620154268797360210271538337651345964442363911644056243516277143863471150031570992689778326581714145029966748707725508608 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G015082P01LogY) * q11EdgeS004G015082P01LogP6) / ((1 : Rat) - (q11EdgeS004G015082P01LogY ^ 2)))) = N3.frac (907126789674718979000967062978833772614148427598782350076319074998303805321558121255155054385020115740129689478737899298451707294082351019047173) (6820886819130831131237430860451565300837310077134398680105135769168825672982221181955822028121758138571931735575015785496344889163290857072514983374353862754304) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS004G015082P01LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS004G015082P01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G015082P01LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G015082P01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((245256425331 : Int) * 1099511627776 - (981025701323 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS004G015082P01LogUp - q11EdgeS004G015082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (981025701323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (981025701323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (981025701323 : Int) = (1 : Int) * 1099511627776 * (981025701323 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G015082P01LogUp - q11EdgeS004G015082P01LogDown) / q11EdgeS004G015082P01LogDown) = N3.frac (1) (981025701323) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (405760820840388987177614646855418804839809162740959846981117080298058137147046838973457456598505732523661463600546380790220676172220662705 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (6820886819130831131237430860451565300837310077134398680105135769168825672982221181955822028121758138571931735575015785496344889163290857072514983374353862754304 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (2626041425365369985526410881273852640822364379696743491840477271129997884098155155052991480826876883350193718196381077416092782327866979972918268599126237160407040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-46265955351975176282273118275168946785609022746526513313677385023974288718261609970657833586310011125065771347642143517481447308332960104 : Int) * 6820886819130831131237430860451565300837310077134398680105135769168825672982221181955822028121758138571931735575015785496344889163290857072514983374353862754304 - (907126789674718979000967062978833772614148427598782350076319074998303805321558121255155054385020115740129689478737899298451707294082351019047173 : Int) * 405760820840388987177614646855418804839809162740959846981117080298058137147046838973457456598505732523661463600546380790220676172220662705) * (2626041425365369985526410881273852640822364379696743491840477271129997884098155155052991480826876883350193718196381077416092782327866979972918268599126237160407040 : Int) = (-299428404858693029416428901533168413151097663272861213854459248031810001262194513551419984593761736797471477154410709767021926160721515564835943547930113092173957 : Int) * 405760820840388987177614646855418804839809162740959846981117080298058137147046838973457456598505732523661463600546380790220676172220662705 * 6820886819130831131237430860451565300837310077134398680105135769168825672982221181955822028121758138571931735575015785496344889163290857072514983374353862754304 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G015082P01LogY * q11EdgeS004G015082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G015082P01LogY) * q11EdgeS004G015082P01LogP6) / ((1 : Rat) - (q11EdgeS004G015082P01LogY ^ 2))))) = N3.frac (-299428404858693029416428901533168413151097663272861213854459248031810001262194513551419984593761736797471477154410709767021926160721515564835943547930113092173957) (2626041425365369985526410881273852640822364379696743491840477271129997884098155155052991480826876883350193718196381077416092782327866979972918268599126237160407040) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G015082P01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (2626041425365369985526410881273852640822364379696743491840477271129997884098155155052991480826876883350193718196381077416092782327866979972918268599126237160407040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (250438826118981360008851135375390304643856466264414166626022078621864117059531703477191112597167671523112651652944667569741514427935312268535448894417403904000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-299428404858693029416428901533168413151097663272861213854459248031810001262194513551419984593761736797471477154410709767021926160721515564835943547930113092173957 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 2626041425365369985526410881273852640822364379696743491840477271129997884098155155052991480826876883350193718196381077416092782327866979972918268599126237160407040) * (250438826118981360008851135375390304643856466264414166626022078621864117059531703477191112597167671523112651652944667569741514427935312268535448894417403904000000000000000000000 : Int) = (318626214522605846192193961321253301942136571342422063359863760659760571770734462469793433284247176602499120540927832076106594309225459796273175834380132178659443842081879324811 : Int) * 2626041425365369985526410881273852640822364379696743491840477271129997884098155155052991480826876883350193718196381077416092782327866979972918268599126237160407040 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G015082P01LogY * q11EdgeS004G015082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G015082P01LogY) * q11EdgeS004G015082P01LogP6) / ((1 : Rat) - (q11EdgeS004G015082P01LogY ^ 2))))) + ((q11EdgeS004G015082P01LogK : Rat) * L2.lo)) = N3.frac (318626214522605846192193961321253301942136571342422063359863760659760571770734462469793433284247176602499120540927832076106594309225459796273175834380132178659443842081879324811) (250438826118981360008851135375390304643856466264414166626022078621864117059531703477191112597167671523112651652944667569741514427935312268535448894417403904000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (405760820840388987177614646855418804839809162740959846981117080298058137147046838973457456598505732523661463600546380790220676172220662705 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (6820886819130831131237430860451565300837310077134398680105135769168825672982221181955822028121758138571931735575015785496344889163290857072514983374353862754304 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (2626041425365369985526410881273852640822364379696743491840477271129997884098155155052991480826876883350193718196381077416092782327866979972918268599126237160407040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-46265955351975176282273118275168946785609022746526513313677385023974288718261609970657833586310011125065771347642143517481447308332960104 : Int) * 6820886819130831131237430860451565300837310077134398680105135769168825672982221181955822028121758138571931735575015785496344889163290857072514983374353862754304 + (907126789674718979000967062978833772614148427598782350076319074998303805321558121255155054385020115740129689478737899298451707294082351019047173 : Int) * 405760820840388987177614646855418804839809162740959846981117080298058137147046838973457456598505732523661463600546380790220676172220662705) * (2626041425365369985526410881273852640822364379696743491840477271129997884098155155052991480826876883350193718196381077416092782327866979972918268599126237160407040 : Int) = (-299428404858692330928800851999554582406459169570856300960169996969400442496506764857489886994008370328079600688921589867161027532539055757021327104519828425850747 : Int) * 405760820840388987177614646855418804839809162740959846981117080298058137147046838973457456598505732523661463600546380790220676172220662705 * 6820886819130831131237430860451565300837310077134398680105135769168825672982221181955822028121758138571931735575015785496344889163290857072514983374353862754304 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G015082P01LogY * q11EdgeS004G015082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G015082P01LogY) * q11EdgeS004G015082P01LogP6) / ((1 : Rat) - (q11EdgeS004G015082P01LogY ^ 2))))) = N3.frac (-299428404858692330928800851999554582406459169570856300960169996969400442496506764857489886994008370328079600688921589867161027532539055757021327104519828425850747) (2626041425365369985526410881273852640822364379696743491840477271129997884098155155052991480826876883350193718196381077416092782327866979972918268599126237160407040) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (2626041425365369985526410881273852640822364379696743491840477271129997884098155155052991480826876883350193718196381077416092782327866979972918268599126237160407040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (981025701323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (2626041425365369985526410881273852640822364379696743491840477271129997884098155155052991480826876883350193718196381077416092782327866979972918268599126237160407040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-299428404858692330928800851999554582406459169570856300960169996969400442496506764857489886994008370328079600688921589867161027532539055757021327104519828425850747 : Int) * 981025701323 + (1 : Int) * 2626041425365369985526410881273852640822364379696743491840477271129997884098155155052991480826876883350193718196381077416092782327866979972918268599126237160407040) * (2626041425365369985526410881273852640822364379696743491840477271129997884098155155052991480826876883350193718196381077416092782327866979972918268599126237160407040 : Int) = (-299428404856015498485141200002094483972102003991842586723466922262303258973546638447731296658462240938299753228583440185487031582625209319979108797939212394086267 : Int) * 2626041425365369985526410881273852640822364379696743491840477271129997884098155155052991480826876883350193718196381077416092782327866979972918268599126237160407040 * 981025701323 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G015082P01LogY * q11EdgeS004G015082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G015082P01LogY) * q11EdgeS004G015082P01LogP6) / ((1 : Rat) - (q11EdgeS004G015082P01LogY ^ 2))))) + ((q11EdgeS004G015082P01LogUp - q11EdgeS004G015082P01LogDown) / q11EdgeS004G015082P01LogDown)) = N3.frac (-299428404856015498485141200002094483972102003991842586723466922262303258973546638447731296658462240938299753228583440185487031582625209319979108797939212394086267) (2626041425365369985526410881273852640822364379696743491840477271129997884098155155052991480826876883350193718196381077416092782327866979972918268599126237160407040) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G015082P01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (2626041425365369985526410881273852640822364379696743491840477271129997884098155155052991480826876883350193718196381077416092782327866979972918268599126237160407040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (250438826118981360008851135375390304643856466264414166626022078621864117059531703477191112597167671523112651652944667569741514427935312268535448894417403904000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-299428404856015498485141200002094483972102003991842586723466922262303258973546638447731296658462240938299753228583440185487031582625209319979108797939212394086267 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 2626041425365369985526410881273852640822364379696743491840477271129997884098155155052991480826876883350193718196381077416092782327866979972918268599126237160407040) * (250438826118981360008851135375390304643856466264414166626022078621864117059531703477191112597167671523112651652944667569741514427935312268535448894417403904000000000000000000000 : Int) = (318626214522861195440750077843260735752375264679248991728683670187434314949324171717949855298817012853689087399551434308871342120971014567666858344245572037862165107607530538869 : Int) * 2626041425365369985526410881273852640822364379696743491840477271129997884098155155052991480826876883350193718196381077416092782327866979972918268599126237160407040 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G015082P01LogY * q11EdgeS004G015082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G015082P01LogY) * q11EdgeS004G015082P01LogP6) / ((1 : Rat) - (q11EdgeS004G015082P01LogY ^ 2))))) + ((q11EdgeS004G015082P01LogUp - q11EdgeS004G015082P01LogDown) / q11EdgeS004G015082P01LogDown)) + ((q11EdgeS004G015082P01LogK : Rat) * L2.hi)) = N3.frac (318626214522861195440750077843260735752375264679248991728683670187434314949324171717949855298817012853689087399551434308871342120971014567666858344245572037862165107607530538869) (250438826118981360008851135375390304643856466264414166626022078621864117059531703477191112597167671523112651652944667569741514427935312268535448894417403904000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (250438826118981360008851135375390304643856466264414166626022078621864117059531703477191112597167671523112651652944667569741514427935312268535448894417403904000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1398877455268 : Int) * 250438826118981360008851135375390304643856466264414166626022078621864117059531703477191112597167671523112651652944667569741514427935312268535448894417403904000000000000000000000 ≤ (318626214522605846192193961321253301942136571342422063359863760659760571770734462469793433284247176602499120540927832076106594309225459796273175834380132178659443842081879324811 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 229547214525615546890238410336187162195456932601712376469117471345347285280708390406700120377213544797027806572531405937487196856555885351684131073433782090306625096142433550336 rfl
  have hInt115 : (318626214522605846192193961321253301942136571342422063359863760659760571770734462469793433284247176602499120540927832076106594309225459796273175834380132178659443842081879324811 : Int) * 1099511627776 < ((1398877455268 : Int)+1) * 250438826118981360008851135375390304643856466264414166626022078621864117059531703477191112597167671523112651652944667569741514427935312268535448894417403904000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20891611593365813118612725039203142448399533662701790156904607276516831778823313070490992219954126726084845080413261632254317571379426916851317820983621813693374903857566449663 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G015082P01LogY * q11EdgeS004G015082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G015082P01LogY) * q11EdgeS004G015082P01LogP6) / ((1 : Rat) - (q11EdgeS004G015082P01LogY ^ 2))))) + ((q11EdgeS004G015082P01LogK : Rat) * L2.lo))) = N3.frac (1398877455268) 1099511627776 := root129_rdn_cert (1398877455268 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (250438826118981360008851135375390304643856466264414166626022078621864117059531703477191112597167671523112651652944667569741514427935312268535448894417403904000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1398877455271 : Int)-1) * 250438826118981360008851135375390304643856466264414166626022078621864117059531703477191112597167671523112651652944667569741514427935312268535448894417403904000000000000000000000 < (318626214522861195440750077843260735752375264679248991728683670187434314949324171717949855298817012853689087399551434308871342120971014567666858344245572037862165107607530538869 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9429030218966921666057415453530158781605057664215252186681995047766538644673679759999740158532279475532657106557978160493106627916677359704191602815286509226103747484628025343 rfl
  have hInt119 : (318626214522861195440750077843260735752375264679248991728683670187434314949324171717949855298817012853689087399551434308871342120971014567666858344245572037862165107607530538869 : Int) * 1099511627776 ≤ (1398877455271 : Int) * 250438826118981360008851135375390304643856466264414166626022078621864117059531703477191112597167671523112651652944667569741514427935312268535448894417403904000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 241009795900014438342793719921860145862251408600198914439340083574097578414858023717191372438635392047579994546386689409248407800018634908831257291602117394773896252515371974656 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G015082P01LogY * q11EdgeS004G015082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G015082P01LogY) * q11EdgeS004G015082P01LogP6) / ((1 : Rat) - (q11EdgeS004G015082P01LogY ^ 2))))) + ((q11EdgeS004G015082P01LogUp - q11EdgeS004G015082P01LogDown) / q11EdgeS004G015082P01LogDown)) + ((q11EdgeS004G015082P01LogK : Rat) * L2.hi))) = N3.frac (1398877455271) 1099511627776 := root129_rup_cert (1398877455271 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G015082P01LogPositive.lo = N3.frac (349719363817) (274877906944) := rfl
  have hBridge122 : q11EdgeS004G015082P01LogPositive.hi = N3.frac (1398877455271) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1398877455268 : Int) * 274877906944 = (349719363817 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G015082P01LogY * q11EdgeS004G015082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G015082P01LogY) * q11EdgeS004G015082P01LogP6) / ((1 : Rat) - (q11EdgeS004G015082P01LogY ^ 2))))) + ((q11EdgeS004G015082P01LogK : Rat) * L2.lo))) = q11EdgeS004G015082P01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1398877455271 : Int) * 1099511627776 = (1398877455271 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G015082P01LogY * q11EdgeS004G015082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G015082P01LogY) * q11EdgeS004G015082P01LogP6) / ((1 : Rat) - (q11EdgeS004G015082P01LogY ^ 2))))) + ((q11EdgeS004G015082P01LogUp - q11EdgeS004G015082P01LogDown) / q11EdgeS004G015082P01LogDown)) + ((q11EdgeS004G015082P01LogK : Rat) * L2.hi))) = q11EdgeS004G015082P01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G015082P01LogValue : QI := ⟨((349719363817 : Rat) / 274877906944), ((1398877455271 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G015082P01LogValue_exact : logI q11EdgeS004G015082P01LogArgument = q11EdgeS004G015082P01LogValue := by
  refine q11LogI082_exact q11EdgeS004G015082P01LogArgument q11EdgeS004G015082P01LogK q11EdgeS004G015082P01LogPositive q11EdgeS004G015082P01LogValue q11EdgeS004G015082P01LogK_exact q11EdgeS004G015082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G015082P01LogArgument = N3.frac (26950095531044403083535496145458265569) (7551265824655431111825406665006250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (7551265824655431111825406665006250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7551265824655431111825406665006249999 rfl
  have hInt7 : (0 : Int) * 7551265824655431111825406665006250000 < (26950095531044403083535496145458265569 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26950095531044403083535496145458265568 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G015082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G015082P01LogPositive.lo = N3.frac (349719363817) (274877906944) := rfl
  have hBridge10 : q11EdgeS004G015082P01LogPositive.hi = N3.frac (1398877455271) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G015082P01LogValue.lo = N3.frac (349719363817) (274877906944) := rfl
  have hBridge12 : q11EdgeS004G015082P01LogValue.hi = N3.frac (1398877455271) (1099511627776) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (349719363817 : Int) * 274877906944 = (349719363817 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS004G015082P01LogPositive.lo = q11EdgeS004G015082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1398877455271 : Int) * 1099511627776 = (1398877455271 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G015082P01LogPositive.hi = q11EdgeS004G015082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G015082P01AtanMagnitude : Rat := ((4798472379062467087 : Rat) / 1981100289843750000)
def q11EdgeS004G015082P01AtanReduced : Rat := ((1981100289843750000 : Rat) / 4798472379062467087)
def q11EdgeS004G015082P01AtanRatio : Rat := ((-836271799374967087 : Rat) / 11578045047968684174)
def q11EdgeS004G015082P01AtanDown : Rat := ((-19854184441 : Rat) / 274877906944)
def q11EdgeS004G015082P01AtanUp : Rat := ((-79416737763 : Rat) / 1099511627776)
def q11EdgeS004G015082P01AtanIndex : Nat := 2
theorem q11EdgeS004G015082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G015082P01AtanArgument = q11EdgeS004G015082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS004G015082P01AtanArgument = N3.frac (4798472379062467087) (1981100289843750000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1981100289843750000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1981100289843749999 rfl
  have hInt5 : (0 : Int) * 1981100289843750000 ≤ (4798472379062467087 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4798472379062467087 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G015082P01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G015082P01AtanMagnitude = N3.frac (4798472379062467087) (1981100289843750000) := rfl
  have hInt8 : (1981100289843750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1981100289843750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (4798472379062467087 : Int) * 1981100289843750000 = (4798472379062467087 : Int) * 1981100289843750000 := rfl
  have hBridge11 : q11EdgeS004G015082P01AtanArgument = q11EdgeS004G015082P01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G015082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS004G015082P01AtanMagnitude = q11EdgeS004G015082P01AtanReduced := by
  have hBridge1 : q11EdgeS004G015082P01AtanMagnitude = N3.frac (4798472379062467087) (1981100289843750000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1981100289843750000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1981100289843749999 rfl
  have hInt5 : (1 : Int) * 1981100289843750000 < (4798472379062467087 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2817372089218717086 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G015082P01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1981100289843750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4798472379062467087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (4798472379062467087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1981100289843750000 * (4798472379062467087 : Int) = (1981100289843750000 : Int) * 1 * (4798472379062467087 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G015082P01AtanMagnitude) = N3.frac (1981100289843750000) (4798472379062467087) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G015082P01AtanReduced = N3.frac (1981100289843750000) (4798472379062467087) := rfl
  have hInt14 : (4798472379062467087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4798472379062467087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1981100289843750000 : Int) * 4798472379062467087 = (1981100289843750000 : Int) * 4798472379062467087 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G015082P01AtanMagnitude) = q11EdgeS004G015082P01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G015082P01AtanIndex_exact : atIdx q11EdgeS004G015082P01AtanReduced = q11EdgeS004G015082P01AtanIndex := by
  have hBridge1 : q11EdgeS004G015082P01AtanReduced = N3.frac (1981100289843750000) (4798472379062467087) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (4798472379062467087 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4798472379062467086 rfl
  have hInt12 : (1 : Int) * 4798472379062467087 ≤ (1981100289843750000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11050329939687532913 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G015082P01AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (4798472379062467087 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4798472379062467086 rfl
  have hInt24 : (3 : Int) * 4798472379062467087 ≤ (1981100289843750000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1453385181562598739 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G015082P01AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (4798472379062467087 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4798472379062467086 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (1981100289843750000 : Int) * 8 < (5 : Int) * 4798472379062467087 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8143559576562335434 rfl
  have hBridge37 : q11EdgeS004G015082P01AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS004G015082P01AtanIndex]
theorem q11EdgeS004G015082P01AtanRatio_exact : (q11EdgeS004G015082P01AtanReduced - (q11EdgeS004G015082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS004G015082P01AtanReduced * ((q11EdgeS004G015082P01AtanIndex : Rat) / 4)) = q11EdgeS004G015082P01AtanRatio := by
  have hBridge1 : q11EdgeS004G015082P01AtanReduced = N3.frac (1981100289843750000) (4798472379062467087) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS004G015082P01AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS004G015082P01AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G015082P01AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G015082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (4798472379062467087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9596944758124934174 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1981100289843750000 : Int) * 2 - (1 : Int) * 4798472379062467087) * (9596944758124934174 : Int) = (-836271799374967087 : Int) * 4798472379062467087 * 2 := rfl
  have hBridge16 : (q11EdgeS004G015082P01AtanReduced - ((q11EdgeS004G015082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (-836271799374967087) (9596944758124934174) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (4798472379062467087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4798472379062467087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1981100289843750000 : Int) * (1 : Int) * (4798472379062467087 : Int) = (990550144921875000 : Int) * 4798472379062467087 * 2 := rfl
  have hBridge22 : (q11EdgeS004G015082P01AtanReduced * ((q11EdgeS004G015082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (990550144921875000) (4798472379062467087) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (4798472379062467087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4798472379062467087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 4798472379062467087 + (990550144921875000 : Int) * 1) * (4798472379062467087 : Int) = (5789022523984342087 : Int) * 1 * 4798472379062467087 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G015082P01AtanReduced * ((q11EdgeS004G015082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (5789022523984342087) (4798472379062467087) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (9596944758124934174 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (4798472379062467087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11578045047968684174 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5789022523984342087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-836271799374967087 : Int) * 4798472379062467087 * (11578045047968684174 : Int) = (-836271799374967087 : Int) * 9596944758124934174 * (5789022523984342087 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G015082P01AtanReduced - ((q11EdgeS004G015082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G015082P01AtanReduced * ((q11EdgeS004G015082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-836271799374967087) (11578045047968684174) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G015082P01AtanRatio = N3.frac (-836271799374967087) (11578045047968684174) := rfl
  have hInt35 : (11578045047968684174 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (11578045047968684174 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-836271799374967087 : Int) * 11578045047968684174 = (-836271799374967087 : Int) * 11578045047968684174 := rfl
  have hBridge38 : ((q11EdgeS004G015082P01AtanReduced - ((q11EdgeS004G015082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G015082P01AtanReduced * ((q11EdgeS004G015082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G015082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G015082P01AtanDown_exact : rdn q11EdgeS004G015082P01AtanRatio = q11EdgeS004G015082P01AtanDown := by
  have hBridge1 : q11EdgeS004G015082P01AtanRatio = N3.frac (-836271799374967087) (11578045047968684174) := rfl
  have hInt2 : 0 < (11578045047968684174 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-79416737764 : Int) * 11578045047968684174 ≤ (-836271799374967087 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 373230716899938424 rfl
  have hInt4 : (-836271799374967087 : Int) * 1099511627776 < ((-79416737764 : Int)+1) * 11578045047968684174 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11204814331068745749 rfl
  have hBridge5 : (rdn q11EdgeS004G015082P01AtanRatio) = N3.frac (-79416737764) 1099511627776 := root129_rdn_cert (-79416737764 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G015082P01AtanDown = N3.frac (-19854184441) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-79416737764 : Int) * 274877906944 = (-19854184441 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G015082P01AtanRatio) = q11EdgeS004G015082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G015082P01AtanUp_exact : rup q11EdgeS004G015082P01AtanRatio = q11EdgeS004G015082P01AtanUp := by
  have hBridge1 : q11EdgeS004G015082P01AtanRatio = N3.frac (-836271799374967087) (11578045047968684174) := rfl
  have hInt2 : 0 < (11578045047968684174 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-79416737763 : Int)-1) * 11578045047968684174 < (-836271799374967087 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 373230716899938423 rfl
  have hInt4 : (-836271799374967087 : Int) * 1099511627776 ≤ (-79416737763 : Int) * 11578045047968684174 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11204814331068745750 rfl
  have hBridge5 : (rup q11EdgeS004G015082P01AtanRatio) = N3.frac (-79416737763) 1099511627776 := root129_rup_cert (-79416737763 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G015082P01AtanUp = N3.frac (-79416737763) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-79416737763 : Int) * 1099511627776 = (-79416737763 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G015082P01AtanRatio) = q11EdgeS004G015082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G015082P01AtanH0 : Rat := ((1216886319903663707421464420156052685369690034664901842871777003311673957878627557216009303534891542150827348984005539 : Rat) / (495 * 2 ^ 380))
def q11EdgeS004G015082P01AtanH1 : Rat := ((5361003803331916188427012807507346013659932334811852201351404462154393992472700100149376901101 : Rat) / (495 * 2 ^ 304))
def q11EdgeS004G015082P01AtanH2 : Rat := ((42546061700059448070218561244318177435216552525046127781488389267052419 : Rat) / (495 * 2 ^ 228))
def q11EdgeS004G015082P01AtanH3 : Rat := ((562906503578856696405417818214656216683882286815 : Rat) / (693 * 2 ^ 152))
def q11EdgeS004G015082P01AtanH4 : Rat := ((827588803226702339268167 : Rat) / (99 * 2 ^ 76))
def q11EdgeS004G015082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G015082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G015082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G015082P01AtanP1 : Rat := ((394188639817246482481 : Rat) / (1 * 2 ^ 76))
def q11EdgeS004G015082P01AtanP2 : Rat := ((155384683760970878981337279845567439915361 : Rat) / (1 * 2 ^ 152))
def q11EdgeS004G015082P01AtanP3 : Rat := ((61250877140170098339363061383258987722213152953972093609290641 : Rat) / (1 * 2 ^ 228))
def q11EdgeS004G015082P01AtanP4 : Rat := ((24144399947496927184569590947400639092189006767032554823973003530455634898843760321 : Rat) / (1 * 2 ^ 304))
def q11EdgeS004G015082P01AtanP5 : Rat := ((9517448174507411112273893678488263373200372696601199717529264098719227039225586730882842495332289436401 : Rat) / (1 * 2 ^ 380))
def q11EdgeS004G015082P01AtanP6 : Rat := ((3751669950440211924572118730725603490745719166956299192315608150941055630583098682473501917753790026714049451398311210190881 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS004G015082P01AtanH6_exact : hsum (-q11EdgeS004G015082P01AtanDown ^ 2) 6 0 = q11EdgeS004G015082P01AtanH6 := by
  have hBridge1 : q11EdgeS004G015082P01AtanDown = N3.frac (-19854184441) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-19854184441 : Int) * (-19854184441 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (394188639817246482481 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G015082P01AtanDown * q11EdgeS004G015082P01AtanDown) = N3.frac (394188639817246482481) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082P01AtanDown ^ 2) = (q11EdgeS004G015082P01AtanDown * q11EdgeS004G015082P01AtanDown) := pow_two q11EdgeS004G015082P01AtanDown
  have hBridge8 : (q11EdgeS004G015082P01AtanDown ^ 2) = N3.frac (394188639817246482481) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G015082P01AtanDown ^ 2)) = N3.frac (-394188639817246482481) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (394188639817246482481) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G015082P01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G015082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G015082P01AtanH5_exact : hsum (-q11EdgeS004G015082P01AtanDown ^ 2) 5 1 = q11EdgeS004G015082P01AtanH5 := by
  have hBridge1 : q11EdgeS004G015082P01AtanDown = N3.frac (-19854184441) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-19854184441 : Int) * (-19854184441 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (394188639817246482481 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G015082P01AtanDown * q11EdgeS004G015082P01AtanDown) = N3.frac (394188639817246482481) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082P01AtanDown ^ 2) = (q11EdgeS004G015082P01AtanDown * q11EdgeS004G015082P01AtanDown) := pow_two q11EdgeS004G015082P01AtanDown
  have hBridge8 : (q11EdgeS004G015082P01AtanDown ^ 2) = N3.frac (394188639817246482481) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G015082P01AtanDown ^ 2)) = N3.frac (-394188639817246482481) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (394188639817246482481) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G015082P01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G015082P01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-394188639817246482481 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G015082P01AtanDown ^ 2)) * q11EdgeS004G015082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G015082P01AtanDown ^ 2)) * q11EdgeS004G015082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G015082P01AtanDown ^ 2)) * q11EdgeS004G015082P01AtanH6)) = q11EdgeS004G015082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G015082P01AtanDown ^ 2) 5 0 q11EdgeS004G015082P01AtanH6 q11EdgeS004G015082P01AtanH5 q11EdgeS004G015082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_2395a116c1d71e89 : q11EdgeS004G015082P01AtanH4 = N3.frac (827588803226702339268167) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS004G015082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G015082P01AtanH4_exact : hsum (-q11EdgeS004G015082P01AtanDown ^ 2) 4 2 = q11EdgeS004G015082P01AtanH4 := by
  have hBridge1 : q11EdgeS004G015082P01AtanDown = N3.frac (-19854184441) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-19854184441 : Int) * (-19854184441 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (394188639817246482481 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G015082P01AtanDown * q11EdgeS004G015082P01AtanDown) = N3.frac (394188639817246482481) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082P01AtanDown ^ 2) = (q11EdgeS004G015082P01AtanDown * q11EdgeS004G015082P01AtanDown) := pow_two q11EdgeS004G015082P01AtanDown
  have hBridge8 : (q11EdgeS004G015082P01AtanDown ^ 2) = N3.frac (394188639817246482481) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G015082P01AtanDown ^ 2)) = N3.frac (-394188639817246482481) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (394188639817246482481) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G015082P01AtanH4 = N3.frac (827588803226702339268167) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_2395a116c1d71e89
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G015082P01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-394188639817246482481 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-394188639817246482481 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G015082P01AtanDown ^ 2)) * q11EdgeS004G015082P01AtanH5) = N3.frac (-394188639817246482481) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-394188639817246482481 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (827588803226702339268167 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G015082P01AtanDown ^ 2)) * q11EdgeS004G015082P01AtanH5)) = N3.frac (827588803226702339268167) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (827588803226702339268167 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (827588803226702339268167 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G015082P01AtanDown ^ 2)) * q11EdgeS004G015082P01AtanH5)) = q11EdgeS004G015082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G015082P01AtanDown ^ 2) 4 1 q11EdgeS004G015082P01AtanH5 q11EdgeS004G015082P01AtanH4 q11EdgeS004G015082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_522e9d94b860e006 : q11EdgeS004G015082P01AtanH3 = N3.frac (562906503578856696405417818214656216683882286815) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS004G015082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G015082P01AtanH3_exact : hsum (-q11EdgeS004G015082P01AtanDown ^ 2) 3 3 = q11EdgeS004G015082P01AtanH3 := by
  have hBridge1 : q11EdgeS004G015082P01AtanDown = N3.frac (-19854184441) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-19854184441 : Int) * (-19854184441 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (394188639817246482481 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G015082P01AtanDown * q11EdgeS004G015082P01AtanDown) = N3.frac (394188639817246482481) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082P01AtanDown ^ 2) = (q11EdgeS004G015082P01AtanDown * q11EdgeS004G015082P01AtanDown) := pow_two q11EdgeS004G015082P01AtanDown
  have hBridge8 : (q11EdgeS004G015082P01AtanDown ^ 2) = N3.frac (394188639817246482481) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G015082P01AtanDown ^ 2)) = N3.frac (-394188639817246482481) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (394188639817246482481) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G015082P01AtanH3 = N3.frac (562906503578856696405417818214656216683882286815) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_522e9d94b860e006
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G015082P01AtanH4 = N3.frac (827588803226702339268167) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_2395a116c1d71e89
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-394188639817246482481 : Int) * (827588803226702339268167 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-326226104671916641951917955334836760526482327 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G015082P01AtanDown ^ 2)) * q11EdgeS004G015082P01AtanH4) = N3.frac (-326226104671916641951917955334836760526482327) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-326226104671916641951917955334836760526482327 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (562906503578856696405417818214656216683882286815 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G015082P01AtanDown ^ 2)) * q11EdgeS004G015082P01AtanH4)) = N3.frac (562906503578856696405417818214656216683882286815) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (562906503578856696405417818214656216683882286815 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (562906503578856696405417818214656216683882286815 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G015082P01AtanDown ^ 2)) * q11EdgeS004G015082P01AtanH4)) = q11EdgeS004G015082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G015082P01AtanDown ^ 2) 3 2 q11EdgeS004G015082P01AtanH4 q11EdgeS004G015082P01AtanH3 q11EdgeS004G015082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_6d8fa73fa0df64aa : q11EdgeS004G015082P01AtanH2 = N3.frac (42546061700059448070218561244318177435216552525046127781488389267052419) (((495 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS004G015082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G015082P01AtanH2_exact : hsum (-q11EdgeS004G015082P01AtanDown ^ 2) 2 4 = q11EdgeS004G015082P01AtanH2 := by
  have hBridge1 : q11EdgeS004G015082P01AtanDown = N3.frac (-19854184441) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-19854184441 : Int) * (-19854184441 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (394188639817246482481 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G015082P01AtanDown * q11EdgeS004G015082P01AtanDown) = N3.frac (394188639817246482481) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082P01AtanDown ^ 2) = (q11EdgeS004G015082P01AtanDown * q11EdgeS004G015082P01AtanDown) := pow_two q11EdgeS004G015082P01AtanDown
  have hBridge8 : (q11EdgeS004G015082P01AtanDown ^ 2) = N3.frac (394188639817246482481) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G015082P01AtanDown ^ 2)) = N3.frac (-394188639817246482481) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (394188639817246482481) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G015082P01AtanH2 = N3.frac (42546061700059448070218561244318177435216552525046127781488389267052419) (((495 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_6d8fa73fa0df64aa
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G015082P01AtanH3 = N3.frac (562906503578856696405417818214656216683882286815) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_522e9d94b860e006
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-394188639817246482481 : Int) * (562906503578856696405417818214656216683882286815 : Int) * (((99 * 2 ^ 228 : Nat) : Int) : Int) = (-31698764141433072906798130704183510364936848051627805715945873541145 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G015082P01AtanDown ^ 2)) * q11EdgeS004G015082P01AtanH3) = N3.frac (-31698764141433072906798130704183510364936848051627805715945873541145) (((99 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 228 : Nat) : Int) + (-31698764141433072906798130704183510364936848051627805715945873541145 : Int) * 5) * (((495 * 2 ^ 228 : Nat) : Int) : Int) = (42546061700059448070218561244318177435216552525046127781488389267052419 : Int) * 5 * ((99 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G015082P01AtanDown ^ 2)) * q11EdgeS004G015082P01AtanH3)) = N3.frac (42546061700059448070218561244318177435216552525046127781488389267052419) (((495 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (42546061700059448070218561244318177435216552525046127781488389267052419 : Int) * ((495 * 2 ^ 228 : Nat) : Int) = (42546061700059448070218561244318177435216552525046127781488389267052419 : Int) * ((495 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G015082P01AtanDown ^ 2)) * q11EdgeS004G015082P01AtanH3)) = q11EdgeS004G015082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G015082P01AtanDown ^ 2) 2 3 q11EdgeS004G015082P01AtanH3 q11EdgeS004G015082P01AtanH2 q11EdgeS004G015082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_5b0747a53dad8b17 : q11EdgeS004G015082P01AtanH1 = N3.frac (5361003803331916188427012807507346013659932334811852201351404462154393992472700100149376901101) (((495 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS004G015082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G015082P01AtanH1_exact : hsum (-q11EdgeS004G015082P01AtanDown ^ 2) 1 5 = q11EdgeS004G015082P01AtanH1 := by
  have hBridge1 : q11EdgeS004G015082P01AtanDown = N3.frac (-19854184441) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-19854184441 : Int) * (-19854184441 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (394188639817246482481 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G015082P01AtanDown * q11EdgeS004G015082P01AtanDown) = N3.frac (394188639817246482481) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082P01AtanDown ^ 2) = (q11EdgeS004G015082P01AtanDown * q11EdgeS004G015082P01AtanDown) := pow_two q11EdgeS004G015082P01AtanDown
  have hBridge8 : (q11EdgeS004G015082P01AtanDown ^ 2) = N3.frac (394188639817246482481) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G015082P01AtanDown ^ 2)) = N3.frac (-394188639817246482481) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (394188639817246482481) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G015082P01AtanH1 = N3.frac (5361003803331916188427012807507346013659932334811852201351404462154393992472700100149376901101) (((495 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_5b0747a53dad8b17
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G015082P01AtanH2 = N3.frac (42546061700059448070218561244318177435216552525046127781488389267052419) (((495 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_6d8fa73fa0df64aa
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-394188639817246482481 : Int) * (42546061700059448070218561244318177435216552525046127781488389267052419 : Int) * (((495 * 2 ^ 304 : Nat) : Int) : Int) = (-16771174191127079321683809893412331515944224466219500328006324141172638902508804174792171539 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((495 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G015082P01AtanDown ^ 2)) * q11EdgeS004G015082P01AtanH2) = N3.frac (-16771174191127079321683809893412331515944224466219500328006324141172638902508804174792171539) (((495 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 304 : Nat) : Int) + (-16771174191127079321683809893412331515944224466219500328006324141172638902508804174792171539 : Int) * 3) * (((495 * 2 ^ 304 : Nat) : Int) : Int) = (5361003803331916188427012807507346013659932334811852201351404462154393992472700100149376901101 : Int) * 3 * ((495 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G015082P01AtanDown ^ 2)) * q11EdgeS004G015082P01AtanH2)) = N3.frac (5361003803331916188427012807507346013659932334811852201351404462154393992472700100149376901101) (((495 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (5361003803331916188427012807507346013659932334811852201351404462154393992472700100149376901101 : Int) * ((495 * 2 ^ 304 : Nat) : Int) = (5361003803331916188427012807507346013659932334811852201351404462154393992472700100149376901101 : Int) * ((495 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G015082P01AtanDown ^ 2)) * q11EdgeS004G015082P01AtanH2)) = q11EdgeS004G015082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G015082P01AtanDown ^ 2) 1 4 q11EdgeS004G015082P01AtanH2 q11EdgeS004G015082P01AtanH1 q11EdgeS004G015082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_932c37684e45bc46 : q11EdgeS004G015082P01AtanH0 = N3.frac (1216886319903663707421464420156052685369690034664901842871777003311673957878627557216009303534891542150827348984005539) (((495 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS004G015082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G015082P01AtanH0_exact : hsum (-q11EdgeS004G015082P01AtanDown ^ 2) 0 6 = q11EdgeS004G015082P01AtanH0 := by
  have hBridge1 : q11EdgeS004G015082P01AtanDown = N3.frac (-19854184441) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-19854184441 : Int) * (-19854184441 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (394188639817246482481 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G015082P01AtanDown * q11EdgeS004G015082P01AtanDown) = N3.frac (394188639817246482481) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082P01AtanDown ^ 2) = (q11EdgeS004G015082P01AtanDown * q11EdgeS004G015082P01AtanDown) := pow_two q11EdgeS004G015082P01AtanDown
  have hBridge8 : (q11EdgeS004G015082P01AtanDown ^ 2) = N3.frac (394188639817246482481) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G015082P01AtanDown ^ 2)) = N3.frac (-394188639817246482481) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (394188639817246482481) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G015082P01AtanH0 = N3.frac (1216886319903663707421464420156052685369690034664901842871777003311673957878627557216009303534891542150827348984005539) (((495 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_932c37684e45bc46
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G015082P01AtanH1 = N3.frac (5361003803331916188427012807507346013659932334811852201351404462154393992472700100149376901101) (((495 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_5b0747a53dad8b17
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-394188639817246482481 : Int) * (5361003803331916188427012807507346013659932334811852201351404462154393992472700100149376901101 : Int) * (((495 * 2 ^ 380 : Nat) : Int) : Int) = (-2113246797290493208418382942140366724964399015122913417873323882178059427067396074619558725610535486627704466111581 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((495 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G015082P01AtanDown ^ 2)) * q11EdgeS004G015082P01AtanH1) = N3.frac (-2113246797290493208418382942140366724964399015122913417873323882178059427067396074619558725610535486627704466111581) (((495 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 380 : Nat) : Int) + (-2113246797290493208418382942140366724964399015122913417873323882178059427067396074619558725610535486627704466111581 : Int) * 1) * (((495 * 2 ^ 380 : Nat) : Int) : Int) = (1216886319903663707421464420156052685369690034664901842871777003311673957878627557216009303534891542150827348984005539 : Int) * 1 * ((495 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G015082P01AtanDown ^ 2)) * q11EdgeS004G015082P01AtanH1)) = N3.frac (1216886319903663707421464420156052685369690034664901842871777003311673957878627557216009303534891542150827348984005539) (((495 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1216886319903663707421464420156052685369690034664901842871777003311673957878627557216009303534891542150827348984005539 : Int) * ((495 * 2 ^ 380 : Nat) : Int) = (1216886319903663707421464420156052685369690034664901842871777003311673957878627557216009303534891542150827348984005539 : Int) * ((495 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G015082P01AtanDown ^ 2)) * q11EdgeS004G015082P01AtanH1)) = q11EdgeS004G015082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G015082P01AtanDown ^ 2) 0 5 q11EdgeS004G015082P01AtanH1 q11EdgeS004G015082P01AtanH0 q11EdgeS004G015082P01AtanH1_exact hBridge33
theorem q11EdgeS004G015082P01AtanP0_exact : (q11EdgeS004G015082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G015082P01AtanP0 := by
  have hBridge1 : q11EdgeS004G015082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G015082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_3ffba19f960751ac : q11EdgeS004G015082P01AtanP1 = N3.frac (394188639817246482481) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS004G015082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G015082P01AtanP1_exact : (q11EdgeS004G015082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G015082P01AtanP1 := by
  have hBridge1 : q11EdgeS004G015082P01AtanP1 = N3.frac (394188639817246482481) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_3ffba19f960751ac
  have hBridge2 : q11EdgeS004G015082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G015082P01AtanDown = N3.frac (-19854184441) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-19854184441 : Int) * (-19854184441 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (394188639817246482481 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G015082P01AtanDown * q11EdgeS004G015082P01AtanDown) = N3.frac (394188639817246482481) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G015082P01AtanDown ^ 2) = (q11EdgeS004G015082P01AtanDown * q11EdgeS004G015082P01AtanDown) := pow_two q11EdgeS004G015082P01AtanDown
  have hBridge10 : (q11EdgeS004G015082P01AtanDown ^ 2) = N3.frac (394188639817246482481) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (394188639817246482481 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (394188639817246482481 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G015082P01AtanP0 * (q11EdgeS004G015082P01AtanDown ^ 2)) = N3.frac (394188639817246482481) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (394188639817246482481 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (394188639817246482481 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G015082P01AtanP0 * (q11EdgeS004G015082P01AtanDown ^ 2)) = q11EdgeS004G015082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G015082P01AtanDown ^ 2) 0 q11EdgeS004G015082P01AtanP0 q11EdgeS004G015082P01AtanP1 q11EdgeS004G015082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_cdc744e50a89b9d7 : q11EdgeS004G015082P01AtanP2 = N3.frac (155384683760970878981337279845567439915361) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS004G015082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G015082P01AtanP2_exact : (q11EdgeS004G015082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G015082P01AtanP2 := by
  have hBridge1 : q11EdgeS004G015082P01AtanP2 = N3.frac (155384683760970878981337279845567439915361) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_cdc744e50a89b9d7
  have hBridge2 : q11EdgeS004G015082P01AtanP1 = N3.frac (394188639817246482481) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_3ffba19f960751ac
  have hBridge3 : q11EdgeS004G015082P01AtanDown = N3.frac (-19854184441) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-19854184441 : Int) * (-19854184441 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (394188639817246482481 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G015082P01AtanDown * q11EdgeS004G015082P01AtanDown) = N3.frac (394188639817246482481) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G015082P01AtanDown ^ 2) = (q11EdgeS004G015082P01AtanDown * q11EdgeS004G015082P01AtanDown) := pow_two q11EdgeS004G015082P01AtanDown
  have hBridge10 : (q11EdgeS004G015082P01AtanDown ^ 2) = N3.frac (394188639817246482481) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (394188639817246482481 : Int) * (394188639817246482481 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (155384683760970878981337279845567439915361 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G015082P01AtanP1 * (q11EdgeS004G015082P01AtanDown ^ 2)) = N3.frac (155384683760970878981337279845567439915361) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (155384683760970878981337279845567439915361 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (155384683760970878981337279845567439915361 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G015082P01AtanP1 * (q11EdgeS004G015082P01AtanDown ^ 2)) = q11EdgeS004G015082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G015082P01AtanDown ^ 2) 1 q11EdgeS004G015082P01AtanP1 q11EdgeS004G015082P01AtanP2 q11EdgeS004G015082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_2dee5c233cc3cb30 : q11EdgeS004G015082P01AtanP3 = N3.frac (61250877140170098339363061383258987722213152953972093609290641) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS004G015082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G015082P01AtanP3_exact : (q11EdgeS004G015082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G015082P01AtanP3 := by
  have hBridge1 : q11EdgeS004G015082P01AtanP3 = N3.frac (61250877140170098339363061383258987722213152953972093609290641) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_2dee5c233cc3cb30
  have hBridge2 : q11EdgeS004G015082P01AtanP2 = N3.frac (155384683760970878981337279845567439915361) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_cdc744e50a89b9d7
  have hBridge3 : q11EdgeS004G015082P01AtanDown = N3.frac (-19854184441) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-19854184441 : Int) * (-19854184441 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (394188639817246482481 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G015082P01AtanDown * q11EdgeS004G015082P01AtanDown) = N3.frac (394188639817246482481) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G015082P01AtanDown ^ 2) = (q11EdgeS004G015082P01AtanDown * q11EdgeS004G015082P01AtanDown) := pow_two q11EdgeS004G015082P01AtanDown
  have hBridge10 : (q11EdgeS004G015082P01AtanDown ^ 2) = N3.frac (394188639817246482481) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (155384683760970878981337279845567439915361 : Int) * (394188639817246482481 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (61250877140170098339363061383258987722213152953972093609290641 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G015082P01AtanP2 * (q11EdgeS004G015082P01AtanDown ^ 2)) = N3.frac (61250877140170098339363061383258987722213152953972093609290641) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (61250877140170098339363061383258987722213152953972093609290641 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (61250877140170098339363061383258987722213152953972093609290641 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G015082P01AtanP2 * (q11EdgeS004G015082P01AtanDown ^ 2)) = q11EdgeS004G015082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G015082P01AtanDown ^ 2) 2 q11EdgeS004G015082P01AtanP2 q11EdgeS004G015082P01AtanP3 q11EdgeS004G015082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_bd68b9de4f7a7745 : q11EdgeS004G015082P01AtanP4 = N3.frac (24144399947496927184569590947400639092189006767032554823973003530455634898843760321) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS004G015082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G015082P01AtanP4_exact : (q11EdgeS004G015082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G015082P01AtanP4 := by
  have hBridge1 : q11EdgeS004G015082P01AtanP4 = N3.frac (24144399947496927184569590947400639092189006767032554823973003530455634898843760321) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_bd68b9de4f7a7745
  have hBridge2 : q11EdgeS004G015082P01AtanP3 = N3.frac (61250877140170098339363061383258987722213152953972093609290641) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_2dee5c233cc3cb30
  have hBridge3 : q11EdgeS004G015082P01AtanDown = N3.frac (-19854184441) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-19854184441 : Int) * (-19854184441 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (394188639817246482481 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G015082P01AtanDown * q11EdgeS004G015082P01AtanDown) = N3.frac (394188639817246482481) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G015082P01AtanDown ^ 2) = (q11EdgeS004G015082P01AtanDown * q11EdgeS004G015082P01AtanDown) := pow_two q11EdgeS004G015082P01AtanDown
  have hBridge10 : (q11EdgeS004G015082P01AtanDown ^ 2) = N3.frac (394188639817246482481) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (61250877140170098339363061383258987722213152953972093609290641 : Int) * (394188639817246482481 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (24144399947496927184569590947400639092189006767032554823973003530455634898843760321 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G015082P01AtanP3 * (q11EdgeS004G015082P01AtanDown ^ 2)) = N3.frac (24144399947496927184569590947400639092189006767032554823973003530455634898843760321) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (24144399947496927184569590947400639092189006767032554823973003530455634898843760321 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (24144399947496927184569590947400639092189006767032554823973003530455634898843760321 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G015082P01AtanP3 * (q11EdgeS004G015082P01AtanDown ^ 2)) = q11EdgeS004G015082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G015082P01AtanDown ^ 2) 3 q11EdgeS004G015082P01AtanP3 q11EdgeS004G015082P01AtanP4 q11EdgeS004G015082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_2282c785b188b2a3 : q11EdgeS004G015082P01AtanP5 = N3.frac (9517448174507411112273893678488263373200372696601199717529264098719227039225586730882842495332289436401) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS004G015082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G015082P01AtanP5_exact : (q11EdgeS004G015082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G015082P01AtanP5 := by
  have hBridge1 : q11EdgeS004G015082P01AtanP5 = N3.frac (9517448174507411112273893678488263373200372696601199717529264098719227039225586730882842495332289436401) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_2282c785b188b2a3
  have hBridge2 : q11EdgeS004G015082P01AtanP4 = N3.frac (24144399947496927184569590947400639092189006767032554823973003530455634898843760321) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_bd68b9de4f7a7745
  have hBridge3 : q11EdgeS004G015082P01AtanDown = N3.frac (-19854184441) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-19854184441 : Int) * (-19854184441 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (394188639817246482481 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G015082P01AtanDown * q11EdgeS004G015082P01AtanDown) = N3.frac (394188639817246482481) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G015082P01AtanDown ^ 2) = (q11EdgeS004G015082P01AtanDown * q11EdgeS004G015082P01AtanDown) := pow_two q11EdgeS004G015082P01AtanDown
  have hBridge10 : (q11EdgeS004G015082P01AtanDown ^ 2) = N3.frac (394188639817246482481) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (24144399947496927184569590947400639092189006767032554823973003530455634898843760321 : Int) * (394188639817246482481 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (9517448174507411112273893678488263373200372696601199717529264098719227039225586730882842495332289436401 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G015082P01AtanP4 * (q11EdgeS004G015082P01AtanDown ^ 2)) = N3.frac (9517448174507411112273893678488263373200372696601199717529264098719227039225586730882842495332289436401) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9517448174507411112273893678488263373200372696601199717529264098719227039225586730882842495332289436401 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (9517448174507411112273893678488263373200372696601199717529264098719227039225586730882842495332289436401 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G015082P01AtanP4 * (q11EdgeS004G015082P01AtanDown ^ 2)) = q11EdgeS004G015082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G015082P01AtanDown ^ 2) 4 q11EdgeS004G015082P01AtanP4 q11EdgeS004G015082P01AtanP5 q11EdgeS004G015082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_fade47ea87aa061f : q11EdgeS004G015082P01AtanP6 = N3.frac (3751669950440211924572118730725603490745719166956299192315608150941055630583098682473501917753790026714049451398311210190881) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS004G015082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G015082P01AtanP6_exact : (q11EdgeS004G015082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G015082P01AtanP6 := by
  have hBridge1 : q11EdgeS004G015082P01AtanP6 = N3.frac (3751669950440211924572118730725603490745719166956299192315608150941055630583098682473501917753790026714049451398311210190881) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_fade47ea87aa061f
  have hBridge2 : q11EdgeS004G015082P01AtanP5 = N3.frac (9517448174507411112273893678488263373200372696601199717529264098719227039225586730882842495332289436401) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_2282c785b188b2a3
  have hBridge3 : q11EdgeS004G015082P01AtanDown = N3.frac (-19854184441) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-19854184441 : Int) * (-19854184441 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (394188639817246482481 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G015082P01AtanDown * q11EdgeS004G015082P01AtanDown) = N3.frac (394188639817246482481) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G015082P01AtanDown ^ 2) = (q11EdgeS004G015082P01AtanDown * q11EdgeS004G015082P01AtanDown) := pow_two q11EdgeS004G015082P01AtanDown
  have hBridge10 : (q11EdgeS004G015082P01AtanDown ^ 2) = N3.frac (394188639817246482481) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9517448174507411112273893678488263373200372696601199717529264098719227039225586730882842495332289436401 : Int) * (394188639817246482481 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (3751669950440211924572118730725603490745719166956299192315608150941055630583098682473501917753790026714049451398311210190881 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G015082P01AtanP5 * (q11EdgeS004G015082P01AtanDown ^ 2)) = N3.frac (3751669950440211924572118730725603490745719166956299192315608150941055630583098682473501917753790026714049451398311210190881) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3751669950440211924572118730725603490745719166956299192315608150941055630583098682473501917753790026714049451398311210190881 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (3751669950440211924572118730725603490745719166956299192315608150941055630583098682473501917753790026714049451398311210190881 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G015082P01AtanP5 * (q11EdgeS004G015082P01AtanDown ^ 2)) = q11EdgeS004G015082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G015082P01AtanDown ^ 2) 5 q11EdgeS004G015082P01AtanP5 q11EdgeS004G015082P01AtanP6 q11EdgeS004G015082P01AtanP5_exact hBridge19
def q11EdgeS004G015082P01AtanSeries : QI := ⟨((-1825499554786491247234757047296530476074057665242957177375028763174892891317945398901055521167638072423911455810539782117698596551649122385108197396979 : Rat) / (495 * 2 ^ 494)), ((-1825499554763459324027250204132872001947778518734940616302645125498684243094058842559827171109156421347210306942034748865179444314194606421399194349069 : Rat) / (495 * 2 ^ 494))⟩
def q11EdgeS004G015082P01AtanShifted : QI := ⟨((945373466892021251945297308083763057261126331596054566850708795545554415632278763952732013469949127266871962531530865653978171208621864139546346455984672622229991037 : Rat) / (47206878662109375 * 2 ^ 494)), ((189074693378843549461951163766079035028621491496392491496387433786026490148837466429163858841947609263744388405293718110234092521048019628673752128235109770434783719 : Rat) / (9441375732421875 * 2 ^ 494))⟩
def q11EdgeS004G015082P01AtanPositive : QI := ⟨((569455751067018569879108164272056642119385047728266416859234488579643437414957609295531090995225055896255176899926612516200886533242236223356900174026616907097101849 : Rat) / (9441375732421875 * 2 ^ 494)), ((2847278755337289344772071719078840454686202385064330735250412973162632415309159760725543977987131260892184860252511635335416367273025479795085405273771208431262355843 : Rat) / (47206878662109375 * 2 ^ 494))⟩
def q11EdgeS004G015082P01AtanValue : QI := ⟨((1296601950505 : Rat) / 1099511627776), ((1296601950507 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_1a9ad21a1ec84861 : q11EdgeS004G015082P01AtanSeries.lo = N3.frac (-1825499554786491247234757047296530476074057665242957177375028763174892891317945398901055521167638072423911455810539782117698596551649122385108197396979) (((495 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G015082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4e6a3b9b024c9223 : q11EdgeS004G015082P01AtanSeries.hi = N3.frac (-1825499554763459324027250204132872001947778518734940616302645125498684243094058842559827171109156421347210306942034748865179444314194606421399194349069) (((495 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G015082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G015082P01AtanSeries_exact : atser q11EdgeS004G015082P01AtanRatio = q11EdgeS004G015082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G015082P01AtanRatio q11EdgeS004G015082P01AtanDown q11EdgeS004G015082P01AtanUp q11EdgeS004G015082P01AtanH0 q11EdgeS004G015082P01AtanP6 q11EdgeS004G015082P01AtanSeries
    q11EdgeS004G015082P01AtanDown_exact q11EdgeS004G015082P01AtanUp_exact q11EdgeS004G015082P01AtanH0_exact q11EdgeS004G015082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G015082P01AtanDown = N3.frac (-19854184441) (274877906944) := rfl
  have hBridge5 : q11EdgeS004G015082P01AtanUp = N3.frac (-79416737763) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G015082P01AtanH0 = N3.frac (1216886319903663707421464420156052685369690034664901842871777003311673957878627557216009303534891542150827348984005539) (((495 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_932c37684e45bc46
  have hBridge7 : q11EdgeS004G015082P01AtanP6 = N3.frac (3751669950440211924572118730725603490745719166956299192315608150941055630583098682473501917753790026714049451398311210190881) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_fade47ea87aa061f
  have hInt8 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-19854184441 : Int) * 1 < (0 : Int) * 274877906944 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19854184440 rfl
  have hBridge11 : q11EdgeS004G015082P01AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((495 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (-19854184441 : Int) * (1216886319903663707421464420156052685369690034664901842871777003311673957878627557216009303534891542150827348984005539 : Int) * (((495 * 2 ^ 418 : Nat) : Int) : Int) = (-24160285439097068598783615120097388017843168219236644817537061737172242568178736612911929190353689956793452027475519930271618699 : Int) * 274877906944 * ((495 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G015082P01AtanDown * q11EdgeS004G015082P01AtanH0) = N3.frac (-24160285439097068598783615120097388017843168219236644817537061737172242568178736612911929190353689956793452027475519930271618699) (((495 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G015082P01AtanDown) = N3.frac (19854184441) (274877906944) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-19854184441) (274877906944))
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (19854184441 : Int) * (3751669950440211924572118730725603490745719166956299192315608150941055630583098682473501917753790026714049451398311210190881 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (74486347157797296693582425285976945466298944971939236751013414111866686208838401619133001170250959617167054974056936123047670190282521 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G015082P01AtanDown) * q11EdgeS004G015082P01AtanP6) = N3.frac (74486347157797296693582425285976945466298944971939236751013414111866686208838401619133001170250959617167054974056936123047670190282521) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (74486347157797296693582425285976945466298944971939236751013414111866686208838401619133001170250959617167054974056936123047670190282521 : Int) * 1 * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (5729719012138253591814032714305918882022995767072248980847185700912822016064492432241000090019304585935927305696687394080590014637117 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G015082P01AtanDown) * q11EdgeS004G015082P01AtanP6) / (13 : Rat)) = N3.frac (5729719012138253591814032714305918882022995767072248980847185700912822016064492432241000090019304585935927305696687394080590014637117) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((495 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt32 : (((495 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt33 : ((-24160285439097068598783615120097388017843168219236644817537061737172242568178736612911929190353689956793452027475519930271618699 : Int) * ((1 * 2 ^ 494 : Nat) : Int) - (5729719012138253591814032714305918882022995767072248980847185700912822016064492432241000090019304585935927305696687394080590014637117 : Int) * ((495 * 2 ^ 418 : Nat) : Int)) * (((495 * 2 ^ 494 : Nat) : Int) : Int) = (-1825499554786491247234757047296530476074057665242957177375028763174892891317945398901055521167638072423911455810539782117698596551649122385108197396979 : Int) * ((495 * 2 ^ 418 : Nat) : Int) * ((1 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G015082P01AtanDown * q11EdgeS004G015082P01AtanH0) - (((-q11EdgeS004G015082P01AtanDown) * q11EdgeS004G015082P01AtanP6) / (13 : Rat))) = N3.frac (-1825499554786491247234757047296530476074057665242957177375028763174892891317945398901055521167638072423911455810539782117698596551649122385108197396979) (((495 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((495 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt36 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt37 : (((495 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt38 : ((-24160285439097068598783615120097388017843168219236644817537061737172242568178736612911929190353689956793452027475519930271618699 : Int) * ((1 * 2 ^ 494 : Nat) : Int) + (5729719012138253591814032714305918882022995767072248980847185700912822016064492432241000090019304585935927305696687394080590014637117 : Int) * ((495 * 2 ^ 418 : Nat) : Int)) * (((495 * 2 ^ 494 : Nat) : Int) : Int) = (-1825499554786485574812935030425474580181670502383263974609219361648401852604101495207259617320130153833822336698999705549665956831128982600993706651149 : Int) * ((495 * 2 ^ 418 : Nat) : Int) * ((1 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G015082P01AtanDown * q11EdgeS004G015082P01AtanH0) + (((-q11EdgeS004G015082P01AtanDown) * q11EdgeS004G015082P01AtanP6) / (13 : Rat))) = N3.frac (-1825499554786485574812935030425474580181670502383263974609219361648401852604101495207259617320130153833822336698999705549665956831128982600993706651149) (((495 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-79416737763 : Int) * 274877906944 - (-19854184441 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge44 : (q11EdgeS004G015082P01AtanUp - q11EdgeS004G015082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((495 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((495 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt48 : ((-1825499554786485574812935030425474580181670502383263974609219361648401852604101495207259617320130153833822336698999705549665956831128982600993706651149 : Int) * 1099511627776 + (1 : Int) * ((495 * 2 ^ 494 : Nat) : Int)) * (((495 * 2 ^ 494 : Nat) : Int) : Int) = (-1825499554763459324027250204132872001947778518734940616302645125498684243094058842559827171109156421347210306942034748865179444314194606421399194349069 : Int) * ((495 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G015082P01AtanDown * q11EdgeS004G015082P01AtanH0) + (((-q11EdgeS004G015082P01AtanDown) * q11EdgeS004G015082P01AtanP6) / (13 : Rat))) + (q11EdgeS004G015082P01AtanUp - q11EdgeS004G015082P01AtanDown)) = N3.frac (-1825499554763459324027250204132872001947778518734940616302645125498684243094058842559827171109156421347210306942034748865179444314194606421399194349069) (((495 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G015082P01AtanSeries.lo = N3.frac (-1825499554786491247234757047296530476074057665242957177375028763174892891317945398901055521167638072423911455810539782117698596551649122385108197396979) (((495 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_1a9ad21a1ec84861
  have hBridge53 : q11EdgeS004G015082P01AtanSeries.hi = N3.frac (-1825499554763459324027250204132872001947778518734940616302645125498684243094058842559827171109156421347210306942034748865179444314194606421399194349069) (((495 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_4e6a3b9b024c9223
  have hInt54 : (((495 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt55 : (((495 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt56 : (-1825499554786491247234757047296530476074057665242957177375028763174892891317945398901055521167638072423911455810539782117698596551649122385108197396979 : Int) * ((495 * 2 ^ 494 : Nat) : Int) = (-1825499554786491247234757047296530476074057665242957177375028763174892891317945398901055521167638072423911455810539782117698596551649122385108197396979 : Int) * ((495 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G015082P01AtanDown * q11EdgeS004G015082P01AtanH0) - (((-q11EdgeS004G015082P01AtanDown) * q11EdgeS004G015082P01AtanP6) / (13 : Rat))) = q11EdgeS004G015082P01AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((495 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt59 : (((495 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt60 : (-1825499554763459324027250204132872001947778518734940616302645125498684243094058842559827171109156421347210306942034748865179444314194606421399194349069 : Int) * ((495 * 2 ^ 494 : Nat) : Int) = (-1825499554763459324027250204132872001947778518734940616302645125498684243094058842559827171109156421347210306942034748865179444314194606421399194349069 : Int) * ((495 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G015082P01AtanDown * q11EdgeS004G015082P01AtanH0) + (((-q11EdgeS004G015082P01AtanDown) * q11EdgeS004G015082P01AtanP6) / (13 : Rat))) + (q11EdgeS004G015082P01AtanUp - q11EdgeS004G015082P01AtanDown)) = q11EdgeS004G015082P01AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_0b8bef48fad2bb7e : q11EdgeS004G015082P01AtanShifted.lo = N3.frac (945373466892021251945297308083763057261126331596054566850708795545554415632278763952732013469949127266871962531530865653978171208621864139546346455984672622229991037) (((47206878662109375 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G015082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c6b805c3ba402f73 : q11EdgeS004G015082P01AtanShifted.hi = N3.frac (189074693378843549461951163766079035028621491496392491496387433786026490148837466429163858841947609263744388405293718110234092521048019628673752128235109770434783719) (((9441375732421875 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G015082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G015082P01AtanShifted_exact : atanS q11EdgeS004G015082P01AtanReduced = q11EdgeS004G015082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G015082P01AtanReduced q11EdgeS004G015082P01AtanRatio q11EdgeS004G015082P01AtanIndex q11EdgeS004G015082P01AtanSeries q11EdgeS004G015082P01AtanShifted
    q11EdgeS004G015082P01AtanIndex_exact q11EdgeS004G015082P01AtanRatio_exact q11EdgeS004G015082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G015082P01AtanSeries.lo = N3.frac (-1825499554786491247234757047296530476074057665242957177375028763174892891317945398901055521167638072423911455810539782117698596551649122385108197396979) (((495 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_1a9ad21a1ec84861
  have hBridge9 : q11EdgeS004G015082P01AtanSeries.hi = N3.frac (-1825499554763459324027250204132872001947778518734940616302645125498684243094058842559827171109156421347210306942034748865179444314194606421399194349069) (((495 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_4e6a3b9b024c9223
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((495 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt12 : (((47206878662109375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 47206878662109375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 47206878662109374)
  have hInt13 : ((463647609000806116214 : Int) * ((495 * 2 ^ 494 : Nat) : Int) + (-1825499554786491247234757047296530476074057665242957177375028763174892891317945398901055521167638072423911455810539782117698596551649122385108197396979 : Int) * 1000000000000000000000) * (((47206878662109375 * 2 ^ 494 : Nat) : Int) : Int) = (945373466892021251945297308083763057261126331596054566850708795545554415632278763952732013469949127266871962531530865653978171208621864139546346455984672622229991037 : Int) * 1000000000000000000000 * ((495 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS004G015082P01AtanSeries.lo) = N3.frac (945373466892021251945297308083763057261126331596054566850708795545554415632278763952732013469949127266871962531530865653978171208621864139546346455984672622229991037) (((47206878662109375 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((495 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt17 : (((9441375732421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9441375732421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9441375732421874)
  have hInt18 : ((463647609000806116215 : Int) * ((495 * 2 ^ 494 : Nat) : Int) + (-1825499554763459324027250204132872001947778518734940616302645125498684243094058842559827171109156421347210306942034748865179444314194606421399194349069 : Int) * 1000000000000000000000) * (((9441375732421875 * 2 ^ 494 : Nat) : Int) : Int) = (189074693378843549461951163766079035028621491496392491496387433786026490148837466429163858841947609263744388405293718110234092521048019628673752128235109770434783719 : Int) * 1000000000000000000000 * ((495 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS004G015082P01AtanSeries.hi) = N3.frac (189074693378843549461951163766079035028621491496392491496387433786026490148837466429163858841947609263744388405293718110234092521048019628673752128235109770434783719) (((9441375732421875 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G015082P01AtanShifted.lo = N3.frac (945373466892021251945297308083763057261126331596054566850708795545554415632278763952732013469949127266871962531530865653978171208621864139546346455984672622229991037) (((47206878662109375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_0b8bef48fad2bb7e
  have hBridge21 : q11EdgeS004G015082P01AtanShifted.hi = N3.frac (189074693378843549461951163766079035028621491496392491496387433786026490148837466429163858841947609263744388405293718110234092521048019628673752128235109770434783719) (((9441375732421875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_c6b805c3ba402f73
  have hInt22 : (((47206878662109375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 47206878662109375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 47206878662109374)
  have hInt23 : (((47206878662109375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 47206878662109375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 47206878662109374)
  have hInt24 : (945373466892021251945297308083763057261126331596054566850708795545554415632278763952732013469949127266871962531530865653978171208621864139546346455984672622229991037 : Int) * ((47206878662109375 * 2 ^ 494 : Nat) : Int) = (945373466892021251945297308083763057261126331596054566850708795545554415632278763952732013469949127266871962531530865653978171208621864139546346455984672622229991037 : Int) * ((47206878662109375 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS004G015082P01AtanSeries.lo) = q11EdgeS004G015082P01AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((9441375732421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9441375732421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9441375732421874)
  have hInt27 : (((9441375732421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9441375732421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9441375732421874)
  have hInt28 : (189074693378843549461951163766079035028621491496392491496387433786026490148837466429163858841947609263744388405293718110234092521048019628673752128235109770434783719 : Int) * ((9441375732421875 * 2 ^ 494 : Nat) : Int) = (189074693378843549461951163766079035028621491496392491496387433786026490148837466429163858841947609263744388405293718110234092521048019628673752128235109770434783719 : Int) * ((9441375732421875 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS004G015082P01AtanSeries.hi) = q11EdgeS004G015082P01AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G015082P01AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_d4b138b21dc59943 : q11EdgeS004G015082P01AtanPositive.lo = N3.frac (569455751067018569879108164272056642119385047728266416859234488579643437414957609295531090995225055896255176899926612516200886533242236223356900174026616907097101849) (((9441375732421875 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G015082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_65f41677ee09f250 : q11EdgeS004G015082P01AtanPositive.hi = N3.frac (2847278755337289344772071719078840454686202385064330735250412973162632415309159760725543977987131260892184860252511635335416367273025479795085405273771208431262355843) (((47206878662109375 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G015082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G015082P01AtanPositive_exact : atanP q11EdgeS004G015082P01AtanMagnitude = q11EdgeS004G015082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G015082P01AtanMagnitude q11EdgeS004G015082P01AtanReduced q11EdgeS004G015082P01AtanShifted q11EdgeS004G015082P01AtanPositive
    q11EdgeS004G015082P01AtanReduced_exact q11EdgeS004G015082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G015082P01AtanMagnitude = N3.frac (4798472379062467087) (1981100289843750000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1981100289843750000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1981100289843749999 rfl
  have hInt7 : (1 : Int) * 1981100289843750000 < (4798472379062467087 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2817372089218717086 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G015082P01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G015082P01AtanShifted.lo = N3.frac (945373466892021251945297308083763057261126331596054566850708795545554415632278763952732013469949127266871962531530865653978171208621864139546346455984672622229991037) (((47206878662109375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_0b8bef48fad2bb7e
  have hBridge24 : q11EdgeS004G015082P01AtanShifted.hi = N3.frac (189074693378843549461951163766079035028621491496392491496387433786026490148837466429163858841947609263744388405293718110234092521048019628673752128235109770434783719) (((9441375732421875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_c6b805c3ba402f73
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((9441375732421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9441375732421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9441375732421874)
  have hInt32 : (((9441375732421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9441375732421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9441375732421874)
  have hInt33 : ((157079632679489661923 : Int) * ((9441375732421875 * 2 ^ 494 : Nat) : Int) - (189074693378843549461951163766079035028621491496392491496387433786026490148837466429163858841947609263744388405293718110234092521048019628673752128235109770434783719 : Int) * 100000000000000000000) * (((9441375732421875 * 2 ^ 494 : Nat) : Int) : Int) = (569455751067018569879108164272056642119385047728266416859234488579643437414957609295531090995225055896255176899926612516200886533242236223356900174026616907097101849 : Int) * 100000000000000000000 * ((9441375732421875 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G015082P01AtanShifted.hi) = N3.frac (569455751067018569879108164272056642119385047728266416859234488579643437414957609295531090995225055896255176899926612516200886533242236223356900174026616907097101849) (((9441375732421875 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((47206878662109375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 47206878662109375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 47206878662109374)
  have hInt42 : (((47206878662109375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 47206878662109375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 47206878662109374)
  have hInt43 : ((314159265358979323847 : Int) * ((47206878662109375 * 2 ^ 494 : Nat) : Int) - (945373466892021251945297308083763057261126331596054566850708795545554415632278763952732013469949127266871962531530865653978171208621864139546346455984672622229991037 : Int) * 200000000000000000000) * (((47206878662109375 * 2 ^ 494 : Nat) : Int) : Int) = (2847278755337289344772071719078840454686202385064330735250412973162632415309159760725543977987131260892184860252511635335416367273025479795085405273771208431262355843 : Int) * 200000000000000000000 * ((47206878662109375 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G015082P01AtanShifted.lo) = N3.frac (2847278755337289344772071719078840454686202385064330735250412973162632415309159760725543977987131260892184860252511635335416367273025479795085405273771208431262355843) (((47206878662109375 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G015082P01AtanPositive.lo = N3.frac (569455751067018569879108164272056642119385047728266416859234488579643437414957609295531090995225055896255176899926612516200886533242236223356900174026616907097101849) (((9441375732421875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_d4b138b21dc59943
  have hBridge46 : q11EdgeS004G015082P01AtanPositive.hi = N3.frac (2847278755337289344772071719078840454686202385064330735250412973162632415309159760725543977987131260892184860252511635335416367273025479795085405273771208431262355843) (((47206878662109375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_65f41677ee09f250
  have hInt47 : (((9441375732421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9441375732421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9441375732421874)
  have hInt48 : (((9441375732421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9441375732421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9441375732421874)
  have hInt49 : (569455751067018569879108164272056642119385047728266416859234488579643437414957609295531090995225055896255176899926612516200886533242236223356900174026616907097101849 : Int) * ((9441375732421875 * 2 ^ 494 : Nat) : Int) = (569455751067018569879108164272056642119385047728266416859234488579643437414957609295531090995225055896255176899926612516200886533242236223356900174026616907097101849 : Int) * ((9441375732421875 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G015082P01AtanShifted.hi) = q11EdgeS004G015082P01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((47206878662109375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 47206878662109375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 47206878662109374)
  have hInt52 : (((47206878662109375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 47206878662109375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 47206878662109374)
  have hInt53 : (2847278755337289344772071719078840454686202385064330735250412973162632415309159760725543977987131260892184860252511635335416367273025479795085405273771208431262355843 : Int) * ((47206878662109375 * 2 ^ 494 : Nat) : Int) = (2847278755337289344772071719078840454686202385064330735250412973162632415309159760725543977987131260892184860252511635335416367273025479795085405273771208431262355843 : Int) * ((47206878662109375 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G015082P01AtanShifted.lo) = q11EdgeS004G015082P01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G015082P01AtanValue_exact : atanI q11EdgeS004G015082P01AtanArgument = q11EdgeS004G015082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G015082P01AtanArgument q11EdgeS004G015082P01AtanMagnitude q11EdgeS004G015082P01AtanPositive q11EdgeS004G015082P01AtanValue
    q11EdgeS004G015082P01AtanMagnitude_exact q11EdgeS004G015082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G015082P01AtanArgument = N3.frac (4798472379062467087) (1981100289843750000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1981100289843750000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1981100289843749999 rfl
  have hInt7 : (0 : Int) * 1981100289843750000 ≤ (4798472379062467087 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4798472379062467087 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G015082P01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G015082P01AtanPositive.lo = N3.frac (569455751067018569879108164272056642119385047728266416859234488579643437414957609295531090995225055896255176899926612516200886533242236223356900174026616907097101849) (((9441375732421875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_d4b138b21dc59943
  have hBridge10 : q11EdgeS004G015082P01AtanPositive.hi = N3.frac (2847278755337289344772071719078840454686202385064330735250412973162632415309159760725543977987131260892184860252511635335416367273025479795085405273771208431262355843) (((47206878662109375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_65f41677ee09f250
  have hInt11 : 0 < ((9441375732421875 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 9441375732421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9441375732421874)
  have hInt12 : (1296601950505 : Int) * ((9441375732421875 * 2 ^ 494 : Nat) : Int) ≤ (569455751067018569879108164272056642119385047728266416859234488579643437414957609295531090995225055896255176899926612516200886533242236223356900174026616907097101849 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 131464027065293621283503366716678462863278550288421810123184131512051566882370326033099988574550834289256766472119487328854446146605113275458623872697020886049357824 rfl
  have hInt13 : (569455751067018569879108164272056642119385047728266416859234488579643437414957609295531090995225055896255176899926612516200886533242236223356900174026616907097101849 : Int) * 1099511627776 < ((1296601950505 : Int)+1) * ((9441375732421875 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 351431451811711427008337454766951950057207724905065914775341710679998123966312168329259861743083079999528961935723099650285162591284793357858137727302979113950642175 rfl
  have hBridge14 : (rdn q11EdgeS004G015082P01AtanPositive.lo) = N3.frac (1296601950505) 1099511627776 := root129_rdn_cert (1296601950505 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((47206878662109375 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 47206878662109375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 47206878662109374)
  have hInt16 : ((1296601950507 : Int)-1) * ((47206878662109375 * 2 ^ 494 : Nat) : Int) < (2847278755337289344772071719078840454686202385064330735250412973162632415309159760725543977987131260892184860252511635335416367273025479795085405273771208431262355843 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 657914947793388243447752897002910180461503929223731546983870731336607345515880665173320075665509653818789837196494606928230268574048803987829452459848279449474695167 rfl
  have hInt17 : (2847278755337289344772071719078840454686202385064330735250412973162632415309159760725543977987131260892184860252511635335416367273025479795085405273771208431262355843 : Int) * 1099511627776 ≤ (1296601950507 : Int) * ((47206878662109375 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1756562446591636998011451210415241884140927446743707077508758479623641108727531806638479175922659917625138804842718327967467775115400729178754355540151720550525304832 rfl
  have hBridge18 : (rup q11EdgeS004G015082P01AtanPositive.hi) = N3.frac (1296601950507) 1099511627776 := root129_rup_cert (1296601950507 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G015082P01AtanValue.lo = N3.frac (1296601950505) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G015082P01AtanValue.hi = N3.frac (1296601950507) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1296601950505 : Int) * 1099511627776 = (1296601950505 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G015082P01AtanPositive.lo) = q11EdgeS004G015082P01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1296601950507 : Int) * 1099511627776 = (1296601950507 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G015082P01AtanPositive.hi) = q11EdgeS004G015082P01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G015082P01 : EV := ⟨⟨((236160834567 : Rat) / 1099511627776), ((59040208643 : Rat) / 274877906944)⟩, ⟨((349719363817 : Rat) / 549755813888), ((1398877455271 : Rat) / 2199023255552)⟩, ⟨((1296601950505 : Rat) / 1099511627776), ((1296601950507 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G015082P01AtU_exact : edge q11EdgeS004G015082P01U q11EdgeS004G015082Y = q11EdgeS004G015082P01 := by
  refine q11Edge082_exact q11EdgeS004G015082P01U q11EdgeS004G015082Y q11EdgeS004G015082P01LogArgument q11EdgeS004G015082P01AtanArgument q11EdgeS004G015082P01LogValue q11EdgeS004G015082P01AtanValue q11EdgeS004G015082P01
    q11EdgeS004G015082P01LogArgument_exact q11EdgeS004G015082P01AtanArgument_exact q11EdgeS004G015082P01LogValue_exact q11EdgeS004G015082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G015082P01U = N3.frac (4798472379062467087) (2747956663533002500) := rfl
  have hBridge5 : q11EdgeS004G015082Y = N3.frac (792440115937500) (1099182665413201) := rfl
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
  have hInt17 : 0 < (2747956663533002500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2747956663533002499 rfl
  have hInt18 : (0 : Int) * 2747956663533002500 ≤ (4798472379062467087 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4798472379062467087 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G015082P01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1099182665413201 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099182665413200 rfl
  have hInt22 : (0 : Int) * 1099182665413201 ≤ (792440115937500 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 792440115937500 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G015082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G015082P01LogValue.lo = N3.frac (349719363817) (274877906944) := rfl
  have hBridge25 : q11EdgeS004G015082P01LogValue.hi = N3.frac (1398877455271) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (349719363817 : Int) * (549755813888 : Int) = (349719363817 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G015082P01LogValue.lo) = N3.frac (349719363817) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1398877455271 : Int) * (2199023255552 : Int) = (1398877455271 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G015082P01LogValue.hi) = N3.frac (1398877455271) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G015082P01AtanValue.lo = N3.frac (1296601950505) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G015082P01AtanValue.hi = N3.frac (1296601950507) (1099511627776) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((349719363817 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-200036450071 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G015082P01LogValue.lo) - (1 : Rat)) = N3.frac (-200036450071) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (2747956663533002500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1510705152089538758935838720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4798472379062467087 : Int) * (-200036450071 : Int) * (1510705152089538758935838720000 : Int) = (-959869380471401783238756313177 : Int) * 2747956663533002500 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS004G015082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G015082P01LogValue.lo) - (1 : Rat))) = N3.frac (-959869380471401783238756313177) (1510705152089538758935838720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1099182665413201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (302141030417907751787167744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (792440115937500 : Int) * (1296601950505 : Int) * (302141030417907751787167744 : Int) = (256869849995742709168359375 : Int) * 1099182665413201 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G015082Y * q11EdgeS004G015082P01AtanValue.lo) = N3.frac (256869849995742709168359375) (302141030417907751787167744) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1510705152089538758935838720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (302141030417907751787167744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1510705152089538758935838720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-959869380471401783238756313177 : Int) * 302141030417907751787167744 + (256869849995742709168359375 : Int) * 1510705152089538758935838720000) * (1510705152089538758935838720000 : Int) = (324479869507311762603040561823 : Int) * 1510705152089538758935838720000 * 302141030417907751787167744 := rfl
  have hBridge57 : ((q11EdgeS004G015082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G015082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G015082Y * q11EdgeS004G015082P01AtanValue.lo)) = N3.frac (324479869507311762603040561823) (1510705152089538758935838720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1398877455271 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-800145800281 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G015082P01LogValue.hi) - (1 : Rat)) = N3.frac (-800145800281) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (2747956663533002500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (6042820608358155035743354880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (4798472379062467087 : Int) * (-800145800281 : Int) * (6042820608358155035743354880000 : Int) = (-3839477521871211715817837851447 : Int) * 2747956663533002500 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G015082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G015082P01LogValue.hi) - (1 : Rat))) = N3.frac (-3839477521871211715817837851447) (6042820608358155035743354880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1099182665413201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (302141030417907751787167744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (792440115937500 : Int) * (1296601950507 : Int) * (302141030417907751787167744 : Int) = (256869849996138929226328125 : Int) * 1099182665413201 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G015082Y * q11EdgeS004G015082P01AtanValue.hi) = N3.frac (256869849996138929226328125) (302141030417907751787167744) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (6042820608358155035743354880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (302141030417907751787167744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (147385868496540366725447680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-3839477521871211715817837851447 : Int) * 302141030417907751787167744 + (256869849996138929226328125 : Int) * 6042820608358155035743354880000) * (147385868496540366725447680000 : Int) = (31656572635404069968505479233 : Int) * 6042820608358155035743354880000 * 302141030417907751787167744 := rfl
  have hBridge77 : ((q11EdgeS004G015082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G015082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G015082Y * q11EdgeS004G015082P01AtanValue.hi)) = N3.frac (31656572635404069968505479233) (147385868496540366725447680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1510705152089538758935838720000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (236160834567 : Int) * 1510705152089538758935838720000 ≤ (324479869507311762603040561823 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 396286013199710135647257755648 rfl
  have hInt80 : (324479869507311762603040561823 : Int) * 1099511627776 < ((236160834567 : Int)+1) * 1510705152089538758935838720000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1114419138889828623288580964351 rfl
  have hBridge81 : (rdn ((q11EdgeS004G015082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G015082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G015082Y * q11EdgeS004G015082P01AtanValue.lo))) = N3.frac (236160834567) 1099511627776 := root129_rdn_cert (236160834567 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (147385868496540366725447680000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((236160834572 : Int)-1) * 147385868496540366725447680000 < (31656572635404069968505479233 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 47677106494733993055048695807 rfl
  have hInt84 : (31656572635404069968505479233 : Int) * 1099511627776 ≤ (236160834572 : Int) * 147385868496540366725447680000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 99708762001806373670398984192 rfl
  have hBridge85 : (rup ((q11EdgeS004G015082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G015082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G015082Y * q11EdgeS004G015082P01AtanValue.hi))) = N3.frac (236160834572) 1099511627776 := root129_rup_cert (236160834572 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G015082P01.g.lo = N3.frac (236160834567) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (236160834567 : Int) * 1099511627776 = (236160834567 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G015082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G015082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G015082Y * q11EdgeS004G015082P01AtanValue.lo))) = q11EdgeS004G015082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G015082P01.g.hi = N3.frac (59040208643) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (236160834572 : Int) * 274877906944 = (59040208643 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G015082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G015082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G015082Y * q11EdgeS004G015082P01AtanValue.hi))) = q11EdgeS004G015082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G015082P01.l.lo = N3.frac (349719363817) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (349719363817 : Int) * 549755813888 = (349719363817 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G015082P01LogValue.lo) = q11EdgeS004G015082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G015082P01.l.hi = N3.frac (1398877455271) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1398877455271 : Int) * 2199023255552 = (1398877455271 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G015082P01LogValue.hi) = q11EdgeS004G015082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G015082P01.a.lo = N3.frac (1296601950505) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1296601950505 : Int) * 1099511627776 = (1296601950505 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G015082P01AtanValue.lo = q11EdgeS004G015082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G015082P01.a.hi = N3.frac (1296601950507) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1296601950507 : Int) * 1099511627776 = (1296601950507 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G015082P01AtanValue.hi = q11EdgeS004G015082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G015082P01_exact : edge (q11EdgeS004G015082X - pinnedEdge 1) q11EdgeS004G015082Y = q11EdgeS004G015082P01 := by
  rw [q11EdgeS004G015082P01U_exact]
  exact q11EdgeS004G015082P01AtU_exact

end Li2Lean.P0.Q11Data
end
