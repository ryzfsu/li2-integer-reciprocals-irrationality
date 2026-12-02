/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G014.Coordinates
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
def q11EdgeS003G014082E2U : Rat := ((75224043831662863289 : Rat) / 202816461802779805000)
def q11EdgeS003G014082E2LogArgument : Rat := ((8612618238379450750872833028057903897521 : Rat) / 41134517178198439669195625315838025000000)
def q11EdgeS003G014082E2AtanArgument : Rat := ((75224043831662863289 : Rat) / 54350358490000000000)
theorem q11EdgeS003G014082E2U_exact : q11EdgeS003G014082X - 2 = q11EdgeS003G014082E2U := by
  have hBridge1 : q11EdgeS003G014082X = N3.frac (480856967437222473289) (202816461802779805000) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (202816461802779805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (202816461802779805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((480856967437222473289 : Int) * 1 - (2 : Int) * 202816461802779805000) * (202816461802779805000 : Int) = (75224043831662863289 : Int) * 202816461802779805000 * 1 := rfl
  have hBridge7 : (q11EdgeS003G014082X - (2 : Rat)) = N3.frac (75224043831662863289) (202816461802779805000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G014082E2U = N3.frac (75224043831662863289) (202816461802779805000) := rfl
  have hInt9 : (202816461802779805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (202816461802779805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (75224043831662863289 : Int) * 202816461802779805000 = (75224043831662863289 : Int) * 202816461802779805000 := rfl
  have hBridge12 : (q11EdgeS003G014082X - (2 : Rat)) = q11EdgeS003G014082E2U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G014082E2LogArgument_exact : q11EdgeS003G014082E2U ^ 2 + q11EdgeS003G014082Y ^ 2 = q11EdgeS003G014082E2LogArgument := by
  have hBridge1 : q11EdgeS003G014082E2U = N3.frac (75224043831662863289) (202816461802779805000) := rfl
  have hInt2 : (202816461802779805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (202816461802779805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (41134517178198439669195625315838025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (75224043831662863289 : Int) * (75224043831662863289 : Int) * (41134517178198439669195625315838025000000 : Int) = (5658656770387935670772833028057903897521 : Int) * 202816461802779805000 * 202816461802779805000 := rfl
  have hBridge6 : (q11EdgeS003G014082E2U * q11EdgeS003G014082E2U) = N3.frac (5658656770387935670772833028057903897521) (41134517178198439669195625315838025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082E2U ^ 2) = (q11EdgeS003G014082E2U * q11EdgeS003G014082E2U) := pow_two q11EdgeS003G014082E2U
  have hBridge8 : (q11EdgeS003G014082E2U ^ 2) = N3.frac (5658656770387935670772833028057903897521) (41134517178198439669195625315838025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G014082Y = N3.frac (10870071698000000) (40563292360555961) := rfl
  have hInt10 : (40563292360555961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (40563292360555961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1645380687127937586767825012633521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (10870071698000000 : Int) * (10870071698000000 : Int) * (1645380687127937586767825012633521 : Int) = (118158458719660603204000000000000 : Int) * 40563292360555961 * 40563292360555961 := rfl
  have hBridge14 : (q11EdgeS003G014082Y * q11EdgeS003G014082Y) = N3.frac (118158458719660603204000000000000) (1645380687127937586767825012633521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G014082Y ^ 2) = (q11EdgeS003G014082Y * q11EdgeS003G014082Y) := pow_two q11EdgeS003G014082Y
  have hBridge16 : (q11EdgeS003G014082Y ^ 2) = N3.frac (118158458719660603204000000000000) (1645380687127937586767825012633521) := hBridge15.trans hBridge14
  have hInt17 : (41134517178198439669195625315838025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1645380687127937586767825012633521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (41134517178198439669195625315838025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((5658656770387935670772833028057903897521 : Int) * 1645380687127937586767825012633521 + (118158458719660603204000000000000 : Int) * 41134517178198439669195625315838025000000) * (41134517178198439669195625315838025000000 : Int) = (8612618238379450750872833028057903897521 : Int) * 41134517178198439669195625315838025000000 * 1645380687127937586767825012633521 := rfl
  have hBridge21 : ((q11EdgeS003G014082E2U ^ 2) + (q11EdgeS003G014082Y ^ 2)) = N3.frac (8612618238379450750872833028057903897521) (41134517178198439669195625315838025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G014082E2LogArgument = N3.frac (8612618238379450750872833028057903897521) (41134517178198439669195625315838025000000) := rfl
  have hInt23 : (41134517178198439669195625315838025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (41134517178198439669195625315838025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8612618238379450750872833028057903897521 : Int) * 41134517178198439669195625315838025000000 = (8612618238379450750872833028057903897521 : Int) * 41134517178198439669195625315838025000000 := rfl
  have hBridge26 : ((q11EdgeS003G014082E2U ^ 2) + (q11EdgeS003G014082Y ^ 2)) = q11EdgeS003G014082E2LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G014082E2AtanArgument_exact : q11EdgeS003G014082E2U / q11EdgeS003G014082Y = q11EdgeS003G014082E2AtanArgument := by
  have hBridge1 : q11EdgeS003G014082E2U = N3.frac (75224043831662863289) (202816461802779805000) := rfl
  have hBridge2 : q11EdgeS003G014082Y = N3.frac (10870071698000000) (40563292360555961) := rfl
  have hInt3 : (202816461802779805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40563292360555961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (54350358490000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (10870071698000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (75224043831662863289 : Int) * 40563292360555961 * (54350358490000000000 : Int) = (75224043831662863289 : Int) * 202816461802779805000 * (10870071698000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G014082E2U / q11EdgeS003G014082Y) = N3.frac (75224043831662863289) (54350358490000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G014082E2AtanArgument = N3.frac (75224043831662863289) (54350358490000000000) := rfl
  have hInt10 : (54350358490000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (54350358490000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (75224043831662863289 : Int) * 54350358490000000000 = (75224043831662863289 : Int) * 54350358490000000000 := rfl
  have hBridge13 : (q11EdgeS003G014082E2U / q11EdgeS003G014082Y) = q11EdgeS003G014082E2AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G014082E2LogK : Int := -2
def q11EdgeS003G014082E2LogDown : Rat := ((920849403207 : Rat) / 1099511627776)
def q11EdgeS003G014082E2LogUp : Rat := ((115106175401 : Rat) / 137438953472)
def q11EdgeS003G014082E2LogY : Rat := ((-178662224569 : Rat) / 2020361030983)
theorem q11EdgeS003G014082E2LogK_exact : logRed q11EdgeS003G014082E2LogArgument = q11EdgeS003G014082E2LogK := by
  have hBridge1 : q11EdgeS003G014082E2LogArgument = N3.frac (8612618238379450750872833028057903897521) (41134517178198439669195625315838025000000) := rfl
  have hInt2 : (41134517178198439669195625315838025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-6856886652900812511649242155606342795119 : Int) * 8612618238379450750872833028057903897521 + (1435673762486121810617387424760458042771 : Int) * 41134517178198439669195625315838025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G014082E2LogArgument.num = (8612618238379450750872833028057903897521 : Int) ∧ q11EdgeS003G014082E2LogArgument.den = (41134517178198439669195625315838025000000 : Nat) := N3.canonical hInt2 (-6856886652900812511649242155606342795119) (1435673762486121810617387424760458042771) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 132 ≤ 8612618238379450750872833028057903897521 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (8612618238379450750872833028057903897521 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 8612618238379450750872833028057903897521 = 132 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 134 ≤ 41134517178198439669195625315838025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (41134517178198439669195625315838025000000 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 41134517178198439669195625315838025000000 = 134 := N3.log2 hInt8 hInt9
  have hInt11 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt12 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge13 : ((2 : Rat) ^ 2) = 4 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 4) = N3.frac (1) (4) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-2 : Int) = ((1 : Rat) / 4) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 2 = ((1 : Rat) / 4); rw [hBridge13]
  have hBridge16 : pow2z (-2 : Int) = ((1 : Rat) / 4) := hBridge15
  have hBridge17 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge16.trans hBridge14
  have hInt18 : (41134517178198439669195625315838025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10283629294549609917298906328959506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8612618238379450750872833028057903897521 : Int) * 4 * (10283629294549609917298906328959506250000 : Int) = (8612618238379450750872833028057903897521 : Int) * 41134517178198439669195625315838025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS003G014082E2LogArgument / pow2z (-2 : Int)) = N3.frac (8612618238379450750872833028057903897521) (10283629294549609917298906328959506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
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
  have hInt40 : 0 < (10283629294549609917298906328959506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10283629294549609917298906328959506249999 rfl
  have hInt41 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt42 : (8612618238379450750872833028057903897521 : Int) * 3 ≤ (4 : Int) * 10283629294549609917298906328959506250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15296662463060087416577126231664313307437 rfl
  have hBridge43 : (q11EdgeS003G014082E2LogArgument / pow2z (-2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge23, hBridge31] using N3.le hInt40 hInt41 hInt42
  have hInt44 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt45 : 0 < (10283629294549609917298906328959506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10283629294549609917298906328959506249999 rfl
  have hInt46 : (2 : Int) * 10283629294549609917298906328959506250000 ≤ (8612618238379450750872833028057903897521 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5270596126039132418020686426254699192563 rfl
  have hBridge47 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G014082E2LogArgument / pow2z (-2 : Int)) := by simpa only [hBridge39, hBridge23] using N3.le hInt44 hInt45 hInt46
  have hInt48 : (132 : Int) - 134 = -2 := rfl
  have he : (Nat.log2 q11EdgeS003G014082E2LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G014082E2LogArgument.den : Int) = -2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 8612618238379450750872833028057903897521 : Int) - (Nat.log2 41134517178198439669195625315838025000000 : Int)) = -2
    rw [hBridge7, hBridge10]
    exact hInt48
  exact root129_logRed_middle q11EdgeS003G014082E2LogArgument (-2) he hBridge43 hBridge47
theorem q11EdgeS003G014082E2LogDown_exact : rdn (q11EdgeS003G014082E2LogArgument / pow2z q11EdgeS003G014082E2LogK) = q11EdgeS003G014082E2LogDown := by
  have hInt1 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt2 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge3 : ((2 : Rat) ^ 2) = 4 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 4) = N3.frac (1) (4) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-2 : Int) = ((1 : Rat) / 4) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 2 = ((1 : Rat) / 4); rw [hBridge3]
  have hBridge6 : pow2z (-2 : Int) = ((1 : Rat) / 4) := hBridge5
  have hBridge7 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS003G014082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS003G014082E2LogK]
  have hBridge9 : pow2z q11EdgeS003G014082E2LogK = N3.frac (1) (4) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS003G014082E2LogArgument = N3.frac (8612618238379450750872833028057903897521) (41134517178198439669195625315838025000000) := rfl
  have hInt11 : (41134517178198439669195625315838025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (10283629294549609917298906328959506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (8612618238379450750872833028057903897521 : Int) * 4 * (10283629294549609917298906328959506250000 : Int) = (8612618238379450750872833028057903897521 : Int) * 41134517178198439669195625315838025000000 * (1 : Int) := rfl
  have hBridge16 : (q11EdgeS003G014082E2LogArgument / pow2z q11EdgeS003G014082E2LogK) = N3.frac (8612618238379450750872833028057903897521) (10283629294549609917298906328959506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (10283629294549609917298906328959506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt18 : (920849403207 : Int) * 10283629294549609917298906328959506250000 ≤ (8612618238379450750872833028057903897521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5824781241667577000444442764002857393296 rfl
  have hInt19 : (8612618238379450750872833028057903897521 : Int) * 1099511627776 < ((920849403207 : Int)+1) * 10283629294549609917298906328959506250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4458848052882032916854463564956648856703 rfl
  have hBridge20 : (rdn (q11EdgeS003G014082E2LogArgument / pow2z q11EdgeS003G014082E2LogK)) = N3.frac (920849403207) 1099511627776 := root129_rdn_cert (920849403207 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS003G014082E2LogDown = N3.frac (920849403207) (1099511627776) := rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (920849403207 : Int) * 1099511627776 = (920849403207 : Int) * 1099511627776 := rfl
  have hBridge25 : (rdn (q11EdgeS003G014082E2LogArgument / pow2z q11EdgeS003G014082E2LogK)) = q11EdgeS003G014082E2LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS003G014082E2LogUp_exact : rup (q11EdgeS003G014082E2LogArgument / pow2z q11EdgeS003G014082E2LogK) = q11EdgeS003G014082E2LogUp := by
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
  have hBridge15 : pow2z q11EdgeS003G014082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS003G014082E2LogK]
  have hBridge16 : pow2z q11EdgeS003G014082E2LogK = N3.frac (1) (4) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS003G014082E2LogArgument = N3.frac (8612618238379450750872833028057903897521) (41134517178198439669195625315838025000000) := rfl
  have hInt18 : (41134517178198439669195625315838025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10283629294549609917298906328959506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8612618238379450750872833028057903897521 : Int) * 4 * (10283629294549609917298906328959506250000 : Int) = (8612618238379450750872833028057903897521 : Int) * 41134517178198439669195625315838025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS003G014082E2LogArgument / pow2z q11EdgeS003G014082E2LogK) = N3.frac (8612618238379450750872833028057903897521) (10283629294549609917298906328959506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (10283629294549609917298906328959506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt25 : ((920849403208 : Int)-1) * 10283629294549609917298906328959506250000 < (8612618238379450750872833028057903897521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5824781241667577000444442764002857393295 rfl
  have hInt26 : (8612618238379450750872833028057903897521 : Int) * 1099511627776 ≤ (920849403208 : Int) * 10283629294549609917298906328959506250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4458848052882032916854463564956648856704 rfl
  have hBridge27 : (rup (q11EdgeS003G014082E2LogArgument / pow2z q11EdgeS003G014082E2LogK)) = N3.frac (920849403208) 1099511627776 := root129_rup_cert (920849403208 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS003G014082E2LogUp = N3.frac (115106175401) (137438953472) := rfl
  have hInt29 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (920849403208 : Int) * 137438953472 = (115106175401 : Int) * 1099511627776 := rfl
  have hBridge32 : (rup (q11EdgeS003G014082E2LogArgument / pow2z q11EdgeS003G014082E2LogK)) = q11EdgeS003G014082E2LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS003G014082E2LogY_exact : logCoordinate q11EdgeS003G014082E2LogDown = q11EdgeS003G014082E2LogY := by
  have hBridge1 : q11EdgeS003G014082E2LogDown = N3.frac (920849403207) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((920849403207 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-178662224569 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G014082E2LogDown - (1 : Rat)) = N3.frac (-178662224569) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((920849403207 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2020361030983 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G014082E2LogDown + (1 : Rat)) = N3.frac (2020361030983) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2020361030983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2020361030983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-178662224569 : Int) * 1099511627776 * (2020361030983 : Int) = (-178662224569 : Int) * 1099511627776 * (2020361030983 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G014082E2LogDown - (1 : Rat)) / (q11EdgeS003G014082E2LogDown + (1 : Rat))) = N3.frac (-178662224569) (2020361030983) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G014082E2LogDown = ((q11EdgeS003G014082E2LogDown - (1 : Rat)) / (q11EdgeS003G014082E2LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G014082E2LogDown = N3.frac (-178662224569) (2020361030983) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G014082E2LogY = N3.frac (-178662224569) (2020361030983) := rfl
  have hInt23 : (2020361030983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2020361030983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-178662224569 : Int) * 2020361030983 = (-178662224569 : Int) * 2020361030983 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G014082E2LogDown = q11EdgeS003G014082E2LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G014082E2LogH0 : Rat := ((3936669798569489576508393002158563896834476680360938580717819361927882444066610742078922878548980372367423693096370742194892972 : Rat) / 3926386707786739670876727477393950805152113411744834420466875879941210899876699609692371648824705529592475184410853026487505785)
def q11EdgeS003G014082E2LogH1 : Rat := ((322150044393808210790167928938883900311263361851405943809650664248304136379547035901294703602759199267 : Rat) / 961911472364589728980265931221491764913374606846858636217231467643906574522941502875780130354537173065)
def q11EdgeS003G014082E2LogH2 : Rat := ((47395924517317123996629617244198072183820123205338032057182021458710479600992 : Rat) / 235655260046501967785555771472866194157775924928523981973828043329212143746585)
def q11EdgeS003G014082E2LogH3 : Rat := ((1659592276661208694635074814074679993734608526126735 : Rat) / 11546468294233182383716788649903641044740055259964053)
def q11EdgeS003G014082E2LogH4 : Rat := ((45187727365053091630531028 : Rat) / 404104010855954377908682611)
def q11EdgeS003G014082E2LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G014082E2LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G014082E2LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G014082E2LogP1 : Rat := ((31920190487943787235761 : Rat) / 4081858695514690685946289)
def q11EdgeS003G014082E2LogP2 : Rat := ((1018898560786617033859271331157599389397249121 : Rat) / 16661570410148892328595654617465571493131392871521)
def q11EdgeS003G014082E2LogP3 : Rat := ((32523436148200587737312532161717189358709985616081163126846077016081 : Rat) / 68010176059596527499438895085964269598203730138102159299806073110883735569)
def q11EdgeS003G014082E2LogP4 : Rat := ((1038154277173039526760131961889080321680122589426235879054916633418885860658581002135272641 : Rat) / 277607928532349128132832880583403106757106668642672045084338085900117337524658442388392534012853441)
def q11EdgeS003G014082E2LogP5 : Rat := ((33138082283237014310510348177191804765683629852486124872761033159939986422103555300520586025389524371445480114801 : Rat) / 1133156337023590092605116155092049294416194346823906037652778031729065194769610276967495425346235362075750413971386154830449)
def q11EdgeS003G014082E2LogP6 : Rat := ((1057773898886080682837152109203970997691273384116264155792927396083477707411673291218524623203272559840046853769431618775552528732598561 : Rat) / 4625384047657316652003104402075306651291453694075744471879719304875061987260196201173623939051033880792489595152406774296550595319823887735915753761)
theorem q11EdgeS003G014082E2LogH6_exact : hsum (q11EdgeS003G014082E2LogY ^ 2) 6 0 = q11EdgeS003G014082E2LogH6 := by
  have hBridge1 : q11EdgeS003G014082E2LogY = N3.frac (-178662224569) (2020361030983) := rfl
  have hInt2 : (2020361030983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2020361030983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4081858695514690685946289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-178662224569 : Int) * (-178662224569 : Int) * (4081858695514690685946289 : Int) = (31920190487943787235761 : Int) * 2020361030983 * 2020361030983 := rfl
  have hBridge6 : (q11EdgeS003G014082E2LogY * q11EdgeS003G014082E2LogY) = N3.frac (31920190487943787235761) (4081858695514690685946289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082E2LogY ^ 2) = (q11EdgeS003G014082E2LogY * q11EdgeS003G014082E2LogY) := pow_two q11EdgeS003G014082E2LogY
  have hBridge8 : (q11EdgeS003G014082E2LogY ^ 2) = N3.frac (31920190487943787235761) (4081858695514690685946289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G014082E2LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G014082E2LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G014082E2LogH5_exact : hsum (q11EdgeS003G014082E2LogY ^ 2) 5 1 = q11EdgeS003G014082E2LogH5 := by
  have hBridge1 : q11EdgeS003G014082E2LogY = N3.frac (-178662224569) (2020361030983) := rfl
  have hInt2 : (2020361030983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2020361030983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4081858695514690685946289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-178662224569 : Int) * (-178662224569 : Int) * (4081858695514690685946289 : Int) = (31920190487943787235761 : Int) * 2020361030983 * 2020361030983 := rfl
  have hBridge6 : (q11EdgeS003G014082E2LogY * q11EdgeS003G014082E2LogY) = N3.frac (31920190487943787235761) (4081858695514690685946289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082E2LogY ^ 2) = (q11EdgeS003G014082E2LogY * q11EdgeS003G014082E2LogY) := pow_two q11EdgeS003G014082E2LogY
  have hBridge8 : (q11EdgeS003G014082E2LogY ^ 2) = N3.frac (31920190487943787235761) (4081858695514690685946289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G014082E2LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G014082E2LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4081858695514690685946289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31920190487943787235761 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4081858695514690685946289 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G014082E2LogY ^ 2) * q11EdgeS003G014082E2LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G014082E2LogY ^ 2) * q11EdgeS003G014082E2LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G014082E2LogY ^ 2) * q11EdgeS003G014082E2LogH6)) = q11EdgeS003G014082E2LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G014082E2LogY ^ 2) 5 0 q11EdgeS003G014082E2LogH6 q11EdgeS003G014082E2LogH5 q11EdgeS003G014082E2LogH6_exact hBridge32
theorem q11EdgeS003G014082E2LogH4_exact : hsum (q11EdgeS003G014082E2LogY ^ 2) 4 2 = q11EdgeS003G014082E2LogH4 := by
  have hBridge1 : q11EdgeS003G014082E2LogY = N3.frac (-178662224569) (2020361030983) := rfl
  have hInt2 : (2020361030983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2020361030983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4081858695514690685946289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-178662224569 : Int) * (-178662224569 : Int) * (4081858695514690685946289 : Int) = (31920190487943787235761 : Int) * 2020361030983 * 2020361030983 := rfl
  have hBridge6 : (q11EdgeS003G014082E2LogY * q11EdgeS003G014082E2LogY) = N3.frac (31920190487943787235761) (4081858695514690685946289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082E2LogY ^ 2) = (q11EdgeS003G014082E2LogY * q11EdgeS003G014082E2LogY) := pow_two q11EdgeS003G014082E2LogY
  have hBridge8 : (q11EdgeS003G014082E2LogY ^ 2) = N3.frac (31920190487943787235761) (4081858695514690685946289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G014082E2LogH4 = N3.frac (45187727365053091630531028) (404104010855954377908682611) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G014082E2LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4081858695514690685946289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (44900445650661597545409179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31920190487943787235761 : Int) * (1 : Int) * (44900445650661597545409179 : Int) = (31920190487943787235761 : Int) * 4081858695514690685946289 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G014082E2LogY ^ 2) * q11EdgeS003G014082E2LogH5) = N3.frac (31920190487943787235761) (44900445650661597545409179) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (44900445650661597545409179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (404104010855954377908682611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 44900445650661597545409179 + (31920190487943787235761 : Int) * 9) * (404104010855954377908682611 : Int) = (45187727365053091630531028 : Int) * 9 * 44900445650661597545409179 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G014082E2LogY ^ 2) * q11EdgeS003G014082E2LogH5)) = N3.frac (45187727365053091630531028) (404104010855954377908682611) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (404104010855954377908682611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (404104010855954377908682611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (45187727365053091630531028 : Int) * 404104010855954377908682611 = (45187727365053091630531028 : Int) * 404104010855954377908682611 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G014082E2LogY ^ 2) * q11EdgeS003G014082E2LogH5)) = q11EdgeS003G014082E2LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G014082E2LogY ^ 2) 4 1 q11EdgeS003G014082E2LogH5 q11EdgeS003G014082E2LogH4 q11EdgeS003G014082E2LogH5_exact hBridge32
theorem q11EdgeS003G014082E2LogH3_exact : hsum (q11EdgeS003G014082E2LogY ^ 2) 3 3 = q11EdgeS003G014082E2LogH3 := by
  have hBridge1 : q11EdgeS003G014082E2LogY = N3.frac (-178662224569) (2020361030983) := rfl
  have hInt2 : (2020361030983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2020361030983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4081858695514690685946289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-178662224569 : Int) * (-178662224569 : Int) * (4081858695514690685946289 : Int) = (31920190487943787235761 : Int) * 2020361030983 * 2020361030983 := rfl
  have hBridge6 : (q11EdgeS003G014082E2LogY * q11EdgeS003G014082E2LogY) = N3.frac (31920190487943787235761) (4081858695514690685946289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082E2LogY ^ 2) = (q11EdgeS003G014082E2LogY * q11EdgeS003G014082E2LogY) := pow_two q11EdgeS003G014082E2LogY
  have hBridge8 : (q11EdgeS003G014082E2LogY ^ 2) = N3.frac (31920190487943787235761) (4081858695514690685946289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G014082E2LogH3 = N3.frac (1659592276661208694635074814074679993734608526126735) (11546468294233182383716788649903641044740055259964053) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G014082E2LogH4 = N3.frac (45187727365053091630531028) (404104010855954377908682611) := rfl
  have hInt19 : (4081858695514690685946289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (404104010855954377908682611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1649495470604740340530969807129091577820007894280579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31920190487943787235761 : Int) * (45187727365053091630531028 : Int) * (1649495470604740340530969807129091577820007894280579 : Int) = (1442400865209764872015000992226916559228661692308 : Int) * 4081858695514690685946289 * 404104010855954377908682611 := rfl
  have hBridge23 : ((q11EdgeS003G014082E2LogY ^ 2) * q11EdgeS003G014082E2LogH4) = N3.frac (1442400865209764872015000992226916559228661692308) (1649495470604740340530969807129091577820007894280579) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1649495470604740340530969807129091577820007894280579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11546468294233182383716788649903641044740055259964053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1649495470604740340530969807129091577820007894280579 + (1442400865209764872015000992226916559228661692308 : Int) * 7) * (11546468294233182383716788649903641044740055259964053 : Int) = (1659592276661208694635074814074679993734608526126735 : Int) * 7 * 1649495470604740340530969807129091577820007894280579 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G014082E2LogY ^ 2) * q11EdgeS003G014082E2LogH4)) = N3.frac (1659592276661208694635074814074679993734608526126735) (11546468294233182383716788649903641044740055259964053) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11546468294233182383716788649903641044740055259964053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11546468294233182383716788649903641044740055259964053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1659592276661208694635074814074679993734608526126735 : Int) * 11546468294233182383716788649903641044740055259964053 = (1659592276661208694635074814074679993734608526126735 : Int) * 11546468294233182383716788649903641044740055259964053 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G014082E2LogY ^ 2) * q11EdgeS003G014082E2LogH4)) = q11EdgeS003G014082E2LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G014082E2LogY ^ 2) 3 2 q11EdgeS003G014082E2LogH4 q11EdgeS003G014082E2LogH3 q11EdgeS003G014082E2LogH4_exact hBridge32
theorem q11EdgeS003G014082E2LogH2_exact : hsum (q11EdgeS003G014082E2LogY ^ 2) 2 4 = q11EdgeS003G014082E2LogH2 := by
  have hBridge1 : q11EdgeS003G014082E2LogY = N3.frac (-178662224569) (2020361030983) := rfl
  have hInt2 : (2020361030983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2020361030983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4081858695514690685946289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-178662224569 : Int) * (-178662224569 : Int) * (4081858695514690685946289 : Int) = (31920190487943787235761 : Int) * 2020361030983 * 2020361030983 := rfl
  have hBridge6 : (q11EdgeS003G014082E2LogY * q11EdgeS003G014082E2LogY) = N3.frac (31920190487943787235761) (4081858695514690685946289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082E2LogY ^ 2) = (q11EdgeS003G014082E2LogY * q11EdgeS003G014082E2LogY) := pow_two q11EdgeS003G014082E2LogY
  have hBridge8 : (q11EdgeS003G014082E2LogY ^ 2) = N3.frac (31920190487943787235761) (4081858695514690685946289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G014082E2LogH2 = N3.frac (47395924517317123996629617244198072183820123205338032057182021458710479600992) (235655260046501967785555771472866194157775924928523981973828043329212143746585) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G014082E2LogH3 = N3.frac (1659592276661208694635074814074679993734608526126735) (11546468294233182383716788649903641044740055259964053) := rfl
  have hInt19 : (4081858695514690685946289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11546468294233182383716788649903641044740055259964053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (47131052009300393557111154294573238831555184985704796394765608665842428749317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31920190487943787235761 : Int) * (1659592276661208694635074814074679993734608526126735 : Int) * (47131052009300393557111154294573238831555184985704796394765608665842428749317 : Int) = (52974501603346087903692589924966670452987643926647132483282558573610170335 : Int) * 4081858695514690685946289 * 11546468294233182383716788649903641044740055259964053 := rfl
  have hBridge23 : ((q11EdgeS003G014082E2LogY ^ 2) * q11EdgeS003G014082E2LogH3) = N3.frac (52974501603346087903692589924966670452987643926647132483282558573610170335) (47131052009300393557111154294573238831555184985704796394765608665842428749317) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (47131052009300393557111154294573238831555184985704796394765608665842428749317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (235655260046501967785555771472866194157775924928523981973828043329212143746585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 47131052009300393557111154294573238831555184985704796394765608665842428749317 + (52974501603346087903692589924966670452987643926647132483282558573610170335 : Int) * 5) * (235655260046501967785555771472866194157775924928523981973828043329212143746585 : Int) = (47395924517317123996629617244198072183820123205338032057182021458710479600992 : Int) * 5 * 47131052009300393557111154294573238831555184985704796394765608665842428749317 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G014082E2LogY ^ 2) * q11EdgeS003G014082E2LogH3)) = N3.frac (47395924517317123996629617244198072183820123205338032057182021458710479600992) (235655260046501967785555771472866194157775924928523981973828043329212143746585) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (235655260046501967785555771472866194157775924928523981973828043329212143746585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (235655260046501967785555771472866194157775924928523981973828043329212143746585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (47395924517317123996629617244198072183820123205338032057182021458710479600992 : Int) * 235655260046501967785555771472866194157775924928523981973828043329212143746585 = (47395924517317123996629617244198072183820123205338032057182021458710479600992 : Int) * 235655260046501967785555771472866194157775924928523981973828043329212143746585 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G014082E2LogY ^ 2) * q11EdgeS003G014082E2LogH3)) = q11EdgeS003G014082E2LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G014082E2LogY ^ 2) 2 3 q11EdgeS003G014082E2LogH3 q11EdgeS003G014082E2LogH2 q11EdgeS003G014082E2LogH3_exact hBridge32
theorem q11EdgeS003G014082E2LogH1_exact : hsum (q11EdgeS003G014082E2LogY ^ 2) 1 5 = q11EdgeS003G014082E2LogH1 := by
  have hBridge1 : q11EdgeS003G014082E2LogY = N3.frac (-178662224569) (2020361030983) := rfl
  have hInt2 : (2020361030983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2020361030983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4081858695514690685946289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-178662224569 : Int) * (-178662224569 : Int) * (4081858695514690685946289 : Int) = (31920190487943787235761 : Int) * 2020361030983 * 2020361030983 := rfl
  have hBridge6 : (q11EdgeS003G014082E2LogY * q11EdgeS003G014082E2LogY) = N3.frac (31920190487943787235761) (4081858695514690685946289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082E2LogY ^ 2) = (q11EdgeS003G014082E2LogY * q11EdgeS003G014082E2LogY) := pow_two q11EdgeS003G014082E2LogY
  have hBridge8 : (q11EdgeS003G014082E2LogY ^ 2) = N3.frac (31920190487943787235761) (4081858695514690685946289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G014082E2LogH1 = N3.frac (322150044393808210790167928938883900311263361851405943809650664248304136379547035901294703602759199267) (961911472364589728980265931221491764913374606846858636217231467643906574522941502875780130354537173065) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G014082E2LogH2 = N3.frac (47395924517317123996629617244198072183820123205338032057182021458710479600992) (235655260046501967785555771472866194157775924928523981973828043329212143746585) := rfl
  have hInt19 : (4081858695514690685946289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (235655260046501967785555771472866194157775924928523981973828043329212143746585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (961911472364589728980265931221491764913374606846858636217231467643906574522941502875780130354537173065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31920190487943787235761 : Int) * (47395924517317123996629617244198072183820123205338032057182021458710479600992 : Int) * (961911472364589728980265931221491764913374606846858636217231467643906574522941502875780130354537173065 : Int) = (1512886938944967796745951865053312006805159569119731737240175033668611538566534942701326817913474912 : Int) * 4081858695514690685946289 * 235655260046501967785555771472866194157775924928523981973828043329212143746585 := rfl
  have hBridge23 : ((q11EdgeS003G014082E2LogY ^ 2) * q11EdgeS003G014082E2LogH2) = N3.frac (1512886938944967796745951865053312006805159569119731737240175033668611538566534942701326817913474912) (961911472364589728980265931221491764913374606846858636217231467643906574522941502875780130354537173065) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (961911472364589728980265931221491764913374606846858636217231467643906574522941502875780130354537173065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (961911472364589728980265931221491764913374606846858636217231467643906574522941502875780130354537173065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 961911472364589728980265931221491764913374606846858636217231467643906574522941502875780130354537173065 + (1512886938944967796745951865053312006805159569119731737240175033668611538566534942701326817913474912 : Int) * 3) * (961911472364589728980265931221491764913374606846858636217231467643906574522941502875780130354537173065 : Int) = (322150044393808210790167928938883900311263361851405943809650664248304136379547035901294703602759199267 : Int) * 3 * 961911472364589728980265931221491764913374606846858636217231467643906574522941502875780130354537173065 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G014082E2LogY ^ 2) * q11EdgeS003G014082E2LogH2)) = N3.frac (322150044393808210790167928938883900311263361851405943809650664248304136379547035901294703602759199267) (961911472364589728980265931221491764913374606846858636217231467643906574522941502875780130354537173065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (961911472364589728980265931221491764913374606846858636217231467643906574522941502875780130354537173065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (961911472364589728980265931221491764913374606846858636217231467643906574522941502875780130354537173065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (322150044393808210790167928938883900311263361851405943809650664248304136379547035901294703602759199267 : Int) * 961911472364589728980265931221491764913374606846858636217231467643906574522941502875780130354537173065 = (322150044393808210790167928938883900311263361851405943809650664248304136379547035901294703602759199267 : Int) * 961911472364589728980265931221491764913374606846858636217231467643906574522941502875780130354537173065 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G014082E2LogY ^ 2) * q11EdgeS003G014082E2LogH2)) = q11EdgeS003G014082E2LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G014082E2LogY ^ 2) 1 4 q11EdgeS003G014082E2LogH2 q11EdgeS003G014082E2LogH1 q11EdgeS003G014082E2LogH2_exact hBridge32
theorem q11EdgeS003G014082E2LogH0_exact : hsum (q11EdgeS003G014082E2LogY ^ 2) 0 6 = q11EdgeS003G014082E2LogH0 := by
  have hBridge1 : q11EdgeS003G014082E2LogY = N3.frac (-178662224569) (2020361030983) := rfl
  have hInt2 : (2020361030983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2020361030983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4081858695514690685946289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-178662224569 : Int) * (-178662224569 : Int) * (4081858695514690685946289 : Int) = (31920190487943787235761 : Int) * 2020361030983 * 2020361030983 := rfl
  have hBridge6 : (q11EdgeS003G014082E2LogY * q11EdgeS003G014082E2LogY) = N3.frac (31920190487943787235761) (4081858695514690685946289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082E2LogY ^ 2) = (q11EdgeS003G014082E2LogY * q11EdgeS003G014082E2LogY) := pow_two q11EdgeS003G014082E2LogY
  have hBridge8 : (q11EdgeS003G014082E2LogY ^ 2) = N3.frac (31920190487943787235761) (4081858695514690685946289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G014082E2LogH0 = N3.frac (3936669798569489576508393002158563896834476680360938580717819361927882444066610742078922878548980372367423693096370742194892972) (3926386707786739670876727477393950805152113411744834420466875879941210899876699609692371648824705529592475184410853026487505785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G014082E2LogH1 = N3.frac (322150044393808210790167928938883900311263361851405943809650664248304136379547035901294703602759199267) (961911472364589728980265931221491764913374606846858636217231467643906574522941502875780130354537173065) := rfl
  have hInt19 : (4081858695514690685946289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (961911472364589728980265931221491764913374606846858636217231467643906574522941502875780130354537173065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3926386707786739670876727477393950805152113411744834420466875879941210899876699609692371648824705529592475184410853026487505785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31920190487943787235761 : Int) * (322150044393808210790167928938883900311263361851405943809650664248304136379547035901294703602759199267 : Int) * (3926386707786739670876727477393950805152113411744834420466875879941210899876699609692371648824705529592475184410853026487505785 : Int) = (10283090782749905631665524764613091682363268616104160250943481986671544189911132386551229724274842774948508685517715707387187 : Int) * 4081858695514690685946289 * 961911472364589728980265931221491764913374606846858636217231467643906574522941502875780130354537173065 := rfl
  have hBridge23 : ((q11EdgeS003G014082E2LogY ^ 2) * q11EdgeS003G014082E2LogH1) = N3.frac (10283090782749905631665524764613091682363268616104160250943481986671544189911132386551229724274842774948508685517715707387187) (3926386707786739670876727477393950805152113411744834420466875879941210899876699609692371648824705529592475184410853026487505785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3926386707786739670876727477393950805152113411744834420466875879941210899876699609692371648824705529592475184410853026487505785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3926386707786739670876727477393950805152113411744834420466875879941210899876699609692371648824705529592475184410853026487505785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3926386707786739670876727477393950805152113411744834420466875879941210899876699609692371648824705529592475184410853026487505785 + (10283090782749905631665524764613091682363268616104160250943481986671544189911132386551229724274842774948508685517715707387187 : Int) * 1) * (3926386707786739670876727477393950805152113411744834420466875879941210899876699609692371648824705529592475184410853026487505785 : Int) = (3936669798569489576508393002158563896834476680360938580717819361927882444066610742078922878548980372367423693096370742194892972 : Int) * 1 * 3926386707786739670876727477393950805152113411744834420466875879941210899876699609692371648824705529592475184410853026487505785 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G014082E2LogY ^ 2) * q11EdgeS003G014082E2LogH1)) = N3.frac (3936669798569489576508393002158563896834476680360938580717819361927882444066610742078922878548980372367423693096370742194892972) (3926386707786739670876727477393950805152113411744834420466875879941210899876699609692371648824705529592475184410853026487505785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3926386707786739670876727477393950805152113411744834420466875879941210899876699609692371648824705529592475184410853026487505785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3926386707786739670876727477393950805152113411744834420466875879941210899876699609692371648824705529592475184410853026487505785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3936669798569489576508393002158563896834476680360938580717819361927882444066610742078922878548980372367423693096370742194892972 : Int) * 3926386707786739670876727477393950805152113411744834420466875879941210899876699609692371648824705529592475184410853026487505785 = (3936669798569489576508393002158563896834476680360938580717819361927882444066610742078922878548980372367423693096370742194892972 : Int) * 3926386707786739670876727477393950805152113411744834420466875879941210899876699609692371648824705529592475184410853026487505785 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G014082E2LogY ^ 2) * q11EdgeS003G014082E2LogH1)) = q11EdgeS003G014082E2LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G014082E2LogY ^ 2) 0 5 q11EdgeS003G014082E2LogH1 q11EdgeS003G014082E2LogH0 q11EdgeS003G014082E2LogH1_exact hBridge32
theorem q11EdgeS003G014082E2LogP0_exact : (q11EdgeS003G014082E2LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G014082E2LogP0 := by
  have hBridge1 : q11EdgeS003G014082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G014082E2LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G014082E2LogP1_exact : (q11EdgeS003G014082E2LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G014082E2LogP1 := by
  have hBridge1 : q11EdgeS003G014082E2LogP1 = N3.frac (31920190487943787235761) (4081858695514690685946289) := rfl
  have hBridge2 : q11EdgeS003G014082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G014082E2LogY = N3.frac (-178662224569) (2020361030983) := rfl
  have hInt4 : (2020361030983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2020361030983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4081858695514690685946289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-178662224569 : Int) * (-178662224569 : Int) * (4081858695514690685946289 : Int) = (31920190487943787235761 : Int) * 2020361030983 * 2020361030983 := rfl
  have hBridge8 : (q11EdgeS003G014082E2LogY * q11EdgeS003G014082E2LogY) = N3.frac (31920190487943787235761) (4081858695514690685946289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G014082E2LogY ^ 2) = (q11EdgeS003G014082E2LogY * q11EdgeS003G014082E2LogY) := pow_two q11EdgeS003G014082E2LogY
  have hBridge10 : (q11EdgeS003G014082E2LogY ^ 2) = N3.frac (31920190487943787235761) (4081858695514690685946289) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4081858695514690685946289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4081858695514690685946289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (31920190487943787235761 : Int) * (4081858695514690685946289 : Int) = (31920190487943787235761 : Int) * 1 * 4081858695514690685946289 := rfl
  have hBridge15 : (q11EdgeS003G014082E2LogP0 * (q11EdgeS003G014082E2LogY ^ 2)) = N3.frac (31920190487943787235761) (4081858695514690685946289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4081858695514690685946289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4081858695514690685946289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (31920190487943787235761 : Int) * 4081858695514690685946289 = (31920190487943787235761 : Int) * 4081858695514690685946289 := rfl
  have hBridge19 : (q11EdgeS003G014082E2LogP0 * (q11EdgeS003G014082E2LogY ^ 2)) = q11EdgeS003G014082E2LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G014082E2LogY ^ 2) 0 q11EdgeS003G014082E2LogP0 q11EdgeS003G014082E2LogP1 q11EdgeS003G014082E2LogP0_exact hBridge19
theorem q11EdgeS003G014082E2LogP2_exact : (q11EdgeS003G014082E2LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G014082E2LogP2 := by
  have hBridge1 : q11EdgeS003G014082E2LogP2 = N3.frac (1018898560786617033859271331157599389397249121) (16661570410148892328595654617465571493131392871521) := rfl
  have hBridge2 : q11EdgeS003G014082E2LogP1 = N3.frac (31920190487943787235761) (4081858695514690685946289) := rfl
  have hBridge3 : q11EdgeS003G014082E2LogY = N3.frac (-178662224569) (2020361030983) := rfl
  have hInt4 : (2020361030983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2020361030983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4081858695514690685946289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-178662224569 : Int) * (-178662224569 : Int) * (4081858695514690685946289 : Int) = (31920190487943787235761 : Int) * 2020361030983 * 2020361030983 := rfl
  have hBridge8 : (q11EdgeS003G014082E2LogY * q11EdgeS003G014082E2LogY) = N3.frac (31920190487943787235761) (4081858695514690685946289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G014082E2LogY ^ 2) = (q11EdgeS003G014082E2LogY * q11EdgeS003G014082E2LogY) := pow_two q11EdgeS003G014082E2LogY
  have hBridge10 : (q11EdgeS003G014082E2LogY ^ 2) = N3.frac (31920190487943787235761) (4081858695514690685946289) := hBridge9.trans hBridge8
  have hInt11 : (4081858695514690685946289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4081858695514690685946289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16661570410148892328595654617465571493131392871521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (31920190487943787235761 : Int) * (31920190487943787235761 : Int) * (16661570410148892328595654617465571493131392871521 : Int) = (1018898560786617033859271331157599389397249121 : Int) * 4081858695514690685946289 * 4081858695514690685946289 := rfl
  have hBridge15 : (q11EdgeS003G014082E2LogP1 * (q11EdgeS003G014082E2LogY ^ 2)) = N3.frac (1018898560786617033859271331157599389397249121) (16661570410148892328595654617465571493131392871521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (16661570410148892328595654617465571493131392871521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (16661570410148892328595654617465571493131392871521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1018898560786617033859271331157599389397249121 : Int) * 16661570410148892328595654617465571493131392871521 = (1018898560786617033859271331157599389397249121 : Int) * 16661570410148892328595654617465571493131392871521 := rfl
  have hBridge19 : (q11EdgeS003G014082E2LogP1 * (q11EdgeS003G014082E2LogY ^ 2)) = q11EdgeS003G014082E2LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G014082E2LogY ^ 2) 1 q11EdgeS003G014082E2LogP1 q11EdgeS003G014082E2LogP2 q11EdgeS003G014082E2LogP1_exact hBridge19
theorem q11EdgeS003G014082E2LogP3_exact : (q11EdgeS003G014082E2LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G014082E2LogP3 := by
  have hBridge1 : q11EdgeS003G014082E2LogP3 = N3.frac (32523436148200587737312532161717189358709985616081163126846077016081) (68010176059596527499438895085964269598203730138102159299806073110883735569) := rfl
  have hBridge2 : q11EdgeS003G014082E2LogP2 = N3.frac (1018898560786617033859271331157599389397249121) (16661570410148892328595654617465571493131392871521) := rfl
  have hBridge3 : q11EdgeS003G014082E2LogY = N3.frac (-178662224569) (2020361030983) := rfl
  have hInt4 : (2020361030983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2020361030983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4081858695514690685946289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-178662224569 : Int) * (-178662224569 : Int) * (4081858695514690685946289 : Int) = (31920190487943787235761 : Int) * 2020361030983 * 2020361030983 := rfl
  have hBridge8 : (q11EdgeS003G014082E2LogY * q11EdgeS003G014082E2LogY) = N3.frac (31920190487943787235761) (4081858695514690685946289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G014082E2LogY ^ 2) = (q11EdgeS003G014082E2LogY * q11EdgeS003G014082E2LogY) := pow_two q11EdgeS003G014082E2LogY
  have hBridge10 : (q11EdgeS003G014082E2LogY ^ 2) = N3.frac (31920190487943787235761) (4081858695514690685946289) := hBridge9.trans hBridge8
  have hInt11 : (16661570410148892328595654617465571493131392871521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4081858695514690685946289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (68010176059596527499438895085964269598203730138102159299806073110883735569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1018898560786617033859271331157599389397249121 : Int) * (31920190487943787235761 : Int) * (68010176059596527499438895085964269598203730138102159299806073110883735569 : Int) = (32523436148200587737312532161717189358709985616081163126846077016081 : Int) * 16661570410148892328595654617465571493131392871521 * 4081858695514690685946289 := rfl
  have hBridge15 : (q11EdgeS003G014082E2LogP2 * (q11EdgeS003G014082E2LogY ^ 2)) = N3.frac (32523436148200587737312532161717189358709985616081163126846077016081) (68010176059596527499438895085964269598203730138102159299806073110883735569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (68010176059596527499438895085964269598203730138102159299806073110883735569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (68010176059596527499438895085964269598203730138102159299806073110883735569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (32523436148200587737312532161717189358709985616081163126846077016081 : Int) * 68010176059596527499438895085964269598203730138102159299806073110883735569 = (32523436148200587737312532161717189358709985616081163126846077016081 : Int) * 68010176059596527499438895085964269598203730138102159299806073110883735569 := rfl
  have hBridge19 : (q11EdgeS003G014082E2LogP2 * (q11EdgeS003G014082E2LogY ^ 2)) = q11EdgeS003G014082E2LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G014082E2LogY ^ 2) 2 q11EdgeS003G014082E2LogP2 q11EdgeS003G014082E2LogP3 q11EdgeS003G014082E2LogP2_exact hBridge19
theorem q11EdgeS003G014082E2LogP4_exact : (q11EdgeS003G014082E2LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G014082E2LogP4 := by
  have hBridge1 : q11EdgeS003G014082E2LogP4 = N3.frac (1038154277173039526760131961889080321680122589426235879054916633418885860658581002135272641) (277607928532349128132832880583403106757106668642672045084338085900117337524658442388392534012853441) := rfl
  have hBridge2 : q11EdgeS003G014082E2LogP3 = N3.frac (32523436148200587737312532161717189358709985616081163126846077016081) (68010176059596527499438895085964269598203730138102159299806073110883735569) := rfl
  have hBridge3 : q11EdgeS003G014082E2LogY = N3.frac (-178662224569) (2020361030983) := rfl
  have hInt4 : (2020361030983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2020361030983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4081858695514690685946289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-178662224569 : Int) * (-178662224569 : Int) * (4081858695514690685946289 : Int) = (31920190487943787235761 : Int) * 2020361030983 * 2020361030983 := rfl
  have hBridge8 : (q11EdgeS003G014082E2LogY * q11EdgeS003G014082E2LogY) = N3.frac (31920190487943787235761) (4081858695514690685946289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G014082E2LogY ^ 2) = (q11EdgeS003G014082E2LogY * q11EdgeS003G014082E2LogY) := pow_two q11EdgeS003G014082E2LogY
  have hBridge10 : (q11EdgeS003G014082E2LogY ^ 2) = N3.frac (31920190487943787235761) (4081858695514690685946289) := hBridge9.trans hBridge8
  have hInt11 : (68010176059596527499438895085964269598203730138102159299806073110883735569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4081858695514690685946289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (277607928532349128132832880583403106757106668642672045084338085900117337524658442388392534012853441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (32523436148200587737312532161717189358709985616081163126846077016081 : Int) * (31920190487943787235761 : Int) * (277607928532349128132832880583403106757106668642672045084338085900117337524658442388392534012853441 : Int) = (1038154277173039526760131961889080321680122589426235879054916633418885860658581002135272641 : Int) * 68010176059596527499438895085964269598203730138102159299806073110883735569 * 4081858695514690685946289 := rfl
  have hBridge15 : (q11EdgeS003G014082E2LogP3 * (q11EdgeS003G014082E2LogY ^ 2)) = N3.frac (1038154277173039526760131961889080321680122589426235879054916633418885860658581002135272641) (277607928532349128132832880583403106757106668642672045084338085900117337524658442388392534012853441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (277607928532349128132832880583403106757106668642672045084338085900117337524658442388392534012853441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (277607928532349128132832880583403106757106668642672045084338085900117337524658442388392534012853441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1038154277173039526760131961889080321680122589426235879054916633418885860658581002135272641 : Int) * 277607928532349128132832880583403106757106668642672045084338085900117337524658442388392534012853441 = (1038154277173039526760131961889080321680122589426235879054916633418885860658581002135272641 : Int) * 277607928532349128132832880583403106757106668642672045084338085900117337524658442388392534012853441 := rfl
  have hBridge19 : (q11EdgeS003G014082E2LogP3 * (q11EdgeS003G014082E2LogY ^ 2)) = q11EdgeS003G014082E2LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G014082E2LogY ^ 2) 3 q11EdgeS003G014082E2LogP3 q11EdgeS003G014082E2LogP4 q11EdgeS003G014082E2LogP3_exact hBridge19
theorem q11EdgeS003G014082E2LogP5_exact : (q11EdgeS003G014082E2LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G014082E2LogP5 := by
  have hBridge1 : q11EdgeS003G014082E2LogP5 = N3.frac (33138082283237014310510348177191804765683629852486124872761033159939986422103555300520586025389524371445480114801) (1133156337023590092605116155092049294416194346823906037652778031729065194769610276967495425346235362075750413971386154830449) := rfl
  have hBridge2 : q11EdgeS003G014082E2LogP4 = N3.frac (1038154277173039526760131961889080321680122589426235879054916633418885860658581002135272641) (277607928532349128132832880583403106757106668642672045084338085900117337524658442388392534012853441) := rfl
  have hBridge3 : q11EdgeS003G014082E2LogY = N3.frac (-178662224569) (2020361030983) := rfl
  have hInt4 : (2020361030983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2020361030983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4081858695514690685946289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-178662224569 : Int) * (-178662224569 : Int) * (4081858695514690685946289 : Int) = (31920190487943787235761 : Int) * 2020361030983 * 2020361030983 := rfl
  have hBridge8 : (q11EdgeS003G014082E2LogY * q11EdgeS003G014082E2LogY) = N3.frac (31920190487943787235761) (4081858695514690685946289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G014082E2LogY ^ 2) = (q11EdgeS003G014082E2LogY * q11EdgeS003G014082E2LogY) := pow_two q11EdgeS003G014082E2LogY
  have hBridge10 : (q11EdgeS003G014082E2LogY ^ 2) = N3.frac (31920190487943787235761) (4081858695514690685946289) := hBridge9.trans hBridge8
  have hInt11 : (277607928532349128132832880583403106757106668642672045084338085900117337524658442388392534012853441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4081858695514690685946289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1133156337023590092605116155092049294416194346823906037652778031729065194769610276967495425346235362075750413971386154830449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1038154277173039526760131961889080321680122589426235879054916633418885860658581002135272641 : Int) * (31920190487943787235761 : Int) * (1133156337023590092605116155092049294416194346823906037652778031729065194769610276967495425346235362075750413971386154830449 : Int) = (33138082283237014310510348177191804765683629852486124872761033159939986422103555300520586025389524371445480114801 : Int) * 277607928532349128132832880583403106757106668642672045084338085900117337524658442388392534012853441 * 4081858695514690685946289 := rfl
  have hBridge15 : (q11EdgeS003G014082E2LogP4 * (q11EdgeS003G014082E2LogY ^ 2)) = N3.frac (33138082283237014310510348177191804765683629852486124872761033159939986422103555300520586025389524371445480114801) (1133156337023590092605116155092049294416194346823906037652778031729065194769610276967495425346235362075750413971386154830449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1133156337023590092605116155092049294416194346823906037652778031729065194769610276967495425346235362075750413971386154830449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1133156337023590092605116155092049294416194346823906037652778031729065194769610276967495425346235362075750413971386154830449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (33138082283237014310510348177191804765683629852486124872761033159939986422103555300520586025389524371445480114801 : Int) * 1133156337023590092605116155092049294416194346823906037652778031729065194769610276967495425346235362075750413971386154830449 = (33138082283237014310510348177191804765683629852486124872761033159939986422103555300520586025389524371445480114801 : Int) * 1133156337023590092605116155092049294416194346823906037652778031729065194769610276967495425346235362075750413971386154830449 := rfl
  have hBridge19 : (q11EdgeS003G014082E2LogP4 * (q11EdgeS003G014082E2LogY ^ 2)) = q11EdgeS003G014082E2LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G014082E2LogY ^ 2) 4 q11EdgeS003G014082E2LogP4 q11EdgeS003G014082E2LogP5 q11EdgeS003G014082E2LogP4_exact hBridge19
theorem q11EdgeS003G014082E2LogP6_exact : (q11EdgeS003G014082E2LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G014082E2LogP6 := by
  have hBridge1 : q11EdgeS003G014082E2LogP6 = N3.frac (1057773898886080682837152109203970997691273384116264155792927396083477707411673291218524623203272559840046853769431618775552528732598561) (4625384047657316652003104402075306651291453694075744471879719304875061987260196201173623939051033880792489595152406774296550595319823887735915753761) := rfl
  have hBridge2 : q11EdgeS003G014082E2LogP5 = N3.frac (33138082283237014310510348177191804765683629852486124872761033159939986422103555300520586025389524371445480114801) (1133156337023590092605116155092049294416194346823906037652778031729065194769610276967495425346235362075750413971386154830449) := rfl
  have hBridge3 : q11EdgeS003G014082E2LogY = N3.frac (-178662224569) (2020361030983) := rfl
  have hInt4 : (2020361030983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2020361030983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4081858695514690685946289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-178662224569 : Int) * (-178662224569 : Int) * (4081858695514690685946289 : Int) = (31920190487943787235761 : Int) * 2020361030983 * 2020361030983 := rfl
  have hBridge8 : (q11EdgeS003G014082E2LogY * q11EdgeS003G014082E2LogY) = N3.frac (31920190487943787235761) (4081858695514690685946289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G014082E2LogY ^ 2) = (q11EdgeS003G014082E2LogY * q11EdgeS003G014082E2LogY) := pow_two q11EdgeS003G014082E2LogY
  have hBridge10 : (q11EdgeS003G014082E2LogY ^ 2) = N3.frac (31920190487943787235761) (4081858695514690685946289) := hBridge9.trans hBridge8
  have hInt11 : (1133156337023590092605116155092049294416194346823906037652778031729065194769610276967495425346235362075750413971386154830449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4081858695514690685946289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4625384047657316652003104402075306651291453694075744471879719304875061987260196201173623939051033880792489595152406774296550595319823887735915753761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (33138082283237014310510348177191804765683629852486124872761033159939986422103555300520586025389524371445480114801 : Int) * (31920190487943787235761 : Int) * (4625384047657316652003104402075306651291453694075744471879719304875061987260196201173623939051033880792489595152406774296550595319823887735915753761 : Int) = (1057773898886080682837152109203970997691273384116264155792927396083477707411673291218524623203272559840046853769431618775552528732598561 : Int) * 1133156337023590092605116155092049294416194346823906037652778031729065194769610276967495425346235362075750413971386154830449 * 4081858695514690685946289 := rfl
  have hBridge15 : (q11EdgeS003G014082E2LogP5 * (q11EdgeS003G014082E2LogY ^ 2)) = N3.frac (1057773898886080682837152109203970997691273384116264155792927396083477707411673291218524623203272559840046853769431618775552528732598561) (4625384047657316652003104402075306651291453694075744471879719304875061987260196201173623939051033880792489595152406774296550595319823887735915753761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4625384047657316652003104402075306651291453694075744471879719304875061987260196201173623939051033880792489595152406774296550595319823887735915753761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4625384047657316652003104402075306651291453694075744471879719304875061987260196201173623939051033880792489595152406774296550595319823887735915753761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1057773898886080682837152109203970997691273384116264155792927396083477707411673291218524623203272559840046853769431618775552528732598561 : Int) * 4625384047657316652003104402075306651291453694075744471879719304875061987260196201173623939051033880792489595152406774296550595319823887735915753761 = (1057773898886080682837152109203970997691273384116264155792927396083477707411673291218524623203272559840046853769431618775552528732598561 : Int) * 4625384047657316652003104402075306651291453694075744471879719304875061987260196201173623939051033880792489595152406774296550595319823887735915753761 := rfl
  have hBridge19 : (q11EdgeS003G014082E2LogP5 * (q11EdgeS003G014082E2LogY ^ 2)) = q11EdgeS003G014082E2LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G014082E2LogY ^ 2) 5 q11EdgeS003G014082E2LogP5 q11EdgeS003G014082E2LogP6 q11EdgeS003G014082E2LogP5_exact hBridge19
def q11EdgeS003G014082E2LogPositive : QI := ⟨((-1719217533727 : Rat) / 1099511627776), ((-1719217533725 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G014082E2LogPositive_exact : logPos q11EdgeS003G014082E2LogArgument q11EdgeS003G014082E2LogK = q11EdgeS003G014082E2LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G014082E2LogArgument q11EdgeS003G014082E2LogK q11EdgeS003G014082E2LogDown q11EdgeS003G014082E2LogUp q11EdgeS003G014082E2LogY q11EdgeS003G014082E2LogH0 q11EdgeS003G014082E2LogP6 q11EdgeS003G014082E2LogPositive
    q11EdgeS003G014082E2LogDown_exact q11EdgeS003G014082E2LogUp_exact q11EdgeS003G014082E2LogY_exact q11EdgeS003G014082E2LogH0_exact q11EdgeS003G014082E2LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G014082E2LogDown = N3.frac (920849403207) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G014082E2LogUp = N3.frac (115106175401) (137438953472) := rfl
  have hBridge6 : q11EdgeS003G014082E2LogY = N3.frac (-178662224569) (2020361030983) := rfl
  have hBridge7 : q11EdgeS003G014082E2LogH0 = N3.frac (3936669798569489576508393002158563896834476680360938580717819361927882444066610742078922878548980372367423693096370742194892972) (3926386707786739670876727477393950805152113411744834420466875879941210899876699609692371648824705529592475184410853026487505785) := rfl
  have hBridge8 : q11EdgeS003G014082E2LogP6 = N3.frac (1057773898886080682837152109203970997691273384116264155792927396083477707411673291218524623203272559840046853769431618775552528732598561) (4625384047657316652003104402075306651291453694075744471879719304875061987260196201173623939051033880792489595152406774296550595319823887735915753761) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (920849403207 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 920849403206 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G014082E2LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2020361030983 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2020361030982 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-178662224569 : Int) * 1 < (0 : Int) * 2020361030983 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 178662224568 rfl
  have hBridge16 : q11EdgeS003G014082E2LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G014082E2LogY) = N3.frac (178662224569) (2020361030983) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-178662224569) (2020361030983))
  have hInt18 : (2020361030983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3926386707786739670876727477393950805152113411744834420466875879941210899876699609692371648824705529592475184410853026487505785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7932718696981964515548731225728767274744706800694135250659082668999120183104326011017473683889881684008834179415154070048782994950776736655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-178662224569 : Int) * (3936669798569489576508393002158563896834476680360938580717819361927882444066610742078922878548980372367423693096370742194892972 : Int) * (7932718696981964515548731225728767274744706800694135250659082668999120183104326011017473683889881684008834179415154070048782994950776736655 : Int) = (-703334183606022141669847217464961444682777020888239640683823176060735622004461389996012257248949844153881894035955124500905172128383829068 : Int) * 2020361030983 * 3926386707786739670876727477393950805152113411744834420466875879941210899876699609692371648824705529592475184410853026487505785 := rfl
  have hBridge22 : (q11EdgeS003G014082E2LogY * q11EdgeS003G014082E2LogH0) = N3.frac (-703334183606022141669847217464961444682777020888239640683823176060735622004461389996012257248949844153881894035955124500905172128383829068) (7932718696981964515548731225728767274744706800694135250659082668999120183104326011017473683889881684008834179415154070048782994950776736655) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (7932718696981964515548731225728767274744706800694135250659082668999120183104326011017473683889881684008834179415154070048782994950776736655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7932718696981964515548731225728767274744706800694135250659082668999120183104326011017473683889881684008834179415154070048782994950776736655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-703334183606022141669847217464961444682777020888239640683823176060735622004461389996012257248949844153881894035955124500905172128383829068 : Int) * (7932718696981964515548731225728767274744706800694135250659082668999120183104326011017473683889881684008834179415154070048782994950776736655 : Int) = (-1406668367212044283339694434929922889365554041776479281367646352121471244008922779992024514497899688307763788071910249001810344256767658136 : Int) * 1 * 7932718696981964515548731225728767274744706800694135250659082668999120183104326011017473683889881684008834179415154070048782994950776736655 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G014082E2LogY * q11EdgeS003G014082E2LogH0)) = N3.frac (-1406668367212044283339694434929922889365554041776479281367646352121471244008922779992024514497899688307763788071910249001810344256767658136) (7932718696981964515548731225728767274744706800694135250659082668999120183104326011017473683889881684008834179415154070048782994950776736655) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2020361030983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (4625384047657316652003104402075306651291453694075744471879719304875061987260196201173623939051033880792489595152406774296550595319823887735915753761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9344945683217257876924285841893452310809078653779674980500172546766028334587042808482002936087476366049977799545416829531572345340981804444126001906205519777063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (178662224569 : Int) * (1057773898886080682837152109203970997691273384116264155792927396083477707411673291218524623203272559840046853769431618775552528732598561 : Int) * (9344945683217257876924285841893452310809078653779674980500172546766028334587042808482002936087476366049977799545416829531572345340981804444126001906205519777063 : Int) = (188984237866011645905304134191011878216081265884552584207601196700978705232089649287743381883599190221857941707636096021166962695479349056308245209 : Int) * 2020361030983 * 4625384047657316652003104402075306651291453694075744471879719304875061987260196201173623939051033880792489595152406774296550595319823887735915753761 := rfl
  have hBridge32 : ((-q11EdgeS003G014082E2LogY) * q11EdgeS003G014082E2LogP6) = N3.frac (188984237866011645905304134191011878216081265884552584207601196700978705232089649287743381883599190221857941707636096021166962695479349056308245209) (9344945683217257876924285841893452310809078653779674980500172546766028334587042808482002936087476366049977799545416829531572345340981804444126001906205519777063) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2020361030983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2020361030983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4081858695514690685946289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-178662224569 : Int) * (-178662224569 : Int) * (4081858695514690685946289 : Int) = (31920190487943787235761 : Int) * 2020361030983 * 2020361030983 := rfl
  have hBridge37 : (q11EdgeS003G014082E2LogY * q11EdgeS003G014082E2LogY) = N3.frac (31920190487943787235761) (4081858695514690685946289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G014082E2LogY ^ 2) = (q11EdgeS003G014082E2LogY * q11EdgeS003G014082E2LogY) := pow_two q11EdgeS003G014082E2LogY
  have hBridge39 : (q11EdgeS003G014082E2LogY ^ 2) = N3.frac (31920190487943787235761) (4081858695514690685946289) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4081858695514690685946289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4081858695514690685946289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4081858695514690685946289 - (31920190487943787235761 : Int) * 1) * (4081858695514690685946289 : Int) = (4049938505026746898710528 : Int) * 1 * 4081858695514690685946289 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G014082E2LogY ^ 2)) = N3.frac (4049938505026746898710528) (4081858695514690685946289) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (9344945683217257876924285841893452310809078653779674980500172546766028334587042808482002936087476366049977799545416829531572345340981804444126001906205519777063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4081858695514690685946289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (9271868080938776624978864663215291164098208753646315521601709935812090068969247983941864501254260262267974243484754176297025465234557440205204624821780559691776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4049938505026746898710528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (188984237866011645905304134191011878216081265884552584207601196700978705232089649287743381883599190221857941707636096021166962695479349056308245209 : Int) * 4081858695514690685946289 * (9271868080938776624978864663215291164098208753646315521601709935812090068969247983941864501254260262267974243484754176297025465234557440205204624821780559691776 : Int) = (188984237866011645905304134191011878216081265884552584207601196700978705232089649287743381883599190221857941707636096021166962695479349056308245209 : Int) * 9344945683217257876924285841893452310809078653779674980500172546766028334587042808482002936087476366049977799545416829531572345340981804444126001906205519777063 * (4049938505026746898710528 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G014082E2LogY) * q11EdgeS003G014082E2LogP6) / ((1 : Rat) - (q11EdgeS003G014082E2LogY ^ 2))) = N3.frac (188984237866011645905304134191011878216081265884552584207601196700978705232089649287743381883599190221857941707636096021166962695479349056308245209) (9271868080938776624978864663215291164098208753646315521601709935812090068969247983941864501254260262267974243484754176297025465234557440205204624821780559691776) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (9271868080938776624978864663215291164098208753646315521601709935812090068969247983941864501254260262267974243484754176297025465234557440205204624821780559691776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (4635934040469388312489432331607645582049104376823157760800854967906045034484623991970932250627130131133987121742377088148512732617278720102602312410890279845888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (188984237866011645905304134191011878216081265884552584207601196700978705232089649287743381883599190221857941707636096021166962695479349056308245209 : Int) * (4635934040469388312489432331607645582049104376823157760800854967906045034484623991970932250627130131133987121742377088148512732617278720102602312410890279845888 : Int) = (188984237866011645905304134191011878216081265884552584207601196700978705232089649287743381883599190221857941707636096021166962695479349056308245209 : Int) * 1 * 9271868080938776624978864663215291164098208753646315521601709935812090068969247983941864501254260262267974243484754176297025465234557440205204624821780559691776 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G014082E2LogY) * q11EdgeS003G014082E2LogP6) / ((1 : Rat) - (q11EdgeS003G014082E2LogY ^ 2)))) = N3.frac (188984237866011645905304134191011878216081265884552584207601196700978705232089649287743381883599190221857941707636096021166962695479349056308245209) (4635934040469388312489432331607645582049104376823157760800854967906045034484623991970932250627130131133987121742377088148512732617278720102602312410890279845888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (-2 : Rat) = N3.frac (-2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-2 : Int)
  have hBridge61 : (q11EdgeS003G014082E2LogK : Rat) = (-2 : Rat) := by simp only [q11EdgeS003G014082E2LogK, Int.cast_ofNat, Int.cast_neg]
  have hBridge62 : (q11EdgeS003G014082E2LogK : Rat) = N3.frac (-2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (-2 : Int) * 1 < (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hBridge66 : (q11EdgeS003G014082E2LogK : Rat) < (0 : Rat) := by simpa only [hBridge62, hBridge1] using N3.lt hInt63 hInt64 hInt65
  have hInt67 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((115106175401 : Int) * 1099511627776 - (920849403207 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS003G014082E2LogUp - q11EdgeS003G014082E2LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (920849403207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (920849403207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (920849403207 : Int) = (1 : Int) * 1099511627776 * (920849403207 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G014082E2LogUp - q11EdgeS003G014082E2LogDown) / q11EdgeS003G014082E2LogDown) = N3.frac (1) (920849403207) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (7932718696981964515548731225728767274744706800694135250659082668999120183104326011017473683889881684008834179415154070048782994950776736655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (4635934040469388312489432331607645582049104376823157760800854967906045034484623991970932250627130131133987121742377088148512732617278720102602312410890279845888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (5354503816742143500925294343006830647266715555230747213724987487931482014829740710726426749474335301459755125612445536811532206172956921718505670834578273222000640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-1406668367212044283339694434929922889365554041776479281367646352121471244008922779992024514497899688307763788071910249001810344256767658136 : Int) * 4635934040469388312489432331607645582049104376823157760800854967906045034484623991970932250627130131133987121742377088148512732617278720102602312410890279845888 - (188984237866011645905304134191011878216081265884552584207601196700978705232089649287743381883599190221857941707636096021166962695479349056308245209 : Int) * 7932718696981964515548731225728767274744706800694135250659082668999120183104326011017473683889881684008834179415154070048782994950776736655) * (5354503816742143500925294343006830647266715555230747213724987487931482014829740710726426749474335301459755125612445536811532206172956921718505670834578273222000640 : Int) = (-949486730696078553328015717016574125154563456482765582920358597403550918827830135823701090698005626077752039426648287042365872494096650178513591535815881477892363 : Int) * 7932718696981964515548731225728767274744706800694135250659082668999120183104326011017473683889881684008834179415154070048782994950776736655 * 4635934040469388312489432331607645582049104376823157760800854967906045034484623991970932250627130131133987121742377088148512732617278720102602312410890279845888 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G014082E2LogY * q11EdgeS003G014082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS003G014082E2LogY) * q11EdgeS003G014082E2LogP6) / ((1 : Rat) - (q11EdgeS003G014082E2LogY ^ 2))))) = N3.frac (-949486730696078553328015717016574125154563456482765582920358597403550918827830135823701090698005626077752039426648287042365872494096650178513591535815881477892363) (5354503816742143500925294343006830647266715555230747213724987487931482014829740710726426749474335301459755125612445536811532206172956921718505670834578273222000640) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (-2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (-346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G014082E2LogK : Rat) * L2.hi) = N3.frac (-346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (5354503816742143500925294343006830647266715555230747213724987487931482014829740710726426749474335301459755125612445536811532206172956921718505670834578273222000640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (510645276712622022717027124691660942770644717715334626553057431023739053233121939728396105716165094514823448716396859818604679696365062877512518962343051264000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-949486730696078553328015717016574125154563456482765582920358597403550918827830135823701090698005626077752039426648287042365872494096650178513591535815881477892363 : Int) * 250000000000000000000 + (-346573590279972654709 : Int) * 5354503816742143500925294343006830647266715555230747213724987487931482014829740710726426749474335301459755125612445536811532206172956921718505670834578273222000640) * (510645276712622022717027124691660942770644717715334626553057431023739053233121939728396105716165094514823448716396859818604679696365062877512518962343051264000000000000000000000 : Int) = (-798454778522552896105049998165053588231175448319052835367734162993115567493789722301523251548790944557966960477428327780009260043452933879110009856521144764728742326169680055579 : Int) * 5354503816742143500925294343006830647266715555230747213724987487931482014829740710726426749474335301459755125612445536811532206172956921718505670834578273222000640 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G014082E2LogY * q11EdgeS003G014082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS003G014082E2LogY) * q11EdgeS003G014082E2LogP6) / ((1 : Rat) - (q11EdgeS003G014082E2LogY ^ 2))))) + ((q11EdgeS003G014082E2LogK : Rat) * L2.hi)) = N3.frac (-798454778522552896105049998165053588231175448319052835367734162993115567493789722301523251548790944557966960477428327780009260043452933879110009856521144764728742326169680055579) (510645276712622022717027124691660942770644717715334626553057431023739053233121939728396105716165094514823448716396859818604679696365062877512518962343051264000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (7932718696981964515548731225728767274744706800694135250659082668999120183104326011017473683889881684008834179415154070048782994950776736655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (4635934040469388312489432331607645582049104376823157760800854967906045034484623991970932250627130131133987121742377088148512732617278720102602312410890279845888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (5354503816742143500925294343006830647266715555230747213724987487931482014829740710726426749474335301459755125612445536811532206172956921718505670834578273222000640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-1406668367212044283339694434929922889365554041776479281367646352121471244008922779992024514497899688307763788071910249001810344256767658136 : Int) * 4635934040469388312489432331607645582049104376823157760800854967906045034484623991970932250627130131133987121742377088148512732617278720102602312410890279845888 + (188984237866011645905304134191011878216081265884552584207601196700978705232089649287743381883599190221857941707636096021166962695479349056308245209 : Int) * 7932718696981964515548731225728767274744706800694135250659082668999120183104326011017473683889881684008834179415154070048782994950776736655) * (5354503816742143500925294343006830647266715555230747213724987487931482014829740710726426749474335301459755125612445536811532206172956921718505670834578273222000640 : Int) = (-949486730695641999738545230114532872604582219044086435196165280934031360063450875014614963608150938865600925297235795197021233112287754494687034239495809431459573 : Int) * 7932718696981964515548731225728767274744706800694135250659082668999120183104326011017473683889881684008834179415154070048782994950776736655 * 4635934040469388312489432331607645582049104376823157760800854967906045034484623991970932250627130131133987121742377088148512732617278720102602312410890279845888 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G014082E2LogY * q11EdgeS003G014082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS003G014082E2LogY) * q11EdgeS003G014082E2LogP6) / ((1 : Rat) - (q11EdgeS003G014082E2LogY ^ 2))))) = N3.frac (-949486730695641999738545230114532872604582219044086435196165280934031360063450875014614963608150938865600925297235795197021233112287754494687034239495809431459573) (5354503816742143500925294343006830647266715555230747213724987487931482014829740710726426749474335301459755125612445536811532206172956921718505670834578273222000640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (5354503816742143500925294343006830647266715555230747213724987487931482014829740710726426749474335301459755125612445536811532206172956921718505670834578273222000640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (920849403207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (5354503816742143500925294343006830647266715555230747213724987487931482014829740710726426749474335301459755125612445536811532206172956921718505670834578273222000640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-949486730695641999738545230114532872604582219044086435196165280934031360063450875014614963608150938865600925297235795197021233112287754494687034239495809431459573 : Int) * 920849403207 + (1 : Int) * 5354503816742143500925294343006830647266715555230747213724987487931482014829740710726426749474335301459755125612445536811532206172956921718505670834578273222000640) * (5354503816742143500925294343006830647266715555230747213724987487931482014829740710726426749474335301459755125612445536811532206172956921718505670834578273222000640 : Int) = (-949486730689827255440406730445862701450013847978670147203317903696598780221964092851123701831350139265498920578622060971839352256793641882349622960352414541240053 : Int) * 5354503816742143500925294343006830647266715555230747213724987487931482014829740710726426749474335301459755125612445536811532206172956921718505670834578273222000640 * 920849403207 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G014082E2LogY * q11EdgeS003G014082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS003G014082E2LogY) * q11EdgeS003G014082E2LogP6) / ((1 : Rat) - (q11EdgeS003G014082E2LogY ^ 2))))) + ((q11EdgeS003G014082E2LogUp - q11EdgeS003G014082E2LogDown) / q11EdgeS003G014082E2LogDown)) = N3.frac (-949486730689827255440406730445862701450013847978670147203317903696598780221964092851123701831350139265498920578622060971839352256793641882349622960352414541240053) (5354503816742143500925294343006830647266715555230747213724987487931482014829740710726426749474335301459755125612445536811532206172956921718505670834578273222000640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (-2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (-693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G014082E2LogK : Rat) * L2.lo) = N3.frac (-693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (5354503816742143500925294343006830647266715555230747213724987487931482014829740710726426749474335301459755125612445536811532206172956921718505670834578273222000640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (510645276712622022717027124691660942770644717715334626553057431023739053233121939728396105716165094514823448716396859818604679696365062877512518962343051264000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-949486730689827255440406730445862701450013847978670147203317903696598780221964092851123701831350139265498920578622060971839352256793641882349622960352414541240053 : Int) * 500000000000000000000 + (-693147180559945309417 : Int) * 5354503816742143500925294343006830647266715555230747213724987487931482014829740710726426749474335301459755125612445536811532206172956921718505670834578273222000640) * (510645276712622022717027124691660942770644717715334626553057431023739053233121939728396105716165094514823448716396859818604679696365062877512518962343051264000000000000000000000 : Int) = (-798454778521956725880066974120616588842823989083851085851096921170165811535870027596662530638116375596470037760622402727991473017187989862673715969591691794215463237036497859301 : Int) * 5354503816742143500925294343006830647266715555230747213724987487931482014829740710726426749474335301459755125612445536811532206172956921718505670834578273222000640 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G014082E2LogY * q11EdgeS003G014082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS003G014082E2LogY) * q11EdgeS003G014082E2LogP6) / ((1 : Rat) - (q11EdgeS003G014082E2LogY ^ 2))))) + ((q11EdgeS003G014082E2LogUp - q11EdgeS003G014082E2LogDown) / q11EdgeS003G014082E2LogDown)) + ((q11EdgeS003G014082E2LogK : Rat) * L2.lo)) = N3.frac (-798454778521956725880066974120616588842823989083851085851096921170165811535870027596662530638116375596470037760622402727991473017187989862673715969591691794215463237036497859301) (510645276712622022717027124691660942770644717715334626553057431023739053233121939728396105716165094514823448716396859818604679696365062877512518962343051264000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (510645276712622022717027124691660942770644717715334626553057431023739053233121939728396105716165094514823448716396859818604679696365062877512518962343051264000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (-1719217533727 : Int) * 510645276712622022717027124691660942770644717715334626553057431023739053233121939728396105716165094514823448716396859818604679696365062877512518962343051264000000000000000000000 ≤ (-798454778522552896105049998165053588231175448319052835367734162993115567493789722301523251548790944557966960477428327780009260043452933879110009856521144764728742326169680055579 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 357800903587007145435547439110148033169356701346430574617673992679136469700653703973076332479803641268194419337220075235322785861209799487773690580169954787906358913211559837696 rfl
  have hInt115 : (-798454778522552896105049998165053588231175448319052835367734162993115567493789722301523251548790944557966960477428327780009260043452933879110009856521144764728742326169680055579 : Int) * 1099511627776 < ((-1719217533727 : Int)+1) * 510645276712622022717027124691660942770644717715334626553057431023739053233121939728396105716165094514823448716396859818604679696365062877512518962343051264000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 152844373125614877281479685581512909601288016368904051935383438344602583532468235755319773236361453246629029379176784583281893835155263389738828382173096476093641086788440162303 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G014082E2LogY * q11EdgeS003G014082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS003G014082E2LogY) * q11EdgeS003G014082E2LogP6) / ((1 : Rat) - (q11EdgeS003G014082E2LogY ^ 2))))) + ((q11EdgeS003G014082E2LogK : Rat) * L2.hi))) = N3.frac (-1719217533727) 1099511627776 := root129_rdn_cert (-1719217533727 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (510645276712622022717027124691660942770644717715334626553057431023739053233121939728396105716165094514823448716396859818604679696365062877512518962343051264000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((-1719217533725 : Int)-1) * 510645276712622022717027124691660942770644717715334626553057431023739053233121939728396105716165094514823448716396859818604679696365062877512518962343051264000000000000000000000 < (-798454778521956725880066974120616588842823989083851085851096921170165811535870027596662530638116375596470037760622402727991473017187989862673715969591691794215463237036497859301 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 502651721377054031784392469385916407280295634431930898519048328809635100097910912105316639826285912723525896046357701970581167122225526832782097704120925040114108397618068455423 rfl
  have hInt119 : (-798454778521956725880066974120616588842823989083851085851096921170165811535870027596662530638116375596470037760622402727991473017187989862673715969591691794215463237036497859301 : Int) * 1099511627776 ≤ (-1719217533725 : Int) * 510645276712622022717027124691660942770644717715334626553057431023739053233121939728396105716165094514823448716396859818604679696365062877512518962343051264000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7993555335567990932634655305744535490349083283403728034009102214103953135211027623079465889879181791297552670039157848023512574139536044730421258222126223885891602381931544576 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G014082E2LogY * q11EdgeS003G014082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS003G014082E2LogY) * q11EdgeS003G014082E2LogP6) / ((1 : Rat) - (q11EdgeS003G014082E2LogY ^ 2))))) + ((q11EdgeS003G014082E2LogUp - q11EdgeS003G014082E2LogDown) / q11EdgeS003G014082E2LogDown)) + ((q11EdgeS003G014082E2LogK : Rat) * L2.lo))) = N3.frac (-1719217533725) 1099511627776 := root129_rup_cert (-1719217533725 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G014082E2LogPositive.lo = N3.frac (-1719217533727) (1099511627776) := rfl
  have hBridge122 : q11EdgeS003G014082E2LogPositive.hi = N3.frac (-1719217533725) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (-1719217533727 : Int) * 1099511627776 = (-1719217533727 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G014082E2LogY * q11EdgeS003G014082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS003G014082E2LogY) * q11EdgeS003G014082E2LogP6) / ((1 : Rat) - (q11EdgeS003G014082E2LogY ^ 2))))) + ((q11EdgeS003G014082E2LogK : Rat) * L2.hi))) = q11EdgeS003G014082E2LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (-1719217533725 : Int) * 1099511627776 = (-1719217533725 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G014082E2LogY * q11EdgeS003G014082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS003G014082E2LogY) * q11EdgeS003G014082E2LogP6) / ((1 : Rat) - (q11EdgeS003G014082E2LogY ^ 2))))) + ((q11EdgeS003G014082E2LogUp - q11EdgeS003G014082E2LogDown) / q11EdgeS003G014082E2LogDown)) + ((q11EdgeS003G014082E2LogK : Rat) * L2.lo))) = q11EdgeS003G014082E2LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge66), abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G014082E2LogValue : QI := ⟨((-1719217533727 : Rat) / 1099511627776), ((-1719217533725 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G014082E2LogValue_exact : logI q11EdgeS003G014082E2LogArgument = q11EdgeS003G014082E2LogValue := by
  refine q11LogI082_exact q11EdgeS003G014082E2LogArgument q11EdgeS003G014082E2LogK q11EdgeS003G014082E2LogPositive q11EdgeS003G014082E2LogValue q11EdgeS003G014082E2LogK_exact q11EdgeS003G014082E2LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G014082E2LogArgument = N3.frac (8612618238379450750872833028057903897521) (41134517178198439669195625315838025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (41134517178198439669195625315838025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 41134517178198439669195625315838024999999 rfl
  have hInt7 : (0 : Int) * 41134517178198439669195625315838025000000 < (8612618238379450750872833028057903897521 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8612618238379450750872833028057903897520 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G014082E2LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G014082E2LogPositive.lo = N3.frac (-1719217533727) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G014082E2LogPositive.hi = N3.frac (-1719217533725) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G014082E2LogValue.lo = N3.frac (-1719217533727) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G014082E2LogValue.hi = N3.frac (-1719217533725) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (-1719217533727 : Int) * 1099511627776 = (-1719217533727 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G014082E2LogPositive.lo = q11EdgeS003G014082E2LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (-1719217533725 : Int) * 1099511627776 = (-1719217533725 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G014082E2LogPositive.hi = q11EdgeS003G014082E2LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G014082E2AtanMagnitude : Rat := ((75224043831662863289 : Rat) / 54350358490000000000)
def q11EdgeS003G014082E2AtanReduced : Rat := ((54350358490000000000 : Rat) / 75224043831662863289)
def q11EdgeS003G014082E2AtanRatio : Rat := ((-8270697534988589867 : Rat) / 463947250796651453156)
def q11EdgeS003G014082E2AtanDown : Rat := ((-19600780249 : Rat) / 1099511627776)
def q11EdgeS003G014082E2AtanUp : Rat := ((-2450097531 : Rat) / 137438953472)
def q11EdgeS003G014082E2AtanIndex : Nat := 3
theorem q11EdgeS003G014082E2AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G014082E2AtanArgument = q11EdgeS003G014082E2AtanMagnitude := by
  have hBridge1 : q11EdgeS003G014082E2AtanArgument = N3.frac (75224043831662863289) (54350358490000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (54350358490000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54350358489999999999 rfl
  have hInt5 : (0 : Int) * 54350358490000000000 ≤ (75224043831662863289 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 75224043831662863289 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G014082E2AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G014082E2AtanMagnitude = N3.frac (75224043831662863289) (54350358490000000000) := rfl
  have hInt8 : (54350358490000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (54350358490000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (75224043831662863289 : Int) * 54350358490000000000 = (75224043831662863289 : Int) * 54350358490000000000 := rfl
  have hBridge11 : q11EdgeS003G014082E2AtanArgument = q11EdgeS003G014082E2AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G014082E2AtanReduced_exact : q11AtanPArg082 q11EdgeS003G014082E2AtanMagnitude = q11EdgeS003G014082E2AtanReduced := by
  have hBridge1 : q11EdgeS003G014082E2AtanMagnitude = N3.frac (75224043831662863289) (54350358490000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (54350358490000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54350358489999999999 rfl
  have hInt5 : (1 : Int) * 54350358490000000000 < (75224043831662863289 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20873685341662863288 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G014082E2AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (54350358490000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (75224043831662863289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (75224043831662863289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 54350358490000000000 * (75224043831662863289 : Int) = (54350358490000000000 : Int) * 1 * (75224043831662863289 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G014082E2AtanMagnitude) = N3.frac (54350358490000000000) (75224043831662863289) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G014082E2AtanReduced = N3.frac (54350358490000000000) (75224043831662863289) := rfl
  have hInt14 : (75224043831662863289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (75224043831662863289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (54350358490000000000 : Int) * 75224043831662863289 = (54350358490000000000 : Int) * 75224043831662863289 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G014082E2AtanMagnitude) = q11EdgeS003G014082E2AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G014082E2AtanIndex_exact : atIdx q11EdgeS003G014082E2AtanReduced = q11EdgeS003G014082E2AtanIndex := by
  have hBridge1 : q11EdgeS003G014082E2AtanReduced = N3.frac (54350358490000000000) (75224043831662863289) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (75224043831662863289 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 75224043831662863288 rfl
  have hInt12 : (1 : Int) * 75224043831662863289 ≤ (54350358490000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 359578824088337136711 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G014082E2AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (75224043831662863289 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 75224043831662863288 rfl
  have hInt24 : (3 : Int) * 75224043831662863289 ≤ (54350358490000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 209130736425011410133 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS003G014082E2AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt35 : 0 < (75224043831662863289 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 75224043831662863288 rfl
  have hInt36 : (5 : Int) * 75224043831662863289 ≤ (54350358490000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 58682648761685683555 rfl
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS003G014082E2AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS003G014082E2AtanIndex]
theorem q11EdgeS003G014082E2AtanRatio_exact : (q11EdgeS003G014082E2AtanReduced - (q11EdgeS003G014082E2AtanIndex : Rat) / 4) / (1 + q11EdgeS003G014082E2AtanReduced * ((q11EdgeS003G014082E2AtanIndex : Rat) / 4)) = q11EdgeS003G014082E2AtanRatio := by
  have hBridge1 : q11EdgeS003G014082E2AtanReduced = N3.frac (54350358490000000000) (75224043831662863289) := rfl
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS003G014082E2AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS003G014082E2AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS003G014082E2AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G014082E2AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (75224043831662863289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (300896175326651453156 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((54350358490000000000 : Int) * 4 - (3 : Int) * 75224043831662863289) * (300896175326651453156 : Int) = (-8270697534988589867 : Int) * 75224043831662863289 * 4 := rfl
  have hBridge16 : (q11EdgeS003G014082E2AtanReduced - ((q11EdgeS003G014082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (-8270697534988589867) (300896175326651453156) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (75224043831662863289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (75224043831662863289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (54350358490000000000 : Int) * (3 : Int) * (75224043831662863289 : Int) = (40762768867500000000 : Int) * 75224043831662863289 * 4 := rfl
  have hBridge22 : (q11EdgeS003G014082E2AtanReduced * ((q11EdgeS003G014082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (40762768867500000000) (75224043831662863289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (75224043831662863289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (75224043831662863289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 75224043831662863289 + (40762768867500000000 : Int) * 1) * (75224043831662863289 : Int) = (115986812699162863289 : Int) * 1 * 75224043831662863289 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G014082E2AtanReduced * ((q11EdgeS003G014082E2AtanIndex : Rat) / (4 : Rat)))) = N3.frac (115986812699162863289) (75224043831662863289) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (300896175326651453156 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (75224043831662863289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (463947250796651453156 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (115986812699162863289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-8270697534988589867 : Int) * 75224043831662863289 * (463947250796651453156 : Int) = (-8270697534988589867 : Int) * 300896175326651453156 * (115986812699162863289 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G014082E2AtanReduced - ((q11EdgeS003G014082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G014082E2AtanReduced * ((q11EdgeS003G014082E2AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-8270697534988589867) (463947250796651453156) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G014082E2AtanRatio = N3.frac (-8270697534988589867) (463947250796651453156) := rfl
  have hInt35 : (463947250796651453156 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (463947250796651453156 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-8270697534988589867 : Int) * 463947250796651453156 = (-8270697534988589867 : Int) * 463947250796651453156 := rfl
  have hBridge38 : ((q11EdgeS003G014082E2AtanReduced - ((q11EdgeS003G014082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G014082E2AtanReduced * ((q11EdgeS003G014082E2AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G014082E2AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G014082E2AtanDown_exact : rdn q11EdgeS003G014082E2AtanRatio = q11EdgeS003G014082E2AtanDown := by
  have hBridge1 : q11EdgeS003G014082E2AtanRatio = N3.frac (-8270697534988589867) (463947250796651453156) := rfl
  have hInt2 : 0 < (463947250796651453156 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-19600780249 : Int) * 463947250796651453156 ≤ (-8270697534988589867 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 454600160105244170052 rfl
  have hInt4 : (-8270697534988589867 : Int) * 1099511627776 < ((-19600780249 : Int)+1) * 463947250796651453156 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9347090691407283103 rfl
  have hBridge5 : (rdn q11EdgeS003G014082E2AtanRatio) = N3.frac (-19600780249) 1099511627776 := root129_rdn_cert (-19600780249 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G014082E2AtanDown = N3.frac (-19600780249) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-19600780249 : Int) * 1099511627776 = (-19600780249 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G014082E2AtanRatio) = q11EdgeS003G014082E2AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G014082E2AtanUp_exact : rup q11EdgeS003G014082E2AtanRatio = q11EdgeS003G014082E2AtanUp := by
  have hBridge1 : q11EdgeS003G014082E2AtanRatio = N3.frac (-8270697534988589867) (463947250796651453156) := rfl
  have hInt2 : 0 < (463947250796651453156 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-19600780248 : Int)-1) * 463947250796651453156 < (-8270697534988589867 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 454600160105244170051 rfl
  have hInt4 : (-8270697534988589867 : Int) * 1099511627776 ≤ (-19600780248 : Int) * 463947250796651453156 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9347090691407283104 rfl
  have hBridge5 : (rup q11EdgeS003G014082E2AtanRatio) = N3.frac (-19600780248) 1099511627776 := root129_rup_cert (-19600780248 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G014082E2AtanUp = N3.frac (-2450097531) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-19600780248 : Int) * 137438953472 = (-2450097531 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G014082E2AtanRatio) = q11EdgeS003G014082E2AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G014082E2AtanH0 : Rat := ((8946548185099064306544005333183549574572147382399267015309167642135278031970748670865397907760008312002449097133789720633653 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS003G014082E2AtanH1 : Rat := ((2466594720679417079457321818749728602876554411278594641770332252070268056696634998386479699214040187 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS003G014082E2AtanH2 : Rat := ((1224147144463438257118585382885142436292224054835505140122024070599929019093 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS003G014082E2AtanH3 : Rat := ((144652908134908347026202206701581955403506169527135 : Rat) / (693 * 2 ^ 160))
def q11EdgeS003G014082E2AtanH4 : Rat := ((13294726300483594625249927 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G014082E2AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G014082E2AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G014082E2AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G014082E2AtanP1 : Rat := ((384190586369588502001 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G014082E2AtanP2 : Rat := ((147602406655008242461848385983343181004001 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G014082E2AtanP3 : Rat := ((56707455162350068873614543589877148318194664139752928777506001 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G014082E2AtanP4 : Rat := ((21786470450350421503436167649675821840046134632468126014368892403837473134378008001 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G014082E2AtanP5 : Rat := ((8370156857243841320386206391897108178526906678614034291326490583831564997203783279020728737967982510001 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G014082E2AtanP6 : Rat := ((3215735470989943476152339699204379565978108249849644616430102411312334363659549877599987295810082594247992959157437591012001 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G014082E2AtanH6_exact : hsum (-q11EdgeS003G014082E2AtanDown ^ 2) 6 0 = q11EdgeS003G014082E2AtanH6 := by
  have hBridge1 : q11EdgeS003G014082E2AtanDown = N3.frac (-19600780249) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-19600780249 : Int) * (-19600780249 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (384190586369588502001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G014082E2AtanDown * q11EdgeS003G014082E2AtanDown) = N3.frac (384190586369588502001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082E2AtanDown ^ 2) = (q11EdgeS003G014082E2AtanDown * q11EdgeS003G014082E2AtanDown) := pow_two q11EdgeS003G014082E2AtanDown
  have hBridge8 : (q11EdgeS003G014082E2AtanDown ^ 2) = N3.frac (384190586369588502001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G014082E2AtanDown ^ 2)) = N3.frac (-384190586369588502001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (384190586369588502001) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G014082E2AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G014082E2AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G014082E2AtanH5_exact : hsum (-q11EdgeS003G014082E2AtanDown ^ 2) 5 1 = q11EdgeS003G014082E2AtanH5 := by
  have hBridge1 : q11EdgeS003G014082E2AtanDown = N3.frac (-19600780249) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-19600780249 : Int) * (-19600780249 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (384190586369588502001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G014082E2AtanDown * q11EdgeS003G014082E2AtanDown) = N3.frac (384190586369588502001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082E2AtanDown ^ 2) = (q11EdgeS003G014082E2AtanDown * q11EdgeS003G014082E2AtanDown) := pow_two q11EdgeS003G014082E2AtanDown
  have hBridge8 : (q11EdgeS003G014082E2AtanDown ^ 2) = N3.frac (384190586369588502001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G014082E2AtanDown ^ 2)) = N3.frac (-384190586369588502001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (384190586369588502001) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G014082E2AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G014082E2AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-384190586369588502001 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G014082E2AtanDown ^ 2)) * q11EdgeS003G014082E2AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G014082E2AtanDown ^ 2)) * q11EdgeS003G014082E2AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G014082E2AtanDown ^ 2)) * q11EdgeS003G014082E2AtanH6)) = q11EdgeS003G014082E2AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G014082E2AtanDown ^ 2) 5 0 q11EdgeS003G014082E2AtanH6 q11EdgeS003G014082E2AtanH5 q11EdgeS003G014082E2AtanH6_exact hBridge33
private theorem root158SharedFracBridge_a5d8dc04b495ad7e : q11EdgeS003G014082E2AtanH4 = N3.frac (13294726300483594625249927) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G014082E2AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G014082E2AtanH4_exact : hsum (-q11EdgeS003G014082E2AtanDown ^ 2) 4 2 = q11EdgeS003G014082E2AtanH4 := by
  have hBridge1 : q11EdgeS003G014082E2AtanDown = N3.frac (-19600780249) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-19600780249 : Int) * (-19600780249 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (384190586369588502001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G014082E2AtanDown * q11EdgeS003G014082E2AtanDown) = N3.frac (384190586369588502001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082E2AtanDown ^ 2) = (q11EdgeS003G014082E2AtanDown * q11EdgeS003G014082E2AtanDown) := pow_two q11EdgeS003G014082E2AtanDown
  have hBridge8 : (q11EdgeS003G014082E2AtanDown ^ 2) = N3.frac (384190586369588502001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G014082E2AtanDown ^ 2)) = N3.frac (-384190586369588502001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (384190586369588502001) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G014082E2AtanH4 = N3.frac (13294726300483594625249927) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a5d8dc04b495ad7e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G014082E2AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-384190586369588502001 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-384190586369588502001 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G014082E2AtanDown ^ 2)) * q11EdgeS003G014082E2AtanH5) = N3.frac (-384190586369588502001) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-384190586369588502001 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13294726300483594625249927 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G014082E2AtanDown ^ 2)) * q11EdgeS003G014082E2AtanH5)) = N3.frac (13294726300483594625249927) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13294726300483594625249927 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13294726300483594625249927 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G014082E2AtanDown ^ 2)) * q11EdgeS003G014082E2AtanH5)) = q11EdgeS003G014082E2AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G014082E2AtanDown ^ 2) 4 1 q11EdgeS003G014082E2AtanH5 q11EdgeS003G014082E2AtanH4 q11EdgeS003G014082E2AtanH5_exact hBridge33
private theorem root158SharedFracBridge_d01e3ba91c705c27 : q11EdgeS003G014082E2AtanH3 = N3.frac (144652908134908347026202206701581955403506169527135) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G014082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G014082E2AtanH3_exact : hsum (-q11EdgeS003G014082E2AtanDown ^ 2) 3 3 = q11EdgeS003G014082E2AtanH3 := by
  have hBridge1 : q11EdgeS003G014082E2AtanDown = N3.frac (-19600780249) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-19600780249 : Int) * (-19600780249 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (384190586369588502001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G014082E2AtanDown * q11EdgeS003G014082E2AtanDown) = N3.frac (384190586369588502001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082E2AtanDown ^ 2) = (q11EdgeS003G014082E2AtanDown * q11EdgeS003G014082E2AtanDown) := pow_two q11EdgeS003G014082E2AtanDown
  have hBridge8 : (q11EdgeS003G014082E2AtanDown ^ 2) = N3.frac (384190586369588502001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G014082E2AtanDown ^ 2)) = N3.frac (-384190586369588502001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (384190586369588502001) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G014082E2AtanH3 = N3.frac (144652908134908347026202206701581955403506169527135) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d01e3ba91c705c27
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G014082E2AtanH4 = N3.frac (13294726300483594625249927) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a5d8dc04b495ad7e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-384190586369588502001 : Int) * (13294726300483594625249927 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-5107708693005982280370248190009077490164603927 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G014082E2AtanDown ^ 2)) * q11EdgeS003G014082E2AtanH4) = N3.frac (-5107708693005982280370248190009077490164603927) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-5107708693005982280370248190009077490164603927 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144652908134908347026202206701581955403506169527135 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G014082E2AtanDown ^ 2)) * q11EdgeS003G014082E2AtanH4)) = N3.frac (144652908134908347026202206701581955403506169527135) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144652908134908347026202206701581955403506169527135 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144652908134908347026202206701581955403506169527135 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G014082E2AtanDown ^ 2)) * q11EdgeS003G014082E2AtanH4)) = q11EdgeS003G014082E2AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G014082E2AtanDown ^ 2) 3 2 q11EdgeS003G014082E2AtanH4 q11EdgeS003G014082E2AtanH3 q11EdgeS003G014082E2AtanH4_exact hBridge33
private theorem root158SharedFracBridge_a46a07fba23ad425 : q11EdgeS003G014082E2AtanH2 = N3.frac (1224147144463438257118585382885142436292224054835505140122024070599929019093) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G014082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G014082E2AtanH2_exact : hsum (-q11EdgeS003G014082E2AtanDown ^ 2) 2 4 = q11EdgeS003G014082E2AtanH2 := by
  have hBridge1 : q11EdgeS003G014082E2AtanDown = N3.frac (-19600780249) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-19600780249 : Int) * (-19600780249 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (384190586369588502001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G014082E2AtanDown * q11EdgeS003G014082E2AtanDown) = N3.frac (384190586369588502001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082E2AtanDown ^ 2) = (q11EdgeS003G014082E2AtanDown * q11EdgeS003G014082E2AtanDown) := pow_two q11EdgeS003G014082E2AtanDown
  have hBridge8 : (q11EdgeS003G014082E2AtanDown ^ 2) = N3.frac (384190586369588502001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G014082E2AtanDown ^ 2)) = N3.frac (-384190586369588502001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (384190586369588502001) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G014082E2AtanH2 = N3.frac (1224147144463438257118585382885142436292224054835505140122024070599929019093) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a46a07fba23ad425
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G014082E2AtanH3 = N3.frac (144652908134908347026202206701581955403506169527135) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d01e3ba91c705c27
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-384190586369588502001 : Int) * (144652908134908347026202206701581955403506169527135 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-55574285596416656527957025940019035244457139859759571249805379171297135 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G014082E2AtanDown ^ 2)) * q11EdgeS003G014082E2AtanH3) = N3.frac (-55574285596416656527957025940019035244457139859759571249805379171297135) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-55574285596416656527957025940019035244457139859759571249805379171297135 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224147144463438257118585382885142436292224054835505140122024070599929019093 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G014082E2AtanDown ^ 2)) * q11EdgeS003G014082E2AtanH3)) = N3.frac (1224147144463438257118585382885142436292224054835505140122024070599929019093) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224147144463438257118585382885142436292224054835505140122024070599929019093 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224147144463438257118585382885142436292224054835505140122024070599929019093 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G014082E2AtanDown ^ 2)) * q11EdgeS003G014082E2AtanH3)) = q11EdgeS003G014082E2AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G014082E2AtanDown ^ 2) 2 3 q11EdgeS003G014082E2AtanH3 q11EdgeS003G014082E2AtanH2 q11EdgeS003G014082E2AtanH3_exact hBridge33
private theorem root158SharedFracBridge_bf28f92b99b419a6 : q11EdgeS003G014082E2AtanH1 = N3.frac (2466594720679417079457321818749728602876554411278594641770332252070268056696634998386479699214040187) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G014082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G014082E2AtanH1_exact : hsum (-q11EdgeS003G014082E2AtanDown ^ 2) 1 5 = q11EdgeS003G014082E2AtanH1 := by
  have hBridge1 : q11EdgeS003G014082E2AtanDown = N3.frac (-19600780249) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-19600780249 : Int) * (-19600780249 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (384190586369588502001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G014082E2AtanDown * q11EdgeS003G014082E2AtanDown) = N3.frac (384190586369588502001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082E2AtanDown ^ 2) = (q11EdgeS003G014082E2AtanDown * q11EdgeS003G014082E2AtanDown) := pow_two q11EdgeS003G014082E2AtanDown
  have hBridge8 : (q11EdgeS003G014082E2AtanDown ^ 2) = N3.frac (384190586369588502001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G014082E2AtanDown ^ 2)) = N3.frac (-384190586369588502001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (384190586369588502001) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G014082E2AtanH1 = N3.frac (2466594720679417079457321818749728602876554411278594641770332252070268056696634998386479699214040187) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_bf28f92b99b419a6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G014082E2AtanH2 = N3.frac (1224147144463438257118585382885142436292224054835505140122024070599929019093) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a46a07fba23ad425
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-384190586369588502001 : Int) * (1224147144463438257118585382885142436292224054835505140122024070599929019093 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-470305809234065708928251876104089489569312043339307518500804964395726580004836890041511197705093 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G014082E2AtanDown ^ 2)) * q11EdgeS003G014082E2AtanH2) = N3.frac (-470305809234065708928251876104089489569312043339307518500804964395726580004836890041511197705093) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-470305809234065708928251876104089489569312043339307518500804964395726580004836890041511197705093 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2466594720679417079457321818749728602876554411278594641770332252070268056696634998386479699214040187 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G014082E2AtanDown ^ 2)) * q11EdgeS003G014082E2AtanH2)) = N3.frac (2466594720679417079457321818749728602876554411278594641770332252070268056696634998386479699214040187) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2466594720679417079457321818749728602876554411278594641770332252070268056696634998386479699214040187 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2466594720679417079457321818749728602876554411278594641770332252070268056696634998386479699214040187 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G014082E2AtanDown ^ 2)) * q11EdgeS003G014082E2AtanH2)) = q11EdgeS003G014082E2AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G014082E2AtanDown ^ 2) 1 4 q11EdgeS003G014082E2AtanH2 q11EdgeS003G014082E2AtanH1 q11EdgeS003G014082E2AtanH2_exact hBridge33
private theorem root158SharedFracBridge_f8ba65a93f3126bf : q11EdgeS003G014082E2AtanH0 = N3.frac (8946548185099064306544005333183549574572147382399267015309167642135278031970748670865397907760008312002449097133789720633653) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G014082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G014082E2AtanH0_exact : hsum (-q11EdgeS003G014082E2AtanDown ^ 2) 0 6 = q11EdgeS003G014082E2AtanH0 := by
  have hBridge1 : q11EdgeS003G014082E2AtanDown = N3.frac (-19600780249) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-19600780249 : Int) * (-19600780249 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (384190586369588502001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G014082E2AtanDown * q11EdgeS003G014082E2AtanDown) = N3.frac (384190586369588502001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082E2AtanDown ^ 2) = (q11EdgeS003G014082E2AtanDown * q11EdgeS003G014082E2AtanDown) := pow_two q11EdgeS003G014082E2AtanDown
  have hBridge8 : (q11EdgeS003G014082E2AtanDown ^ 2) = N3.frac (384190586369588502001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G014082E2AtanDown ^ 2)) = N3.frac (-384190586369588502001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (384190586369588502001) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G014082E2AtanH0 = N3.frac (8946548185099064306544005333183549574572147382399267015309167642135278031970748670865397907760008312002449097133789720633653) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f8ba65a93f3126bf
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G014082E2AtanH1 = N3.frac (2466594720679417079457321818749728602876554411278594641770332252070268056696634998386479699214040187) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_bf28f92b99b419a6
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-384190586369588502001 : Int) * (2466594720679417079457321818749728602876554411278594641770332252070268056696634998386479699214040187 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-947642472073956613754597806886569980283189753992456649067028278065978317606068526323241355669273922955393751780343914187 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G014082E2AtanDown ^ 2)) * q11EdgeS003G014082E2AtanH1) = N3.frac (-947642472073956613754597806886569980283189753992456649067028278065978317606068526323241355669273922955393751780343914187) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-947642472073956613754597806886569980283189753992456649067028278065978317606068526323241355669273922955393751780343914187 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8946548185099064306544005333183549574572147382399267015309167642135278031970748670865397907760008312002449097133789720633653 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G014082E2AtanDown ^ 2)) * q11EdgeS003G014082E2AtanH1)) = N3.frac (8946548185099064306544005333183549574572147382399267015309167642135278031970748670865397907760008312002449097133789720633653) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8946548185099064306544005333183549574572147382399267015309167642135278031970748670865397907760008312002449097133789720633653 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8946548185099064306544005333183549574572147382399267015309167642135278031970748670865397907760008312002449097133789720633653 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G014082E2AtanDown ^ 2)) * q11EdgeS003G014082E2AtanH1)) = q11EdgeS003G014082E2AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G014082E2AtanDown ^ 2) 0 5 q11EdgeS003G014082E2AtanH1 q11EdgeS003G014082E2AtanH0 q11EdgeS003G014082E2AtanH1_exact hBridge33
theorem q11EdgeS003G014082E2AtanP0_exact : (q11EdgeS003G014082E2AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G014082E2AtanP0 := by
  have hBridge1 : q11EdgeS003G014082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G014082E2AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_cf5c0195aab6a419 : q11EdgeS003G014082E2AtanP1 = N3.frac (384190586369588502001) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G014082E2AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G014082E2AtanP1_exact : (q11EdgeS003G014082E2AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G014082E2AtanP1 := by
  have hBridge1 : q11EdgeS003G014082E2AtanP1 = N3.frac (384190586369588502001) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_cf5c0195aab6a419
  have hBridge2 : q11EdgeS003G014082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G014082E2AtanDown = N3.frac (-19600780249) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-19600780249 : Int) * (-19600780249 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (384190586369588502001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G014082E2AtanDown * q11EdgeS003G014082E2AtanDown) = N3.frac (384190586369588502001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G014082E2AtanDown ^ 2) = (q11EdgeS003G014082E2AtanDown * q11EdgeS003G014082E2AtanDown) := pow_two q11EdgeS003G014082E2AtanDown
  have hBridge10 : (q11EdgeS003G014082E2AtanDown ^ 2) = N3.frac (384190586369588502001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (384190586369588502001 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (384190586369588502001 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G014082E2AtanP0 * (q11EdgeS003G014082E2AtanDown ^ 2)) = N3.frac (384190586369588502001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (384190586369588502001 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (384190586369588502001 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G014082E2AtanP0 * (q11EdgeS003G014082E2AtanDown ^ 2)) = q11EdgeS003G014082E2AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G014082E2AtanDown ^ 2) 0 q11EdgeS003G014082E2AtanP0 q11EdgeS003G014082E2AtanP1 q11EdgeS003G014082E2AtanP0_exact hBridge19
private theorem root158SharedFracBridge_e02ebf7ae8b6127c : q11EdgeS003G014082E2AtanP2 = N3.frac (147602406655008242461848385983343181004001) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G014082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G014082E2AtanP2_exact : (q11EdgeS003G014082E2AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G014082E2AtanP2 := by
  have hBridge1 : q11EdgeS003G014082E2AtanP2 = N3.frac (147602406655008242461848385983343181004001) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e02ebf7ae8b6127c
  have hBridge2 : q11EdgeS003G014082E2AtanP1 = N3.frac (384190586369588502001) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_cf5c0195aab6a419
  have hBridge3 : q11EdgeS003G014082E2AtanDown = N3.frac (-19600780249) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-19600780249 : Int) * (-19600780249 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (384190586369588502001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G014082E2AtanDown * q11EdgeS003G014082E2AtanDown) = N3.frac (384190586369588502001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G014082E2AtanDown ^ 2) = (q11EdgeS003G014082E2AtanDown * q11EdgeS003G014082E2AtanDown) := pow_two q11EdgeS003G014082E2AtanDown
  have hBridge10 : (q11EdgeS003G014082E2AtanDown ^ 2) = N3.frac (384190586369588502001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (384190586369588502001 : Int) * (384190586369588502001 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (147602406655008242461848385983343181004001 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G014082E2AtanP1 * (q11EdgeS003G014082E2AtanDown ^ 2)) = N3.frac (147602406655008242461848385983343181004001) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (147602406655008242461848385983343181004001 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (147602406655008242461848385983343181004001 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G014082E2AtanP1 * (q11EdgeS003G014082E2AtanDown ^ 2)) = q11EdgeS003G014082E2AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G014082E2AtanDown ^ 2) 1 q11EdgeS003G014082E2AtanP1 q11EdgeS003G014082E2AtanP2 q11EdgeS003G014082E2AtanP1_exact hBridge19
private theorem root158SharedFracBridge_472c9d7ea851dd1d : q11EdgeS003G014082E2AtanP3 = N3.frac (56707455162350068873614543589877148318194664139752928777506001) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G014082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G014082E2AtanP3_exact : (q11EdgeS003G014082E2AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G014082E2AtanP3 := by
  have hBridge1 : q11EdgeS003G014082E2AtanP3 = N3.frac (56707455162350068873614543589877148318194664139752928777506001) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_472c9d7ea851dd1d
  have hBridge2 : q11EdgeS003G014082E2AtanP2 = N3.frac (147602406655008242461848385983343181004001) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e02ebf7ae8b6127c
  have hBridge3 : q11EdgeS003G014082E2AtanDown = N3.frac (-19600780249) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-19600780249 : Int) * (-19600780249 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (384190586369588502001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G014082E2AtanDown * q11EdgeS003G014082E2AtanDown) = N3.frac (384190586369588502001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G014082E2AtanDown ^ 2) = (q11EdgeS003G014082E2AtanDown * q11EdgeS003G014082E2AtanDown) := pow_two q11EdgeS003G014082E2AtanDown
  have hBridge10 : (q11EdgeS003G014082E2AtanDown ^ 2) = N3.frac (384190586369588502001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (147602406655008242461848385983343181004001 : Int) * (384190586369588502001 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (56707455162350068873614543589877148318194664139752928777506001 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G014082E2AtanP2 * (q11EdgeS003G014082E2AtanDown ^ 2)) = N3.frac (56707455162350068873614543589877148318194664139752928777506001) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (56707455162350068873614543589877148318194664139752928777506001 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (56707455162350068873614543589877148318194664139752928777506001 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G014082E2AtanP2 * (q11EdgeS003G014082E2AtanDown ^ 2)) = q11EdgeS003G014082E2AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G014082E2AtanDown ^ 2) 2 q11EdgeS003G014082E2AtanP2 q11EdgeS003G014082E2AtanP3 q11EdgeS003G014082E2AtanP2_exact hBridge19
private theorem root158SharedFracBridge_2a6c7b99be941bce : q11EdgeS003G014082E2AtanP4 = N3.frac (21786470450350421503436167649675821840046134632468126014368892403837473134378008001) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G014082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G014082E2AtanP4_exact : (q11EdgeS003G014082E2AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G014082E2AtanP4 := by
  have hBridge1 : q11EdgeS003G014082E2AtanP4 = N3.frac (21786470450350421503436167649675821840046134632468126014368892403837473134378008001) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2a6c7b99be941bce
  have hBridge2 : q11EdgeS003G014082E2AtanP3 = N3.frac (56707455162350068873614543589877148318194664139752928777506001) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_472c9d7ea851dd1d
  have hBridge3 : q11EdgeS003G014082E2AtanDown = N3.frac (-19600780249) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-19600780249 : Int) * (-19600780249 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (384190586369588502001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G014082E2AtanDown * q11EdgeS003G014082E2AtanDown) = N3.frac (384190586369588502001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G014082E2AtanDown ^ 2) = (q11EdgeS003G014082E2AtanDown * q11EdgeS003G014082E2AtanDown) := pow_two q11EdgeS003G014082E2AtanDown
  have hBridge10 : (q11EdgeS003G014082E2AtanDown ^ 2) = N3.frac (384190586369588502001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (56707455162350068873614543589877148318194664139752928777506001 : Int) * (384190586369588502001 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (21786470450350421503436167649675821840046134632468126014368892403837473134378008001 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G014082E2AtanP3 * (q11EdgeS003G014082E2AtanDown ^ 2)) = N3.frac (21786470450350421503436167649675821840046134632468126014368892403837473134378008001) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (21786470450350421503436167649675821840046134632468126014368892403837473134378008001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (21786470450350421503436167649675821840046134632468126014368892403837473134378008001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G014082E2AtanP3 * (q11EdgeS003G014082E2AtanDown ^ 2)) = q11EdgeS003G014082E2AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G014082E2AtanDown ^ 2) 3 q11EdgeS003G014082E2AtanP3 q11EdgeS003G014082E2AtanP4 q11EdgeS003G014082E2AtanP3_exact hBridge19
private theorem root158SharedFracBridge_d1661364da023f66 : q11EdgeS003G014082E2AtanP5 = N3.frac (8370156857243841320386206391897108178526906678614034291326490583831564997203783279020728737967982510001) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G014082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G014082E2AtanP5_exact : (q11EdgeS003G014082E2AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G014082E2AtanP5 := by
  have hBridge1 : q11EdgeS003G014082E2AtanP5 = N3.frac (8370156857243841320386206391897108178526906678614034291326490583831564997203783279020728737967982510001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d1661364da023f66
  have hBridge2 : q11EdgeS003G014082E2AtanP4 = N3.frac (21786470450350421503436167649675821840046134632468126014368892403837473134378008001) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2a6c7b99be941bce
  have hBridge3 : q11EdgeS003G014082E2AtanDown = N3.frac (-19600780249) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-19600780249 : Int) * (-19600780249 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (384190586369588502001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G014082E2AtanDown * q11EdgeS003G014082E2AtanDown) = N3.frac (384190586369588502001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G014082E2AtanDown ^ 2) = (q11EdgeS003G014082E2AtanDown * q11EdgeS003G014082E2AtanDown) := pow_two q11EdgeS003G014082E2AtanDown
  have hBridge10 : (q11EdgeS003G014082E2AtanDown ^ 2) = N3.frac (384190586369588502001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (21786470450350421503436167649675821840046134632468126014368892403837473134378008001 : Int) * (384190586369588502001 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (8370156857243841320386206391897108178526906678614034291326490583831564997203783279020728737967982510001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G014082E2AtanP4 * (q11EdgeS003G014082E2AtanDown ^ 2)) = N3.frac (8370156857243841320386206391897108178526906678614034291326490583831564997203783279020728737967982510001) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8370156857243841320386206391897108178526906678614034291326490583831564997203783279020728737967982510001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (8370156857243841320386206391897108178526906678614034291326490583831564997203783279020728737967982510001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G014082E2AtanP4 * (q11EdgeS003G014082E2AtanDown ^ 2)) = q11EdgeS003G014082E2AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G014082E2AtanDown ^ 2) 4 q11EdgeS003G014082E2AtanP4 q11EdgeS003G014082E2AtanP5 q11EdgeS003G014082E2AtanP4_exact hBridge19
private theorem root158SharedFracBridge_5e9ef7b5b9be4e75 : q11EdgeS003G014082E2AtanP6 = N3.frac (3215735470989943476152339699204379565978108249849644616430102411312334363659549877599987295810082594247992959157437591012001) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G014082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G014082E2AtanP6_exact : (q11EdgeS003G014082E2AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G014082E2AtanP6 := by
  have hBridge1 : q11EdgeS003G014082E2AtanP6 = N3.frac (3215735470989943476152339699204379565978108249849644616430102411312334363659549877599987295810082594247992959157437591012001) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_5e9ef7b5b9be4e75
  have hBridge2 : q11EdgeS003G014082E2AtanP5 = N3.frac (8370156857243841320386206391897108178526906678614034291326490583831564997203783279020728737967982510001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d1661364da023f66
  have hBridge3 : q11EdgeS003G014082E2AtanDown = N3.frac (-19600780249) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-19600780249 : Int) * (-19600780249 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (384190586369588502001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G014082E2AtanDown * q11EdgeS003G014082E2AtanDown) = N3.frac (384190586369588502001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G014082E2AtanDown ^ 2) = (q11EdgeS003G014082E2AtanDown * q11EdgeS003G014082E2AtanDown) := pow_two q11EdgeS003G014082E2AtanDown
  have hBridge10 : (q11EdgeS003G014082E2AtanDown ^ 2) = N3.frac (384190586369588502001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8370156857243841320386206391897108178526906678614034291326490583831564997203783279020728737967982510001 : Int) * (384190586369588502001 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (3215735470989943476152339699204379565978108249849644616430102411312334363659549877599987295810082594247992959157437591012001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G014082E2AtanP5 * (q11EdgeS003G014082E2AtanDown ^ 2)) = N3.frac (3215735470989943476152339699204379565978108249849644616430102411312334363659549877599987295810082594247992959157437591012001) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3215735470989943476152339699204379565978108249849644616430102411312334363659549877599987295810082594247992959157437591012001 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (3215735470989943476152339699204379565978108249849644616430102411312334363659549877599987295810082594247992959157437591012001 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G014082E2AtanP5 * (q11EdgeS003G014082E2AtanDown ^ 2)) = q11EdgeS003G014082E2AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G014082E2AtanDown ^ 2) 5 q11EdgeS003G014082E2AtanP5 q11EdgeS003G014082E2AtanP6 q11EdgeS003G014082E2AtanP5_exact hBridge19
def q11EdgeS003G014082E2AtanSeries : QI := ⟨((-2755953403556920483240610481293355376819673010807171708185194887705637385069697586279238314552014261999609877895732999069911847296168149905550598547009996886721 : Rat) / (45045 * 2 ^ 520)), ((-2755953403416301319791189806925332216015444431810061369487054180542094904304450187441729374516167530113109313119161764209085110409928608767818625623367371943231 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS003G014082E2AtanShifted : QI := ⟨((9225587924993270954775317825353560086693558107631579559815412013871125408655055423813086541825110862926998101131725231543890283983431171828259482339326333256566496862207513359 : Rat) / (4295825958251953125 * 2 ^ 520)), ((9225587925006681443247687313084379294658446531526883383041777252414733127775875870027477805442046634899695446320187378786942088817754498774792022937086175466740933293347138801 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS003G014082E2AtanPositive : QI := ⟨((13935785053453815486725281314781019162270986282405043174846005074257884026408825782581128142257840716586981379677665715623287126641977596632311749041528768676743986438798873359 : Rat) / (4295825958251953125 * 2 ^ 520)), ((13935785053467225975271375742478179225503246771247146599978169633283496672250783658633464579304300771222037175520538039245769776819563895278149385299843314651962014632570219761 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS003G014082E2AtanValue : QI := ⟨((519585289437 : Rat) / 549755813888), ((259792644719 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_5cf16da3da5884c3 : q11EdgeS003G014082E2AtanSeries.lo = N3.frac (-2755953403556920483240610481293355376819673010807171708185194887705637385069697586279238314552014261999609877895732999069911847296168149905550598547009996886721) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G014082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_efd8489152fb5c62 : q11EdgeS003G014082E2AtanSeries.hi = N3.frac (-2755953403416301319791189806925332216015444431810061369487054180542094904304450187441729374516167530113109313119161764209085110409928608767818625623367371943231) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G014082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G014082E2AtanSeries_exact : atser q11EdgeS003G014082E2AtanRatio = q11EdgeS003G014082E2AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G014082E2AtanRatio q11EdgeS003G014082E2AtanDown q11EdgeS003G014082E2AtanUp q11EdgeS003G014082E2AtanH0 q11EdgeS003G014082E2AtanP6 q11EdgeS003G014082E2AtanSeries
    q11EdgeS003G014082E2AtanDown_exact q11EdgeS003G014082E2AtanUp_exact q11EdgeS003G014082E2AtanH0_exact q11EdgeS003G014082E2AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G014082E2AtanDown = N3.frac (-19600780249) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G014082E2AtanUp = N3.frac (-2450097531) (137438953472) := rfl
  have hBridge6 : q11EdgeS003G014082E2AtanH0 = N3.frac (8946548185099064306544005333183549574572147382399267015309167642135278031970748670865397907760008312002449097133789720633653) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f8ba65a93f3126bf
  have hBridge7 : q11EdgeS003G014082E2AtanP6 = N3.frac (3215735470989943476152339699204379565978108249849644616430102411312334363659549877599987295810082594247992959157437591012001) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_5e9ef7b5b9be4e75
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-19600780249 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19600780248 rfl
  have hBridge11 : q11EdgeS003G014082E2AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-19600780249 : Int) * (8946548185099064306544005333183549574572147382399267015309167642135278031970748670865397907760008312002449097133789720633653 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (-175359324963216535768088621184014782792986099038448603145749113748595057835175841093641493047948294753973433902727868066715333487119597 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G014082E2AtanDown * q11EdgeS003G014082E2AtanH0) = N3.frac (-175359324963216535768088621184014782792986099038448603145749113748595057835175841093641493047948294753973433902727868066715333487119597) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G014082E2AtanDown) = N3.frac (19600780249) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-19600780249) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (19600780249 : Int) * (3215735470989943476152339699204379565978108249849644616430102411312334363659549877599987295810082594247992959157437591012001 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (63030924305788396564993182491303804011122896550036871417392332232698077565302088601092198510365187368394741401744166415358169122768249 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G014082E2AtanDown) * q11EdgeS003G014082E2AtanP6) = N3.frac (63030924305788396564993182491303804011122896550036871417392332232698077565302088601092198510365187368394741401744166415358169122768249) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (63030924305788396564993182491303804011122896550036871417392332232698077565302088601092198510365187368394741401744166415358169122768249 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (63030924305788396564993182491303804011122896550036871417392332232698077565302088601092198510365187368394741401744166415358169122768249 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G014082E2AtanDown) * q11EdgeS003G014082E2AtanP6) / (13 : Rat)) = N3.frac (63030924305788396564993182491303804011122896550036871417392332232698077565302088601092198510365187368394741401744166415358169122768249) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-175359324963216535768088621184014782792986099038448603145749113748595057835175841093641493047948294753973433902727868066715333487119597 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (63030924305788396564993182491303804011122896550036871417392332232698077565302088601092198510365187368394741401744166415358169122768249 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-2755953403556920483240610481293355376819673010807171708185194887705637385069697586279238314552014261999609877895732999069911847296168149905550598547009996886721 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G014082E2AtanDown * q11EdgeS003G014082E2AtanH0) - (((-q11EdgeS003G014082E2AtanDown) * q11EdgeS003G014082E2AtanP6) / (13 : Rat))) = N3.frac (-2755953403556920483240610481293355376819673010807171708185194887705637385069697586279238314552014261999609877895732999069911847296168149905550598547009996886721) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-175359324963216535768088621184014782792986099038448603145749113748595057835175841093641493047948294753973433902727868066715333487119597 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (63030924305788396564993182491303804011122896550036871417392332232698077565302088601092198510365187368394741401744166415358169122768249 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-2755953403556920483240173676987916263231477608052506972823397806032545629550775057416865716874486718525604308960056168321448871738254062832292166434989212921151 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G014082E2AtanDown * q11EdgeS003G014082E2AtanH0) + (((-q11EdgeS003G014082E2AtanDown) * q11EdgeS003G014082E2AtanP6) / (13 : Rat))) = N3.frac (-2755953403556920483240173676987916263231477608052506972823397806032545629550775057416865716874486718525604308960056168321448871738254062832292166434989212921151) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-2450097531 : Int) * 1099511627776 - (-19600780249 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS003G014082E2AtanUp - q11EdgeS003G014082E2AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-2755953403556920483240173676987916263231477608052506972823397806032545629550775057416865716874486718525604308960056168321448871738254062832292166434989212921151 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-2755953403416301319791189806925332216015444431810061369487054180542094904304450187441729374516167530113109313119161764209085110409928608767818625623367371943231 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G014082E2AtanDown * q11EdgeS003G014082E2AtanH0) + (((-q11EdgeS003G014082E2AtanDown) * q11EdgeS003G014082E2AtanP6) / (13 : Rat))) + (q11EdgeS003G014082E2AtanUp - q11EdgeS003G014082E2AtanDown)) = N3.frac (-2755953403416301319791189806925332216015444431810061369487054180542094904304450187441729374516167530113109313119161764209085110409928608767818625623367371943231) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G014082E2AtanSeries.lo = N3.frac (-2755953403556920483240610481293355376819673010807171708185194887705637385069697586279238314552014261999609877895732999069911847296168149905550598547009996886721) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5cf16da3da5884c3
  have hBridge53 : q11EdgeS003G014082E2AtanSeries.hi = N3.frac (-2755953403416301319791189806925332216015444431810061369487054180542094904304450187441729374516167530113109313119161764209085110409928608767818625623367371943231) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_efd8489152fb5c62
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-2755953403556920483240610481293355376819673010807171708185194887705637385069697586279238314552014261999609877895732999069911847296168149905550598547009996886721 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-2755953403556920483240610481293355376819673010807171708185194887705637385069697586279238314552014261999609877895732999069911847296168149905550598547009996886721 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G014082E2AtanDown * q11EdgeS003G014082E2AtanH0) - (((-q11EdgeS003G014082E2AtanDown) * q11EdgeS003G014082E2AtanP6) / (13 : Rat))) = q11EdgeS003G014082E2AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-2755953403416301319791189806925332216015444431810061369487054180542094904304450187441729374516167530113109313119161764209085110409928608767818625623367371943231 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-2755953403416301319791189806925332216015444431810061369487054180542094904304450187441729374516167530113109313119161764209085110409928608767818625623367371943231 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G014082E2AtanDown * q11EdgeS003G014082E2AtanH0) + (((-q11EdgeS003G014082E2AtanDown) * q11EdgeS003G014082E2AtanP6) / (13 : Rat))) + (q11EdgeS003G014082E2AtanUp - q11EdgeS003G014082E2AtanDown)) = q11EdgeS003G014082E2AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_566de61ac39aedaa : q11EdgeS003G014082E2AtanShifted.lo = N3.frac (9225587924993270954775317825353560086693558107631579559815412013871125408655055423813086541825110862926998101131725231543890283983431171828259482339326333256566496862207513359) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G014082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e38b661f07dfb529 : q11EdgeS003G014082E2AtanShifted.hi = N3.frac (9225587925006681443247687313084379294658446531526883383041777252414733127775875870027477805442046634899695446320187378786942088817754498774792022937086175466740933293347138801) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G014082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G014082E2AtanShifted_exact : atanS q11EdgeS003G014082E2AtanReduced = q11EdgeS003G014082E2AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G014082E2AtanReduced q11EdgeS003G014082E2AtanRatio q11EdgeS003G014082E2AtanIndex q11EdgeS003G014082E2AtanSeries q11EdgeS003G014082E2AtanShifted
    q11EdgeS003G014082E2AtanIndex_exact q11EdgeS003G014082E2AtanRatio_exact q11EdgeS003G014082E2AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G014082E2AtanSeries.lo = N3.frac (-2755953403556920483240610481293355376819673010807171708185194887705637385069697586279238314552014261999609877895732999069911847296168149905550598547009996886721) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5cf16da3da5884c3
  have hBridge9 : q11EdgeS003G014082E2AtanSeries.hi = N3.frac (-2755953403416301319791189806925332216015444431810061369487054180542094904304450187441729374516167530113109313119161764209085110409928608767818625623367371943231) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_efd8489152fb5c62
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((643501108793284386802 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-2755953403556920483240610481293355376819673010807171708185194887705637385069697586279238314552014261999609877895732999069911847296168149905550598547009996886721 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (9225587924993270954775317825353560086693558107631579559815412013871125408655055423813086541825110862926998101131725231543890283983431171828259482339326333256566496862207513359 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS003G014082E2AtanSeries.lo) = N3.frac (9225587924993270954775317825353560086693558107631579559815412013871125408655055423813086541825110862926998101131725231543890283983431171828259482339326333256566496862207513359) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((643501108793284386803 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-2755953403416301319791189806925332216015444431810061369487054180542094904304450187441729374516167530113109313119161764209085110409928608767818625623367371943231 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (9225587925006681443247687313084379294658446531526883383041777252414733127775875870027477805442046634899695446320187378786942088817754498774792022937086175466740933293347138801 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS003G014082E2AtanSeries.hi) = N3.frac (9225587925006681443247687313084379294658446531526883383041777252414733127775875870027477805442046634899695446320187378786942088817754498774792022937086175466740933293347138801) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G014082E2AtanShifted.lo = N3.frac (9225587924993270954775317825353560086693558107631579559815412013871125408655055423813086541825110862926998101131725231543890283983431171828259482339326333256566496862207513359) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_566de61ac39aedaa
  have hBridge21 : q11EdgeS003G014082E2AtanShifted.hi = N3.frac (9225587925006681443247687313084379294658446531526883383041777252414733127775875870027477805442046634899695446320187378786942088817754498774792022937086175466740933293347138801) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e38b661f07dfb529
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (9225587924993270954775317825353560086693558107631579559815412013871125408655055423813086541825110862926998101131725231543890283983431171828259482339326333256566496862207513359 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (9225587924993270954775317825353560086693558107631579559815412013871125408655055423813086541825110862926998101131725231543890283983431171828259482339326333256566496862207513359 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS003G014082E2AtanSeries.lo) = q11EdgeS003G014082E2AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (9225587925006681443247687313084379294658446531526883383041777252414733127775875870027477805442046634899695446320187378786942088817754498774792022937086175466740933293347138801 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (9225587925006681443247687313084379294658446531526883383041777252414733127775875870027477805442046634899695446320187378786942088817754498774792022937086175466740933293347138801 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS003G014082E2AtanSeries.hi) = q11EdgeS003G014082E2AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G014082E2AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_77227e1158794739 : q11EdgeS003G014082E2AtanPositive.lo = N3.frac (13935785053453815486725281314781019162270986282405043174846005074257884026408825782581128142257840716586981379677665715623287126641977596632311749041528768676743986438798873359) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G014082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f5c9b31053a331dd : q11EdgeS003G014082E2AtanPositive.hi = N3.frac (13935785053467225975271375742478179225503246771247146599978169633283496672250783658633464579304300771222037175520538039245769776819563895278149385299843314651962014632570219761) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G014082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G014082E2AtanPositive_exact : atanP q11EdgeS003G014082E2AtanMagnitude = q11EdgeS003G014082E2AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G014082E2AtanMagnitude q11EdgeS003G014082E2AtanReduced q11EdgeS003G014082E2AtanShifted q11EdgeS003G014082E2AtanPositive
    q11EdgeS003G014082E2AtanReduced_exact q11EdgeS003G014082E2AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G014082E2AtanMagnitude = N3.frac (75224043831662863289) (54350358490000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (54350358490000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54350358489999999999 rfl
  have hInt7 : (1 : Int) * 54350358490000000000 < (75224043831662863289 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20873685341662863288 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G014082E2AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G014082E2AtanShifted.lo = N3.frac (9225587924993270954775317825353560086693558107631579559815412013871125408655055423813086541825110862926998101131725231543890283983431171828259482339326333256566496862207513359) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_566de61ac39aedaa
  have hBridge24 : q11EdgeS003G014082E2AtanShifted.hi = N3.frac (9225587925006681443247687313084379294658446531526883383041777252414733127775875870027477805442046634899695446320187378786942088817754498774792022937086175466740933293347138801) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e38b661f07dfb529
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (9225587925006681443247687313084379294658446531526883383041777252414733127775875870027477805442046634899695446320187378786942088817754498774792022937086175466740933293347138801 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (13935785053453815486725281314781019162270986282405043174846005074257884026408825782581128142257840716586981379677665715623287126641977596632311749041528768676743986438798873359 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G014082E2AtanShifted.hi) = N3.frac (13935785053453815486725281314781019162270986282405043174846005074257884026408825782581128142257840716586981379677665715623287126641977596632311749041528768676743986438798873359) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (9225587924993270954775317825353560086693558107631579559815412013871125408655055423813086541825110862926998101131725231543890283983431171828259482339326333256566496862207513359 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (13935785053467225975271375742478179225503246771247146599978169633283496672250783658633464579304300771222037175520538039245769776819563895278149385299843314651962014632570219761 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G014082E2AtanShifted.lo) = N3.frac (13935785053467225975271375742478179225503246771247146599978169633283496672250783658633464579304300771222037175520538039245769776819563895278149385299843314651962014632570219761) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G014082E2AtanPositive.lo = N3.frac (13935785053453815486725281314781019162270986282405043174846005074257884026408825782581128142257840716586981379677665715623287126641977596632311749041528768676743986438798873359) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_77227e1158794739
  have hBridge46 : q11EdgeS003G014082E2AtanPositive.hi = N3.frac (13935785053467225975271375742478179225503246771247146599978169633283496672250783658633464579304300771222037175520538039245769776819563895278149385299843314651962014632570219761) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f5c9b31053a331dd
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (13935785053453815486725281314781019162270986282405043174846005074257884026408825782581128142257840716586981379677665715623287126641977596632311749041528768676743986438798873359 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (13935785053453815486725281314781019162270986282405043174846005074257884026408825782581128142257840716586981379677665715623287126641977596632311749041528768676743986438798873359 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G014082E2AtanShifted.hi) = q11EdgeS003G014082E2AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (13935785053467225975271375742478179225503246771247146599978169633283496672250783658633464579304300771222037175520538039245769776819563895278149385299843314651962014632570219761 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (13935785053467225975271375742478179225503246771247146599978169633283496672250783658633464579304300771222037175520538039245769776819563895278149385299843314651962014632570219761 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G014082E2AtanShifted.lo) = q11EdgeS003G014082E2AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G014082E2AtanValue_exact : atanI q11EdgeS003G014082E2AtanArgument = q11EdgeS003G014082E2AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G014082E2AtanArgument q11EdgeS003G014082E2AtanMagnitude q11EdgeS003G014082E2AtanPositive q11EdgeS003G014082E2AtanValue
    q11EdgeS003G014082E2AtanMagnitude_exact q11EdgeS003G014082E2AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G014082E2AtanArgument = N3.frac (75224043831662863289) (54350358490000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (54350358490000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54350358489999999999 rfl
  have hInt7 : (0 : Int) * 54350358490000000000 ≤ (75224043831662863289 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 75224043831662863289 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G014082E2AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G014082E2AtanPositive.lo = N3.frac (13935785053453815486725281314781019162270986282405043174846005074257884026408825782581128142257840716586981379677665715623287126641977596632311749041528768676743986438798873359) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_77227e1158794739
  have hBridge10 : q11EdgeS003G014082E2AtanPositive.hi = N3.frac (13935785053467225975271375742478179225503246771247146599978169633283496672250783658633464579304300771222037175520538039245769776819563895278149385299843314651962014632570219761) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f5c9b31053a331dd
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1039170578874 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (13935785053453815486725281314781019162270986282405043174846005074257884026408825782581128142257840716586981379677665715623287126641977596632311749041528768676743986438798873359 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 4790907889015623045902562872373315591954969141623270046832644391582476522046659146523916343563575457642609821677198802631260152130119382912209935691942276943018649228970819584 rfl
  have hInt13 : (13935785053453815486725281314781019162270986282405043174846005074257884026408825782581128142257840716586981379677665715623287126641977596632311749041528768676743986438798873359 : Int) * 1099511627776 < ((1039170578874 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 9954080104252548007571850116986604789204894954777715297394841576006558163858197385947773787318459818243559246975395537229758979980821370096508416834401915056981350771029180415 rfl
  have hBridge14 : (rdn q11EdgeS003G014082E2AtanPositive.lo) = N3.frac (1039170578874) 1099511627776 := root129_rdn_cert (1039170578874 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1039170578876 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (13935785053467225975271375742478179225503246771247146599978169633283496672250783658633464579304300771222037175520538039245769776819563895278149385299843314651962014632570219761 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 4790907986335139797135750179935213253625727456033486931153751129334744173269887479001670623033631901536123226519960069846527714818982599287116042595961620777612876039151681535 rfl
  have hInt17 : (13935785053467225975271375742478179225503246771247146599978169633283496672250783658633464579304300771222037175520538039245769776819563895278149385299843314651962014632570219761 : Int) * 1099511627776 ≤ (1039170578876 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 9954080006933031256338662809424707127534136640367498413073734838254290512634969053470019507848403374350045842132634270014491417291958153721602309930382571222387123960848318464 rfl
  have hBridge18 : (rup q11EdgeS003G014082E2AtanPositive.hi) = N3.frac (1039170578876) 1099511627776 := root129_rup_cert (1039170578876 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G014082E2AtanValue.lo = N3.frac (519585289437) (549755813888) := rfl
  have hBridge20 : q11EdgeS003G014082E2AtanValue.hi = N3.frac (259792644719) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1039170578874 : Int) * 549755813888 = (519585289437 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G014082E2AtanPositive.lo) = q11EdgeS003G014082E2AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1039170578876 : Int) * 274877906944 = (259792644719 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G014082E2AtanPositive.hi) = q11EdgeS003G014082E2AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G014082E2 : EV := ⟨⟨((-448157236035 : Rat) / 1099511627776), ((-448157236033 : Rat) / 1099511627776)⟩, ⟨((-1719217533727 : Rat) / 2199023255552), ((-1719217533725 : Rat) / 2199023255552)⟩, ⟨((519585289437 : Rat) / 549755813888), ((259792644719 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS003G014082E2AtU_exact : edge q11EdgeS003G014082E2U q11EdgeS003G014082Y = q11EdgeS003G014082E2 := by
  refine q11Edge082_exact q11EdgeS003G014082E2U q11EdgeS003G014082Y q11EdgeS003G014082E2LogArgument q11EdgeS003G014082E2AtanArgument q11EdgeS003G014082E2LogValue q11EdgeS003G014082E2AtanValue q11EdgeS003G014082E2
    q11EdgeS003G014082E2LogArgument_exact q11EdgeS003G014082E2AtanArgument_exact q11EdgeS003G014082E2LogValue_exact q11EdgeS003G014082E2AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G014082E2U = N3.frac (75224043831662863289) (202816461802779805000) := rfl
  have hBridge5 : q11EdgeS003G014082Y = N3.frac (10870071698000000) (40563292360555961) := rfl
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
  have hInt17 : 0 < (202816461802779805000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 202816461802779804999 rfl
  have hInt18 : (0 : Int) * 202816461802779805000 ≤ (75224043831662863289 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 75224043831662863289 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G014082E2U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (40563292360555961 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40563292360555960 rfl
  have hInt22 : (0 : Int) * 40563292360555961 ≤ (10870071698000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10870071698000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G014082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G014082E2LogValue.lo = N3.frac (-1719217533727) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G014082E2LogValue.hi = N3.frac (-1719217533725) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (-1719217533727 : Int) * (2199023255552 : Int) = (-1719217533727 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G014082E2LogValue.lo) = N3.frac (-1719217533727) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (-1719217533725 : Int) * (2199023255552 : Int) = (-1719217533725 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G014082E2LogValue.hi) = N3.frac (-1719217533725) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G014082E2AtanValue.lo = N3.frac (519585289437) (549755813888) := rfl
  have hBridge37 : q11EdgeS003G014082E2AtanValue.hi = N3.frac (259792644719) (274877906944) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((-1719217533727 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-3918240789279 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G014082E2LogValue.lo) - (1 : Rat)) = N3.frac (-3918240789279) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (202816461802779805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (445998116113086701754499727360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (75224043831662863289 : Int) * (-3918240789279 : Int) * (445998116113086701754499727360000 : Int) = (-294745916875732788864524433878631 : Int) * 202816461802779805000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G014082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G014082E2LogValue.lo) - (1 : Rat))) = N3.frac (-294745916875732788864524433878631) (445998116113086701754499727360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (40563292360555961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (174218014106674492872851456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (10870071698000000 : Int) * (519585289437 : Int) * (174218014106674492872851456 : Int) = (44124448042236500422078125 : Int) * 40563292360555961 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS003G014082Y * q11EdgeS003G014082E2AtanValue.lo) = N3.frac (44124448042236500422078125) (174218014106674492872851456) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (445998116113086701754499727360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (174218014106674492872851456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (445998116113086701754499727360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-294745916875732788864524433878631 : Int) * 174218014106674492872851456 + (44124448042236500422078125 : Int) * 445998116113086701754499727360000) * (445998116113086701754499727360000 : Int) = (-181787329887607347784004433878631 : Int) * 445998116113086701754499727360000 * 174218014106674492872851456 := rfl
  have hBridge57 : ((q11EdgeS003G014082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G014082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS003G014082Y * q11EdgeS003G014082E2AtanValue.lo)) = N3.frac (-181787329887607347784004433878631) (445998116113086701754499727360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((-1719217533725 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-3918240789277 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G014082E2LogValue.hi) - (1 : Rat)) = N3.frac (-3918240789277) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (202816461802779805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (445998116113086701754499727360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (75224043831662863289 : Int) * (-3918240789277 : Int) * (445998116113086701754499727360000 : Int) = (-294745916875582340776861108152053 : Int) * 202816461802779805000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G014082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G014082E2LogValue.hi) - (1 : Rat))) = N3.frac (-294745916875582340776861108152053) (445998116113086701754499727360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (40563292360555961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (87109007053337246436425728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (10870071698000000 : Int) * (259792644719 : Int) * (87109007053337246436425728 : Int) = (22062224021160711428609375 : Int) * 40563292360555961 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS003G014082Y * q11EdgeS003G014082E2AtanValue.hi) = N3.frac (22062224021160711428609375) (87109007053337246436425728) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (445998116113086701754499727360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (87109007053337246436425728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (445998116113086701754499727360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-294745916875582340776861108152053 : Int) * 87109007053337246436425728 + (22062224021160711428609375 : Int) * 445998116113086701754499727360000) * (445998116113086701754499727360000 : Int) = (-181787329887239498262381108152053 : Int) * 445998116113086701754499727360000 * 87109007053337246436425728 := rfl
  have hBridge77 : ((q11EdgeS003G014082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G014082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS003G014082Y * q11EdgeS003G014082E2AtanValue.hi)) = N3.frac (-181787329887239498262381108152053) (445998116113086701754499727360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (445998116113086701754499727360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-448157236035 : Int) * 445998116113086701754499727360000 ≤ (-181787329887607347784004433878631 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 282083658682121388323735385145344 rfl
  have hInt80 : (-181787329887607347784004433878631 : Int) * 1099511627776 < ((-448157236035 : Int)+1) * 445998116113086701754499727360000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 163914457430965313430764342214655 rfl
  have hBridge81 : (rdn ((q11EdgeS003G014082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G014082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS003G014082Y * q11EdgeS003G014082E2AtanValue.lo))) = N3.frac (-448157236035) 1099511627776 := root129_rdn_cert (-448157236035 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (445998116113086701754499727360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-448157236033 : Int)-1) * 445998116113086701754499727360000 < (-181787329887239498262381108152053 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 240540368865720466129670344015871 rfl
  have hInt84 : (-181787329887239498262381108152053 : Int) * 1099511627776 ≤ (-448157236033 : Int) * 445998116113086701754499727360000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 205457747247366235624829383344128 rfl
  have hBridge85 : (rup ((q11EdgeS003G014082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G014082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS003G014082Y * q11EdgeS003G014082E2AtanValue.hi))) = N3.frac (-448157236033) 1099511627776 := root129_rup_cert (-448157236033 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G014082E2.g.lo = N3.frac (-448157236035) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-448157236035 : Int) * 1099511627776 = (-448157236035 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G014082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G014082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS003G014082Y * q11EdgeS003G014082E2AtanValue.lo))) = q11EdgeS003G014082E2.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G014082E2.g.hi = N3.frac (-448157236033) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-448157236033 : Int) * 1099511627776 = (-448157236033 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G014082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G014082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS003G014082Y * q11EdgeS003G014082E2AtanValue.hi))) = q11EdgeS003G014082E2.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G014082E2.l.lo = N3.frac (-1719217533727) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (-1719217533727 : Int) * 2199023255552 = (-1719217533727 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G014082E2LogValue.lo) = q11EdgeS003G014082E2.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G014082E2.l.hi = N3.frac (-1719217533725) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (-1719217533725 : Int) * 2199023255552 = (-1719217533725 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G014082E2LogValue.hi) = q11EdgeS003G014082E2.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G014082E2.a.lo = N3.frac (519585289437) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (519585289437 : Int) * 549755813888 = (519585289437 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS003G014082E2AtanValue.lo = q11EdgeS003G014082E2.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G014082E2.a.hi = N3.frac (259792644719) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (259792644719 : Int) * 274877906944 = (259792644719 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS003G014082E2AtanValue.hi = q11EdgeS003G014082E2.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G014082E2_exact : edge (q11EdgeS003G014082X - 2) q11EdgeS003G014082Y = q11EdgeS003G014082E2 := by
  rw [q11EdgeS003G014082E2U_exact]
  exact q11EdgeS003G014082E2AtU_exact

end Li2Lean.P0.Q11Data
end
