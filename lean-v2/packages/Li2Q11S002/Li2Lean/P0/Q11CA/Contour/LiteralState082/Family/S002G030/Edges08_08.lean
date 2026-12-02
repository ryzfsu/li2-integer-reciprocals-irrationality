/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G030.Coordinates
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
def q11EdgeS002G030082P08U : Rat := ((358216886923928030831 : Rat) / 314755472843930845000)
def q11EdgeS002G030082P08LogArgument : Rat := ((132015564683988286121084880687249286550561 : Rat) / 99071007685206487618886951142414025000000)
def q11EdgeS002G030082P08AtanArgument : Rat := ((51173840989132575833 : Rat) / 8685228612500000000)
theorem q11EdgeS002G030082P08U_exact : q11EdgeS002G030082X - pinnedEdge 8 = q11EdgeS002G030082P08U := by
  have hBridge1 : q11EdgeS002G030082X = N3.frac (751661227978841587081) (314755472843930845000) := rfl
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (314755472843930845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (314755472843930845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751661227978841587081 : Int) * 32 - (40 : Int) * 314755472843930845000) * (314755472843930845000 : Int) = (358216886923928030831 : Int) * 314755472843930845000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G030082X - pinnedEdge 8) = N3.frac (358216886923928030831) (314755472843930845000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G030082P08U = N3.frac (358216886923928030831) (314755472843930845000) := rfl
  have hInt9 : (314755472843930845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (314755472843930845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (358216886923928030831 : Int) * 314755472843930845000 = (358216886923928030831 : Int) * 314755472843930845000 := rfl
  have hBridge12 : (q11EdgeS002G030082X - pinnedEdge 8) = q11EdgeS002G030082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G030082P08LogArgument_exact : q11EdgeS002G030082P08U ^ 2 + q11EdgeS002G030082Y ^ 2 = q11EdgeS002G030082P08LogArgument := by
  have hBridge1 : q11EdgeS002G030082P08U = N3.frac (358216886923928030831) (314755472843930845000) := rfl
  have hInt2 : (314755472843930845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (314755472843930845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (99071007685206487618886951142414025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (358216886923928030831 : Int) * (358216886923928030831 : Int) * (99071007685206487618886951142414025000000 : Int) = (128319338077470241038428630687249286550561 : Int) * 314755472843930845000 * 314755472843930845000 := rfl
  have hBridge6 : (q11EdgeS002G030082P08U * q11EdgeS002G030082P08U) = N3.frac (128319338077470241038428630687249286550561) (99071007685206487618886951142414025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082P08U ^ 2) = (q11EdgeS002G030082P08U * q11EdgeS002G030082P08U) := pow_two q11EdgeS002G030082P08U
  have hBridge8 : (q11EdgeS002G030082P08U ^ 2) = N3.frac (128319338077470241038428630687249286550561) (99071007685206487618886951142414025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G030082Y = N3.frac (12159320057500000) (62951094568786169) := rfl
  have hInt10 : (62951094568786169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (62951094568786169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3962840307408259504755478045696561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12159320057500000 : Int) * (12159320057500000 : Int) * (3962840307408259504755478045696561 : Int) = (147849064260721803306250000000000 : Int) * 62951094568786169 * 62951094568786169 := rfl
  have hBridge14 : (q11EdgeS002G030082Y * q11EdgeS002G030082Y) = N3.frac (147849064260721803306250000000000) (3962840307408259504755478045696561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G030082Y ^ 2) = (q11EdgeS002G030082Y * q11EdgeS002G030082Y) := pow_two q11EdgeS002G030082Y
  have hBridge16 : (q11EdgeS002G030082Y ^ 2) = N3.frac (147849064260721803306250000000000) (3962840307408259504755478045696561) := hBridge15.trans hBridge14
  have hInt17 : (99071007685206487618886951142414025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3962840307408259504755478045696561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (99071007685206487618886951142414025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((128319338077470241038428630687249286550561 : Int) * 3962840307408259504755478045696561 + (147849064260721803306250000000000 : Int) * 99071007685206487618886951142414025000000) * (99071007685206487618886951142414025000000 : Int) = (132015564683988286121084880687249286550561 : Int) * 99071007685206487618886951142414025000000 * 3962840307408259504755478045696561 := rfl
  have hBridge21 : ((q11EdgeS002G030082P08U ^ 2) + (q11EdgeS002G030082Y ^ 2)) = N3.frac (132015564683988286121084880687249286550561) (99071007685206487618886951142414025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G030082P08LogArgument = N3.frac (132015564683988286121084880687249286550561) (99071007685206487618886951142414025000000) := rfl
  have hInt23 : (99071007685206487618886951142414025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (99071007685206487618886951142414025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (132015564683988286121084880687249286550561 : Int) * 99071007685206487618886951142414025000000 = (132015564683988286121084880687249286550561 : Int) * 99071007685206487618886951142414025000000 := rfl
  have hBridge26 : ((q11EdgeS002G030082P08U ^ 2) + (q11EdgeS002G030082Y ^ 2)) = q11EdgeS002G030082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G030082P08AtanArgument_exact : q11EdgeS002G030082P08U / q11EdgeS002G030082Y = q11EdgeS002G030082P08AtanArgument := by
  have hBridge1 : q11EdgeS002G030082P08U = N3.frac (358216886923928030831) (314755472843930845000) := rfl
  have hBridge2 : q11EdgeS002G030082Y = N3.frac (12159320057500000) (62951094568786169) := rfl
  have hInt3 : (314755472843930845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62951094568786169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8685228612500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (12159320057500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (358216886923928030831 : Int) * 62951094568786169 * (8685228612500000000 : Int) = (51173840989132575833 : Int) * 314755472843930845000 * (12159320057500000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G030082P08U / q11EdgeS002G030082Y) = N3.frac (51173840989132575833) (8685228612500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G030082P08AtanArgument = N3.frac (51173840989132575833) (8685228612500000000) := rfl
  have hInt10 : (8685228612500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (8685228612500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (51173840989132575833 : Int) * 8685228612500000000 = (51173840989132575833 : Int) * 8685228612500000000 := rfl
  have hBridge13 : (q11EdgeS002G030082P08U / q11EdgeS002G030082Y) = q11EdgeS002G030082P08AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G030082P08LogK : Int := 0
def q11EdgeS002G030082P08LogDown : Rat := ((366284374735 : Rat) / 274877906944)
def q11EdgeS002G030082P08LogUp : Rat := ((1465137498941 : Rat) / 1099511627776)
def q11EdgeS002G030082P08LogY : Rat := ((91406467791 : Rat) / 641162281679)
theorem q11EdgeS002G030082P08LogK_exact : logRed q11EdgeS002G030082P08LogArgument = q11EdgeS002G030082P08LogK := by
  have hBridge1 : q11EdgeS002G030082P08LogArgument = N3.frac (132015564683988286121084880687249286550561) (99071007685206487618886951142414025000000) := rfl
  have hInt2 : (99071007685206487618886951142414025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (22862758793337905893583555850048747507041 : Int) * 132015564683988286121084880687249286550561 + (-30465421548215592471910121038530963544278 : Int) * 99071007685206487618886951142414025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G030082P08LogArgument.num = (132015564683988286121084880687249286550561 : Int) ∧ q11EdgeS002G030082P08LogArgument.den = (99071007685206487618886951142414025000000 : Nat) := N3.canonical hInt2 (22862758793337905893583555850048747507041) (-30465421548215592471910121038530963544278) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 136 ≤ 132015564683988286121084880687249286550561 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (132015564683988286121084880687249286550561 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 132015564683988286121084880687249286550561 = 136 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 99071007685206487618886951142414025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (99071007685206487618886951142414025000000 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 99071007685206487618886951142414025000000 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (99071007685206487618886951142414025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (99071007685206487618886951142414025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (132015564683988286121084880687249286550561 : Int) * 1 * (99071007685206487618886951142414025000000 : Int) = (132015564683988286121084880687249286550561 : Int) * 99071007685206487618886951142414025000000 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS002G030082P08LogArgument / pow2z (0 : Int)) = N3.frac (132015564683988286121084880687249286550561) (99071007685206487618886951142414025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (99071007685206487618886951142414025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 99071007685206487618886951142414024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (132015564683988286121084880687249286550561 : Int) * 3 ≤ (4 : Int) * 99071007685206487618886951142414025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 237336688861092112293162507908240348317 rfl
  have hBridge42 : (q11EdgeS002G030082P08LogArgument / pow2z (0 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (99071007685206487618886951142414025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 99071007685206487618886951142414024999999 rfl
  have hInt45 : (2 : Int) * 99071007685206487618886951142414025000000 ≤ (132015564683988286121084880687249286550561 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 197904678681551883125480739776919809651683 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G030082P08LogArgument / pow2z (0 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (136 : Int) - 136 = 0 := rfl
  have he : (Nat.log2 q11EdgeS002G030082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G030082P08LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 132015564683988286121084880687249286550561 : Int) - (Nat.log2 99071007685206487618886951142414025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G030082P08LogArgument (0) he hBridge42 hBridge46
theorem q11EdgeS002G030082P08LogDown_exact : rdn (q11EdgeS002G030082P08LogArgument / pow2z q11EdgeS002G030082P08LogK) = q11EdgeS002G030082P08LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt3 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G030082P08LogK = pow2z (0 : Int) := by simp only [q11EdgeS002G030082P08LogK]
  have hBridge8 : pow2z q11EdgeS002G030082P08LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G030082P08LogArgument = N3.frac (132015564683988286121084880687249286550561) (99071007685206487618886951142414025000000) := rfl
  have hInt10 : (99071007685206487618886951142414025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (99071007685206487618886951142414025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (132015564683988286121084880687249286550561 : Int) * 1 * (99071007685206487618886951142414025000000 : Int) = (132015564683988286121084880687249286550561 : Int) * 99071007685206487618886951142414025000000 * (1 : Int) := rfl
  have hBridge15 : (q11EdgeS002G030082P08LogArgument / pow2z q11EdgeS002G030082P08LogK) = N3.frac (132015564683988286121084880687249286550561) (99071007685206487618886951142414025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (99071007685206487618886951142414025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1465137498940 : Int) * 99071007685206487618886951142414025000000 ≤ (132015564683988286121084880687249286550561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 90827409312362696101748280623355735982336 rfl
  have hInt18 : (132015564683988286121084880687249286550561 : Int) * 1099511627776 < ((1465137498940 : Int)+1) * 99071007685206487618886951142414025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8243598372843791517138670519058289017663 rfl
  have hBridge19 : (rdn (q11EdgeS002G030082P08LogArgument / pow2z q11EdgeS002G030082P08LogK)) = N3.frac (1465137498940) 1099511627776 := root129_rdn_cert (1465137498940 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G030082P08LogDown = N3.frac (366284374735) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1465137498940 : Int) * 274877906944 = (366284374735 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G030082P08LogArgument / pow2z q11EdgeS002G030082P08LogK)) = q11EdgeS002G030082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G030082P08LogUp_exact : rup (q11EdgeS002G030082P08LogArgument / pow2z q11EdgeS002G030082P08LogK) = q11EdgeS002G030082P08LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt3 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G030082P08LogK = pow2z (0 : Int) := by simp only [q11EdgeS002G030082P08LogK]
  have hBridge8 : pow2z q11EdgeS002G030082P08LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G030082P08LogArgument = N3.frac (132015564683988286121084880687249286550561) (99071007685206487618886951142414025000000) := rfl
  have hInt10 : (99071007685206487618886951142414025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (99071007685206487618886951142414025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (132015564683988286121084880687249286550561 : Int) * 1 * (99071007685206487618886951142414025000000 : Int) = (132015564683988286121084880687249286550561 : Int) * 99071007685206487618886951142414025000000 * (1 : Int) := rfl
  have hBridge15 : (q11EdgeS002G030082P08LogArgument / pow2z q11EdgeS002G030082P08LogK) = N3.frac (132015564683988286121084880687249286550561) (99071007685206487618886951142414025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (99071007685206487618886951142414025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1465137498941 : Int)-1) * 99071007685206487618886951142414025000000 < (132015564683988286121084880687249286550561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 90827409312362696101748280623355735982335 rfl
  have hInt18 : (132015564683988286121084880687249286550561 : Int) * 1099511627776 ≤ (1465137498941 : Int) * 99071007685206487618886951142414025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8243598372843791517138670519058289017664 rfl
  have hBridge19 : (rup (q11EdgeS002G030082P08LogArgument / pow2z q11EdgeS002G030082P08LogK)) = N3.frac (1465137498941) 1099511627776 := root129_rup_cert (1465137498941 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G030082P08LogUp = N3.frac (1465137498941) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1465137498941 : Int) * 1099511627776 = (1465137498941 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G030082P08LogArgument / pow2z q11EdgeS002G030082P08LogK)) = q11EdgeS002G030082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G030082P08LogY_exact : logCoordinate q11EdgeS002G030082P08LogDown = q11EdgeS002G030082P08LogY := by
  have hBridge1 : q11EdgeS002G030082P08LogDown = N3.frac (366284374735) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((366284374735 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (91406467791 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS002G030082P08LogDown - (1 : Rat)) = N3.frac (91406467791) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((366284374735 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (641162281679 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS002G030082P08LogDown + (1 : Rat)) = N3.frac (641162281679) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (641162281679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (641162281679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (91406467791 : Int) * 274877906944 * (641162281679 : Int) = (91406467791 : Int) * 274877906944 * (641162281679 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G030082P08LogDown - (1 : Rat)) / (q11EdgeS002G030082P08LogDown + (1 : Rat))) = N3.frac (91406467791) (641162281679) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G030082P08LogDown = ((q11EdgeS002G030082P08LogDown - (1 : Rat)) / (q11EdgeS002G030082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G030082P08LogDown = N3.frac (91406467791) (641162281679) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G030082P08LogY = N3.frac (91406467791) (641162281679) := rfl
  have hInt23 : (641162281679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (641162281679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (91406467791 : Int) * 641162281679 = (91406467791 : Int) * 641162281679 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G030082P08LogDown = q11EdgeS002G030082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G030082P08LogH0 : Rat := ((4551021499573437338063333606781357602423607595827460852827040892176750072801507321695918139369005337448731180521356172172 : Rat) / 4520020316854339807582556936572004146855474107480402886023903032300275972193235371826152856599431343631723112143835212385)
def q11EdgeS002G030082P08LogH1 : Rat := ((11131294263641783316323773267582844824298505252864902442874033220520809323371366849969560578229281 : Rat) / 32985700405037814536215888893967486367356993683635095940160797370137470921901574064538059259933955)
def q11EdgeS002G030082P08LogH2 : Rat := ((5428225697445868249776317081854524539995145439475841902242542226980581472 : Rat) / 26746596375383186907060437118544616364306015476122629141078080424478279585)
def q11EdgeS002G030082P08LogH3 : Rat := ((1888810962776679020403600705066751734444895975031 : Rat) / 13012555299115060742596489823681001147356855655437)
def q11EdgeS002G030082P08LogH4 : Rat := ((4597176067112278813426580 : Rat) / 40697818073334312566845059)
def q11EdgeS002G030082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G030082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G030082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G030082P08LogP1 : Rat := ((8355142354027120419681 : Rat) / 411089071447821339059041)
def q11EdgeS002G030082P08LogP2 : Rat := ((69808403756057851250270692055311673572141761 : Rat) / 168994224663831957696058309398454560355283839681)
def q11EdgeS002G030082P08LogP3 : Rat := ((583259150889264870262493498828248286266618466875780354988346398241 : Rat) / 69471678897099186771585550957258743803392247989928906859943066037605921)
def q11EdgeS002G030082P08LogP4 : Rat := ((4873213234968791914409375097348635468535896664213998222246664128488389315498500680181121 : Rat) / 28559047969729709555165271769668819365677050808342074407065625428690451014633397458474510181761)
def q11EdgeS002G030082P08LogP5 : Rat := ((40716390299693270780421870072186798991151949812821068254520940060928157009029444882851128114471609960613042401 : Rat) / 11740312511309973526188459575511699082741491188260786716945202681299418109592819147600397030128393100342137953620351201)
def q11EdgeS002G030082P08LogP6 : Rat := ((340191237096066245499116479497149577165246686884851707881437915048577539197358892702292769037611289186795070641084517543957367894081 : Rat) / 4826314168781656479701852797350678405968465280932965517525930298184006626434145600923363054418358200599654654677019295463110010401777294258241)
theorem q11EdgeS002G030082P08LogH6_exact : hsum (q11EdgeS002G030082P08LogY ^ 2) 6 0 = q11EdgeS002G030082P08LogH6 := by
  have hBridge1 : q11EdgeS002G030082P08LogY = N3.frac (91406467791) (641162281679) := rfl
  have hInt2 : (641162281679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (641162281679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (411089071447821339059041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (91406467791 : Int) * (91406467791 : Int) * (411089071447821339059041 : Int) = (8355142354027120419681 : Int) * 641162281679 * 641162281679 := rfl
  have hBridge6 : (q11EdgeS002G030082P08LogY * q11EdgeS002G030082P08LogY) = N3.frac (8355142354027120419681) (411089071447821339059041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082P08LogY ^ 2) = (q11EdgeS002G030082P08LogY * q11EdgeS002G030082P08LogY) := pow_two q11EdgeS002G030082P08LogY
  have hBridge8 : (q11EdgeS002G030082P08LogY ^ 2) = N3.frac (8355142354027120419681) (411089071447821339059041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G030082P08LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G030082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G030082P08LogH5_exact : hsum (q11EdgeS002G030082P08LogY ^ 2) 5 1 = q11EdgeS002G030082P08LogH5 := by
  have hBridge1 : q11EdgeS002G030082P08LogY = N3.frac (91406467791) (641162281679) := rfl
  have hInt2 : (641162281679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (641162281679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (411089071447821339059041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (91406467791 : Int) * (91406467791 : Int) * (411089071447821339059041 : Int) = (8355142354027120419681 : Int) * 641162281679 * 641162281679 := rfl
  have hBridge6 : (q11EdgeS002G030082P08LogY * q11EdgeS002G030082P08LogY) = N3.frac (8355142354027120419681) (411089071447821339059041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082P08LogY ^ 2) = (q11EdgeS002G030082P08LogY * q11EdgeS002G030082P08LogY) := pow_two q11EdgeS002G030082P08LogY
  have hBridge8 : (q11EdgeS002G030082P08LogY ^ 2) = N3.frac (8355142354027120419681) (411089071447821339059041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G030082P08LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G030082P08LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (411089071447821339059041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8355142354027120419681 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 411089071447821339059041 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G030082P08LogY ^ 2) * q11EdgeS002G030082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G030082P08LogY ^ 2) * q11EdgeS002G030082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G030082P08LogY ^ 2) * q11EdgeS002G030082P08LogH6)) = q11EdgeS002G030082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G030082P08LogY ^ 2) 5 0 q11EdgeS002G030082P08LogH6 q11EdgeS002G030082P08LogH5 q11EdgeS002G030082P08LogH6_exact hBridge32
theorem q11EdgeS002G030082P08LogH4_exact : hsum (q11EdgeS002G030082P08LogY ^ 2) 4 2 = q11EdgeS002G030082P08LogH4 := by
  have hBridge1 : q11EdgeS002G030082P08LogY = N3.frac (91406467791) (641162281679) := rfl
  have hInt2 : (641162281679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (641162281679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (411089071447821339059041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (91406467791 : Int) * (91406467791 : Int) * (411089071447821339059041 : Int) = (8355142354027120419681 : Int) * 641162281679 * 641162281679 := rfl
  have hBridge6 : (q11EdgeS002G030082P08LogY * q11EdgeS002G030082P08LogY) = N3.frac (8355142354027120419681) (411089071447821339059041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082P08LogY ^ 2) = (q11EdgeS002G030082P08LogY * q11EdgeS002G030082P08LogY) := pow_two q11EdgeS002G030082P08LogY
  have hBridge8 : (q11EdgeS002G030082P08LogY ^ 2) = N3.frac (8355142354027120419681) (411089071447821339059041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G030082P08LogH4 = N3.frac (4597176067112278813426580) (40697818073334312566845059) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G030082P08LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (411089071447821339059041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4521979785926034729649451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8355142354027120419681 : Int) * (1 : Int) * (4521979785926034729649451 : Int) = (8355142354027120419681 : Int) * 411089071447821339059041 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G030082P08LogY ^ 2) * q11EdgeS002G030082P08LogH5) = N3.frac (8355142354027120419681) (4521979785926034729649451) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4521979785926034729649451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (40697818073334312566845059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4521979785926034729649451 + (8355142354027120419681 : Int) * 9) * (40697818073334312566845059 : Int) = (4597176067112278813426580 : Int) * 9 * 4521979785926034729649451 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G030082P08LogY ^ 2) * q11EdgeS002G030082P08LogH5)) = N3.frac (4597176067112278813426580) (40697818073334312566845059) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (40697818073334312566845059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (40697818073334312566845059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4597176067112278813426580 : Int) * 40697818073334312566845059 = (4597176067112278813426580 : Int) * 40697818073334312566845059 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G030082P08LogY ^ 2) * q11EdgeS002G030082P08LogH5)) = q11EdgeS002G030082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G030082P08LogY ^ 2) 4 1 q11EdgeS002G030082P08LogH5 q11EdgeS002G030082P08LogH4 q11EdgeS002G030082P08LogH5_exact hBridge32
theorem q11EdgeS002G030082P08LogH3_exact : hsum (q11EdgeS002G030082P08LogY ^ 2) 3 3 = q11EdgeS002G030082P08LogH3 := by
  have hBridge1 : q11EdgeS002G030082P08LogY = N3.frac (91406467791) (641162281679) := rfl
  have hInt2 : (641162281679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (641162281679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (411089071447821339059041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (91406467791 : Int) * (91406467791 : Int) * (411089071447821339059041 : Int) = (8355142354027120419681 : Int) * 641162281679 * 641162281679 := rfl
  have hBridge6 : (q11EdgeS002G030082P08LogY * q11EdgeS002G030082P08LogY) = N3.frac (8355142354027120419681) (411089071447821339059041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082P08LogY ^ 2) = (q11EdgeS002G030082P08LogY * q11EdgeS002G030082P08LogY) := pow_two q11EdgeS002G030082P08LogY
  have hBridge8 : (q11EdgeS002G030082P08LogY ^ 2) = N3.frac (8355142354027120419681) (411089071447821339059041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G030082P08LogH3 = N3.frac (1888810962776679020403600705066751734444895975031) (13012555299115060742596489823681001147356855655437) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G030082P08LogH4 = N3.frac (4597176067112278813426580) (40697818073334312566845059) := rfl
  have hInt19 : (411089071447821339059041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (40697818073334312566845059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1858936471302151534656641403383000163908122236491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8355142354027120419681 : Int) * (4597176067112278813426580 : Int) * (1858936471302151534656641403383000163908122236491 : Int) = (4267784496361069392422757383393081505253391220 : Int) * 411089071447821339059041 * 40697818073334312566845059 := rfl
  have hBridge23 : ((q11EdgeS002G030082P08LogY ^ 2) * q11EdgeS002G030082P08LogH4) = N3.frac (4267784496361069392422757383393081505253391220) (1858936471302151534656641403383000163908122236491) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1858936471302151534656641403383000163908122236491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (13012555299115060742596489823681001147356855655437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1858936471302151534656641403383000163908122236491 + (4267784496361069392422757383393081505253391220 : Int) * 7) * (13012555299115060742596489823681001147356855655437 : Int) = (1888810962776679020403600705066751734444895975031 : Int) * 7 * 1858936471302151534656641403383000163908122236491 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G030082P08LogY ^ 2) * q11EdgeS002G030082P08LogH4)) = N3.frac (1888810962776679020403600705066751734444895975031) (13012555299115060742596489823681001147356855655437) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (13012555299115060742596489823681001147356855655437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13012555299115060742596489823681001147356855655437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1888810962776679020403600705066751734444895975031 : Int) * 13012555299115060742596489823681001147356855655437 = (1888810962776679020403600705066751734444895975031 : Int) * 13012555299115060742596489823681001147356855655437 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G030082P08LogY ^ 2) * q11EdgeS002G030082P08LogH4)) = q11EdgeS002G030082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G030082P08LogY ^ 2) 3 2 q11EdgeS002G030082P08LogH4 q11EdgeS002G030082P08LogH3 q11EdgeS002G030082P08LogH4_exact hBridge32
theorem q11EdgeS002G030082P08LogH2_exact : hsum (q11EdgeS002G030082P08LogY ^ 2) 2 4 = q11EdgeS002G030082P08LogH2 := by
  have hBridge1 : q11EdgeS002G030082P08LogY = N3.frac (91406467791) (641162281679) := rfl
  have hInt2 : (641162281679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (641162281679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (411089071447821339059041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (91406467791 : Int) * (91406467791 : Int) * (411089071447821339059041 : Int) = (8355142354027120419681 : Int) * 641162281679 * 641162281679 := rfl
  have hBridge6 : (q11EdgeS002G030082P08LogY * q11EdgeS002G030082P08LogY) = N3.frac (8355142354027120419681) (411089071447821339059041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082P08LogY ^ 2) = (q11EdgeS002G030082P08LogY * q11EdgeS002G030082P08LogY) := pow_two q11EdgeS002G030082P08LogY
  have hBridge8 : (q11EdgeS002G030082P08LogY ^ 2) = N3.frac (8355142354027120419681) (411089071447821339059041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G030082P08LogH2 = N3.frac (5428225697445868249776317081854524539995145439475841902242542226980581472) (26746596375383186907060437118544616364306015476122629141078080424478279585) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G030082P08LogH3 = N3.frac (1888810962776679020403600705066751734444895975031) (13012555299115060742596489823681001147356855655437) := rfl
  have hInt19 : (411089071447821339059041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (13012555299115060742596489823681001147356855655437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5349319275076637381412087423708923272861203095224525828215616084895655917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8355142354027120419681 : Int) * (1888810962776679020403600705066751734444895975031 : Int) * (5349319275076637381412087423708923272861203095224525828215616084895655917 : Int) = (15781284473846173672845931629120253426788468850263214805385228416985111 : Int) * 411089071447821339059041 * 13012555299115060742596489823681001147356855655437 := rfl
  have hBridge23 : ((q11EdgeS002G030082P08LogY ^ 2) * q11EdgeS002G030082P08LogH3) = N3.frac (15781284473846173672845931629120253426788468850263214805385228416985111) (5349319275076637381412087423708923272861203095224525828215616084895655917) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5349319275076637381412087423708923272861203095224525828215616084895655917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (26746596375383186907060437118544616364306015476122629141078080424478279585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5349319275076637381412087423708923272861203095224525828215616084895655917 + (15781284473846173672845931629120253426788468850263214805385228416985111 : Int) * 5) * (26746596375383186907060437118544616364306015476122629141078080424478279585 : Int) = (5428225697445868249776317081854524539995145439475841902242542226980581472 : Int) * 5 * 5349319275076637381412087423708923272861203095224525828215616084895655917 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G030082P08LogY ^ 2) * q11EdgeS002G030082P08LogH3)) = N3.frac (5428225697445868249776317081854524539995145439475841902242542226980581472) (26746596375383186907060437118544616364306015476122629141078080424478279585) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (26746596375383186907060437118544616364306015476122629141078080424478279585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (26746596375383186907060437118544616364306015476122629141078080424478279585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5428225697445868249776317081854524539995145439475841902242542226980581472 : Int) * 26746596375383186907060437118544616364306015476122629141078080424478279585 = (5428225697445868249776317081854524539995145439475841902242542226980581472 : Int) * 26746596375383186907060437118544616364306015476122629141078080424478279585 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G030082P08LogY ^ 2) * q11EdgeS002G030082P08LogH3)) = q11EdgeS002G030082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G030082P08LogY ^ 2) 2 3 q11EdgeS002G030082P08LogH3 q11EdgeS002G030082P08LogH2 q11EdgeS002G030082P08LogH3_exact hBridge32
theorem q11EdgeS002G030082P08LogH1_exact : hsum (q11EdgeS002G030082P08LogY ^ 2) 1 5 = q11EdgeS002G030082P08LogH1 := by
  have hBridge1 : q11EdgeS002G030082P08LogY = N3.frac (91406467791) (641162281679) := rfl
  have hInt2 : (641162281679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (641162281679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (411089071447821339059041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (91406467791 : Int) * (91406467791 : Int) * (411089071447821339059041 : Int) = (8355142354027120419681 : Int) * 641162281679 * 641162281679 := rfl
  have hBridge6 : (q11EdgeS002G030082P08LogY * q11EdgeS002G030082P08LogY) = N3.frac (8355142354027120419681) (411089071447821339059041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082P08LogY ^ 2) = (q11EdgeS002G030082P08LogY * q11EdgeS002G030082P08LogY) := pow_two q11EdgeS002G030082P08LogY
  have hBridge8 : (q11EdgeS002G030082P08LogY ^ 2) = N3.frac (8355142354027120419681) (411089071447821339059041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G030082P08LogH1 = N3.frac (11131294263641783316323773267582844824298505252864902442874033220520809323371366849969560578229281) (32985700405037814536215888893967486367356993683635095940160797370137470921901574064538059259933955) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G030082P08LogH2 = N3.frac (5428225697445868249776317081854524539995145439475841902242542226980581472) (26746596375383186907060437118544616364306015476122629141078080424478279585) := rfl
  have hInt19 : (411089071447821339059041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (26746596375383186907060437118544616364306015476122629141078080424478279585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10995233468345938178738629631322495455785664561211698646720265790045823640633858021512686419977985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8355142354027120419681 : Int) * (5428225697445868249776317081854524539995145439475841902242542226980581472 : Int) * (10995233468345938178738629631322495455785664561211698646720265790045823640633858021512686419977985 : Int) = (45353598431948379195047878753449789504280230551067932051255810158328560912502942818958052750432 : Int) * 411089071447821339059041 * 26746596375383186907060437118544616364306015476122629141078080424478279585 := rfl
  have hBridge23 : ((q11EdgeS002G030082P08LogY ^ 2) * q11EdgeS002G030082P08LogH2) = N3.frac (45353598431948379195047878753449789504280230551067932051255810158328560912502942818958052750432) (10995233468345938178738629631322495455785664561211698646720265790045823640633858021512686419977985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10995233468345938178738629631322495455785664561211698646720265790045823640633858021512686419977985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (32985700405037814536215888893967486367356993683635095940160797370137470921901574064538059259933955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10995233468345938178738629631322495455785664561211698646720265790045823640633858021512686419977985 + (45353598431948379195047878753449789504280230551067932051255810158328560912502942818958052750432 : Int) * 3) * (32985700405037814536215888893967486367356993683635095940160797370137470921901574064538059259933955 : Int) = (11131294263641783316323773267582844824298505252864902442874033220520809323371366849969560578229281 : Int) * 3 * 10995233468345938178738629631322495455785664561211698646720265790045823640633858021512686419977985 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G030082P08LogY ^ 2) * q11EdgeS002G030082P08LogH2)) = N3.frac (11131294263641783316323773267582844824298505252864902442874033220520809323371366849969560578229281) (32985700405037814536215888893967486367356993683635095940160797370137470921901574064538059259933955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (32985700405037814536215888893967486367356993683635095940160797370137470921901574064538059259933955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (32985700405037814536215888893967486367356993683635095940160797370137470921901574064538059259933955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11131294263641783316323773267582844824298505252864902442874033220520809323371366849969560578229281 : Int) * 32985700405037814536215888893967486367356993683635095940160797370137470921901574064538059259933955 = (11131294263641783316323773267582844824298505252864902442874033220520809323371366849969560578229281 : Int) * 32985700405037814536215888893967486367356993683635095940160797370137470921901574064538059259933955 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G030082P08LogY ^ 2) * q11EdgeS002G030082P08LogH2)) = q11EdgeS002G030082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G030082P08LogY ^ 2) 1 4 q11EdgeS002G030082P08LogH2 q11EdgeS002G030082P08LogH1 q11EdgeS002G030082P08LogH2_exact hBridge32
theorem q11EdgeS002G030082P08LogH0_exact : hsum (q11EdgeS002G030082P08LogY ^ 2) 0 6 = q11EdgeS002G030082P08LogH0 := by
  have hBridge1 : q11EdgeS002G030082P08LogY = N3.frac (91406467791) (641162281679) := rfl
  have hInt2 : (641162281679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (641162281679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (411089071447821339059041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (91406467791 : Int) * (91406467791 : Int) * (411089071447821339059041 : Int) = (8355142354027120419681 : Int) * 641162281679 * 641162281679 := rfl
  have hBridge6 : (q11EdgeS002G030082P08LogY * q11EdgeS002G030082P08LogY) = N3.frac (8355142354027120419681) (411089071447821339059041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082P08LogY ^ 2) = (q11EdgeS002G030082P08LogY * q11EdgeS002G030082P08LogY) := pow_two q11EdgeS002G030082P08LogY
  have hBridge8 : (q11EdgeS002G030082P08LogY ^ 2) = N3.frac (8355142354027120419681) (411089071447821339059041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G030082P08LogH0 = N3.frac (4551021499573437338063333606781357602423607595827460852827040892176750072801507321695918139369005337448731180521356172172) (4520020316854339807582556936572004146855474107480402886023903032300275972193235371826152856599431343631723112143835212385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G030082P08LogH1 = N3.frac (11131294263641783316323773267582844824298505252864902442874033220520809323371366849969560578229281) (32985700405037814536215888893967486367356993683635095940160797370137470921901574064538059259933955) := rfl
  have hInt19 : (411089071447821339059041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32985700405037814536215888893967486367356993683635095940160797370137470921901574064538059259933955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4520020316854339807582556936572004146855474107480402886023903032300275972193235371826152856599431343631723112143835212385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8355142354027120419681 : Int) * (11131294263641783316323773267582844824298505252864902442874033220520809323371366849969560578229281 : Int) * (4520020316854339807582556936572004146855474107480402886023903032300275972193235371826152856599431343631723112143835212385 : Int) = (31001182719097530480776670209353455568133488347057966803137859876474100608271949869765282769573993817008068377520959787 : Int) * 411089071447821339059041 * 32985700405037814536215888893967486367356993683635095940160797370137470921901574064538059259933955 := rfl
  have hBridge23 : ((q11EdgeS002G030082P08LogY ^ 2) * q11EdgeS002G030082P08LogH1) = N3.frac (31001182719097530480776670209353455568133488347057966803137859876474100608271949869765282769573993817008068377520959787) (4520020316854339807582556936572004146855474107480402886023903032300275972193235371826152856599431343631723112143835212385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4520020316854339807582556936572004146855474107480402886023903032300275972193235371826152856599431343631723112143835212385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4520020316854339807582556936572004146855474107480402886023903032300275972193235371826152856599431343631723112143835212385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4520020316854339807582556936572004146855474107480402886023903032300275972193235371826152856599431343631723112143835212385 + (31001182719097530480776670209353455568133488347057966803137859876474100608271949869765282769573993817008068377520959787 : Int) * 1) * (4520020316854339807582556936572004146855474107480402886023903032300275972193235371826152856599431343631723112143835212385 : Int) = (4551021499573437338063333606781357602423607595827460852827040892176750072801507321695918139369005337448731180521356172172 : Int) * 1 * 4520020316854339807582556936572004146855474107480402886023903032300275972193235371826152856599431343631723112143835212385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G030082P08LogY ^ 2) * q11EdgeS002G030082P08LogH1)) = N3.frac (4551021499573437338063333606781357602423607595827460852827040892176750072801507321695918139369005337448731180521356172172) (4520020316854339807582556936572004146855474107480402886023903032300275972193235371826152856599431343631723112143835212385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4520020316854339807582556936572004146855474107480402886023903032300275972193235371826152856599431343631723112143835212385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4520020316854339807582556936572004146855474107480402886023903032300275972193235371826152856599431343631723112143835212385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4551021499573437338063333606781357602423607595827460852827040892176750072801507321695918139369005337448731180521356172172 : Int) * 4520020316854339807582556936572004146855474107480402886023903032300275972193235371826152856599431343631723112143835212385 = (4551021499573437338063333606781357602423607595827460852827040892176750072801507321695918139369005337448731180521356172172 : Int) * 4520020316854339807582556936572004146855474107480402886023903032300275972193235371826152856599431343631723112143835212385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G030082P08LogY ^ 2) * q11EdgeS002G030082P08LogH1)) = q11EdgeS002G030082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G030082P08LogY ^ 2) 0 5 q11EdgeS002G030082P08LogH1 q11EdgeS002G030082P08LogH0 q11EdgeS002G030082P08LogH1_exact hBridge32
theorem q11EdgeS002G030082P08LogP0_exact : (q11EdgeS002G030082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G030082P08LogP0 := by
  have hBridge1 : q11EdgeS002G030082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G030082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G030082P08LogP1_exact : (q11EdgeS002G030082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G030082P08LogP1 := by
  have hBridge1 : q11EdgeS002G030082P08LogP1 = N3.frac (8355142354027120419681) (411089071447821339059041) := rfl
  have hBridge2 : q11EdgeS002G030082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G030082P08LogY = N3.frac (91406467791) (641162281679) := rfl
  have hInt4 : (641162281679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (641162281679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (411089071447821339059041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (91406467791 : Int) * (91406467791 : Int) * (411089071447821339059041 : Int) = (8355142354027120419681 : Int) * 641162281679 * 641162281679 := rfl
  have hBridge8 : (q11EdgeS002G030082P08LogY * q11EdgeS002G030082P08LogY) = N3.frac (8355142354027120419681) (411089071447821339059041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G030082P08LogY ^ 2) = (q11EdgeS002G030082P08LogY * q11EdgeS002G030082P08LogY) := pow_two q11EdgeS002G030082P08LogY
  have hBridge10 : (q11EdgeS002G030082P08LogY ^ 2) = N3.frac (8355142354027120419681) (411089071447821339059041) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (411089071447821339059041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (411089071447821339059041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (8355142354027120419681 : Int) * (411089071447821339059041 : Int) = (8355142354027120419681 : Int) * 1 * 411089071447821339059041 := rfl
  have hBridge15 : (q11EdgeS002G030082P08LogP0 * (q11EdgeS002G030082P08LogY ^ 2)) = N3.frac (8355142354027120419681) (411089071447821339059041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (411089071447821339059041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (411089071447821339059041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8355142354027120419681 : Int) * 411089071447821339059041 = (8355142354027120419681 : Int) * 411089071447821339059041 := rfl
  have hBridge19 : (q11EdgeS002G030082P08LogP0 * (q11EdgeS002G030082P08LogY ^ 2)) = q11EdgeS002G030082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G030082P08LogY ^ 2) 0 q11EdgeS002G030082P08LogP0 q11EdgeS002G030082P08LogP1 q11EdgeS002G030082P08LogP0_exact hBridge19
theorem q11EdgeS002G030082P08LogP2_exact : (q11EdgeS002G030082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G030082P08LogP2 := by
  have hBridge1 : q11EdgeS002G030082P08LogP2 = N3.frac (69808403756057851250270692055311673572141761) (168994224663831957696058309398454560355283839681) := rfl
  have hBridge2 : q11EdgeS002G030082P08LogP1 = N3.frac (8355142354027120419681) (411089071447821339059041) := rfl
  have hBridge3 : q11EdgeS002G030082P08LogY = N3.frac (91406467791) (641162281679) := rfl
  have hInt4 : (641162281679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (641162281679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (411089071447821339059041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (91406467791 : Int) * (91406467791 : Int) * (411089071447821339059041 : Int) = (8355142354027120419681 : Int) * 641162281679 * 641162281679 := rfl
  have hBridge8 : (q11EdgeS002G030082P08LogY * q11EdgeS002G030082P08LogY) = N3.frac (8355142354027120419681) (411089071447821339059041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G030082P08LogY ^ 2) = (q11EdgeS002G030082P08LogY * q11EdgeS002G030082P08LogY) := pow_two q11EdgeS002G030082P08LogY
  have hBridge10 : (q11EdgeS002G030082P08LogY ^ 2) = N3.frac (8355142354027120419681) (411089071447821339059041) := hBridge9.trans hBridge8
  have hInt11 : (411089071447821339059041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (411089071447821339059041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (168994224663831957696058309398454560355283839681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8355142354027120419681 : Int) * (8355142354027120419681 : Int) * (168994224663831957696058309398454560355283839681 : Int) = (69808403756057851250270692055311673572141761 : Int) * 411089071447821339059041 * 411089071447821339059041 := rfl
  have hBridge15 : (q11EdgeS002G030082P08LogP1 * (q11EdgeS002G030082P08LogY ^ 2)) = N3.frac (69808403756057851250270692055311673572141761) (168994224663831957696058309398454560355283839681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (168994224663831957696058309398454560355283839681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (168994224663831957696058309398454560355283839681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (69808403756057851250270692055311673572141761 : Int) * 168994224663831957696058309398454560355283839681 = (69808403756057851250270692055311673572141761 : Int) * 168994224663831957696058309398454560355283839681 := rfl
  have hBridge19 : (q11EdgeS002G030082P08LogP1 * (q11EdgeS002G030082P08LogY ^ 2)) = q11EdgeS002G030082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G030082P08LogY ^ 2) 1 q11EdgeS002G030082P08LogP1 q11EdgeS002G030082P08LogP2 q11EdgeS002G030082P08LogP1_exact hBridge19
theorem q11EdgeS002G030082P08LogP3_exact : (q11EdgeS002G030082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G030082P08LogP3 := by
  have hBridge1 : q11EdgeS002G030082P08LogP3 = N3.frac (583259150889264870262493498828248286266618466875780354988346398241) (69471678897099186771585550957258743803392247989928906859943066037605921) := rfl
  have hBridge2 : q11EdgeS002G030082P08LogP2 = N3.frac (69808403756057851250270692055311673572141761) (168994224663831957696058309398454560355283839681) := rfl
  have hBridge3 : q11EdgeS002G030082P08LogY = N3.frac (91406467791) (641162281679) := rfl
  have hInt4 : (641162281679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (641162281679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (411089071447821339059041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (91406467791 : Int) * (91406467791 : Int) * (411089071447821339059041 : Int) = (8355142354027120419681 : Int) * 641162281679 * 641162281679 := rfl
  have hBridge8 : (q11EdgeS002G030082P08LogY * q11EdgeS002G030082P08LogY) = N3.frac (8355142354027120419681) (411089071447821339059041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G030082P08LogY ^ 2) = (q11EdgeS002G030082P08LogY * q11EdgeS002G030082P08LogY) := pow_two q11EdgeS002G030082P08LogY
  have hBridge10 : (q11EdgeS002G030082P08LogY ^ 2) = N3.frac (8355142354027120419681) (411089071447821339059041) := hBridge9.trans hBridge8
  have hInt11 : (168994224663831957696058309398454560355283839681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (411089071447821339059041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (69471678897099186771585550957258743803392247989928906859943066037605921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (69808403756057851250270692055311673572141761 : Int) * (8355142354027120419681 : Int) * (69471678897099186771585550957258743803392247989928906859943066037605921 : Int) = (583259150889264870262493498828248286266618466875780354988346398241 : Int) * 168994224663831957696058309398454560355283839681 * 411089071447821339059041 := rfl
  have hBridge15 : (q11EdgeS002G030082P08LogP2 * (q11EdgeS002G030082P08LogY ^ 2)) = N3.frac (583259150889264870262493498828248286266618466875780354988346398241) (69471678897099186771585550957258743803392247989928906859943066037605921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (69471678897099186771585550957258743803392247989928906859943066037605921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (69471678897099186771585550957258743803392247989928906859943066037605921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (583259150889264870262493498828248286266618466875780354988346398241 : Int) * 69471678897099186771585550957258743803392247989928906859943066037605921 = (583259150889264870262493498828248286266618466875780354988346398241 : Int) * 69471678897099186771585550957258743803392247989928906859943066037605921 := rfl
  have hBridge19 : (q11EdgeS002G030082P08LogP2 * (q11EdgeS002G030082P08LogY ^ 2)) = q11EdgeS002G030082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G030082P08LogY ^ 2) 2 q11EdgeS002G030082P08LogP2 q11EdgeS002G030082P08LogP3 q11EdgeS002G030082P08LogP2_exact hBridge19
theorem q11EdgeS002G030082P08LogP4_exact : (q11EdgeS002G030082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G030082P08LogP4 := by
  have hBridge1 : q11EdgeS002G030082P08LogP4 = N3.frac (4873213234968791914409375097348635468535896664213998222246664128488389315498500680181121) (28559047969729709555165271769668819365677050808342074407065625428690451014633397458474510181761) := rfl
  have hBridge2 : q11EdgeS002G030082P08LogP3 = N3.frac (583259150889264870262493498828248286266618466875780354988346398241) (69471678897099186771585550957258743803392247989928906859943066037605921) := rfl
  have hBridge3 : q11EdgeS002G030082P08LogY = N3.frac (91406467791) (641162281679) := rfl
  have hInt4 : (641162281679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (641162281679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (411089071447821339059041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (91406467791 : Int) * (91406467791 : Int) * (411089071447821339059041 : Int) = (8355142354027120419681 : Int) * 641162281679 * 641162281679 := rfl
  have hBridge8 : (q11EdgeS002G030082P08LogY * q11EdgeS002G030082P08LogY) = N3.frac (8355142354027120419681) (411089071447821339059041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G030082P08LogY ^ 2) = (q11EdgeS002G030082P08LogY * q11EdgeS002G030082P08LogY) := pow_two q11EdgeS002G030082P08LogY
  have hBridge10 : (q11EdgeS002G030082P08LogY ^ 2) = N3.frac (8355142354027120419681) (411089071447821339059041) := hBridge9.trans hBridge8
  have hInt11 : (69471678897099186771585550957258743803392247989928906859943066037605921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (411089071447821339059041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (28559047969729709555165271769668819365677050808342074407065625428690451014633397458474510181761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (583259150889264870262493498828248286266618466875780354988346398241 : Int) * (8355142354027120419681 : Int) * (28559047969729709555165271769668819365677050808342074407065625428690451014633397458474510181761 : Int) = (4873213234968791914409375097348635468535896664213998222246664128488389315498500680181121 : Int) * 69471678897099186771585550957258743803392247989928906859943066037605921 * 411089071447821339059041 := rfl
  have hBridge15 : (q11EdgeS002G030082P08LogP3 * (q11EdgeS002G030082P08LogY ^ 2)) = N3.frac (4873213234968791914409375097348635468535896664213998222246664128488389315498500680181121) (28559047969729709555165271769668819365677050808342074407065625428690451014633397458474510181761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (28559047969729709555165271769668819365677050808342074407065625428690451014633397458474510181761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (28559047969729709555165271769668819365677050808342074407065625428690451014633397458474510181761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4873213234968791914409375097348635468535896664213998222246664128488389315498500680181121 : Int) * 28559047969729709555165271769668819365677050808342074407065625428690451014633397458474510181761 = (4873213234968791914409375097348635468535896664213998222246664128488389315498500680181121 : Int) * 28559047969729709555165271769668819365677050808342074407065625428690451014633397458474510181761 := rfl
  have hBridge19 : (q11EdgeS002G030082P08LogP3 * (q11EdgeS002G030082P08LogY ^ 2)) = q11EdgeS002G030082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G030082P08LogY ^ 2) 3 q11EdgeS002G030082P08LogP3 q11EdgeS002G030082P08LogP4 q11EdgeS002G030082P08LogP3_exact hBridge19
theorem q11EdgeS002G030082P08LogP5_exact : (q11EdgeS002G030082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G030082P08LogP5 := by
  have hBridge1 : q11EdgeS002G030082P08LogP5 = N3.frac (40716390299693270780421870072186798991151949812821068254520940060928157009029444882851128114471609960613042401) (11740312511309973526188459575511699082741491188260786716945202681299418109592819147600397030128393100342137953620351201) := rfl
  have hBridge2 : q11EdgeS002G030082P08LogP4 = N3.frac (4873213234968791914409375097348635468535896664213998222246664128488389315498500680181121) (28559047969729709555165271769668819365677050808342074407065625428690451014633397458474510181761) := rfl
  have hBridge3 : q11EdgeS002G030082P08LogY = N3.frac (91406467791) (641162281679) := rfl
  have hInt4 : (641162281679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (641162281679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (411089071447821339059041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (91406467791 : Int) * (91406467791 : Int) * (411089071447821339059041 : Int) = (8355142354027120419681 : Int) * 641162281679 * 641162281679 := rfl
  have hBridge8 : (q11EdgeS002G030082P08LogY * q11EdgeS002G030082P08LogY) = N3.frac (8355142354027120419681) (411089071447821339059041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G030082P08LogY ^ 2) = (q11EdgeS002G030082P08LogY * q11EdgeS002G030082P08LogY) := pow_two q11EdgeS002G030082P08LogY
  have hBridge10 : (q11EdgeS002G030082P08LogY ^ 2) = N3.frac (8355142354027120419681) (411089071447821339059041) := hBridge9.trans hBridge8
  have hInt11 : (28559047969729709555165271769668819365677050808342074407065625428690451014633397458474510181761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (411089071447821339059041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11740312511309973526188459575511699082741491188260786716945202681299418109592819147600397030128393100342137953620351201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4873213234968791914409375097348635468535896664213998222246664128488389315498500680181121 : Int) * (8355142354027120419681 : Int) * (11740312511309973526188459575511699082741491188260786716945202681299418109592819147600397030128393100342137953620351201 : Int) = (40716390299693270780421870072186798991151949812821068254520940060928157009029444882851128114471609960613042401 : Int) * 28559047969729709555165271769668819365677050808342074407065625428690451014633397458474510181761 * 411089071447821339059041 := rfl
  have hBridge15 : (q11EdgeS002G030082P08LogP4 * (q11EdgeS002G030082P08LogY ^ 2)) = N3.frac (40716390299693270780421870072186798991151949812821068254520940060928157009029444882851128114471609960613042401) (11740312511309973526188459575511699082741491188260786716945202681299418109592819147600397030128393100342137953620351201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11740312511309973526188459575511699082741491188260786716945202681299418109592819147600397030128393100342137953620351201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11740312511309973526188459575511699082741491188260786716945202681299418109592819147600397030128393100342137953620351201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (40716390299693270780421870072186798991151949812821068254520940060928157009029444882851128114471609960613042401 : Int) * 11740312511309973526188459575511699082741491188260786716945202681299418109592819147600397030128393100342137953620351201 = (40716390299693270780421870072186798991151949812821068254520940060928157009029444882851128114471609960613042401 : Int) * 11740312511309973526188459575511699082741491188260786716945202681299418109592819147600397030128393100342137953620351201 := rfl
  have hBridge19 : (q11EdgeS002G030082P08LogP4 * (q11EdgeS002G030082P08LogY ^ 2)) = q11EdgeS002G030082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G030082P08LogY ^ 2) 4 q11EdgeS002G030082P08LogP4 q11EdgeS002G030082P08LogP5 q11EdgeS002G030082P08LogP4_exact hBridge19
theorem q11EdgeS002G030082P08LogP6_exact : (q11EdgeS002G030082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G030082P08LogP6 := by
  have hBridge1 : q11EdgeS002G030082P08LogP6 = N3.frac (340191237096066245499116479497149577165246686884851707881437915048577539197358892702292769037611289186795070641084517543957367894081) (4826314168781656479701852797350678405968465280932965517525930298184006626434145600923363054418358200599654654677019295463110010401777294258241) := rfl
  have hBridge2 : q11EdgeS002G030082P08LogP5 = N3.frac (40716390299693270780421870072186798991151949812821068254520940060928157009029444882851128114471609960613042401) (11740312511309973526188459575511699082741491188260786716945202681299418109592819147600397030128393100342137953620351201) := rfl
  have hBridge3 : q11EdgeS002G030082P08LogY = N3.frac (91406467791) (641162281679) := rfl
  have hInt4 : (641162281679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (641162281679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (411089071447821339059041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (91406467791 : Int) * (91406467791 : Int) * (411089071447821339059041 : Int) = (8355142354027120419681 : Int) * 641162281679 * 641162281679 := rfl
  have hBridge8 : (q11EdgeS002G030082P08LogY * q11EdgeS002G030082P08LogY) = N3.frac (8355142354027120419681) (411089071447821339059041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G030082P08LogY ^ 2) = (q11EdgeS002G030082P08LogY * q11EdgeS002G030082P08LogY) := pow_two q11EdgeS002G030082P08LogY
  have hBridge10 : (q11EdgeS002G030082P08LogY ^ 2) = N3.frac (8355142354027120419681) (411089071447821339059041) := hBridge9.trans hBridge8
  have hInt11 : (11740312511309973526188459575511699082741491188260786716945202681299418109592819147600397030128393100342137953620351201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (411089071447821339059041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4826314168781656479701852797350678405968465280932965517525930298184006626434145600923363054418358200599654654677019295463110010401777294258241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (40716390299693270780421870072186798991151949812821068254520940060928157009029444882851128114471609960613042401 : Int) * (8355142354027120419681 : Int) * (4826314168781656479701852797350678405968465280932965517525930298184006626434145600923363054418358200599654654677019295463110010401777294258241 : Int) = (340191237096066245499116479497149577165246686884851707881437915048577539197358892702292769037611289186795070641084517543957367894081 : Int) * 11740312511309973526188459575511699082741491188260786716945202681299418109592819147600397030128393100342137953620351201 * 411089071447821339059041 := rfl
  have hBridge15 : (q11EdgeS002G030082P08LogP5 * (q11EdgeS002G030082P08LogY ^ 2)) = N3.frac (340191237096066245499116479497149577165246686884851707881437915048577539197358892702292769037611289186795070641084517543957367894081) (4826314168781656479701852797350678405968465280932965517525930298184006626434145600923363054418358200599654654677019295463110010401777294258241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4826314168781656479701852797350678405968465280932965517525930298184006626434145600923363054418358200599654654677019295463110010401777294258241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4826314168781656479701852797350678405968465280932965517525930298184006626434145600923363054418358200599654654677019295463110010401777294258241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (340191237096066245499116479497149577165246686884851707881437915048577539197358892702292769037611289186795070641084517543957367894081 : Int) * 4826314168781656479701852797350678405968465280932965517525930298184006626434145600923363054418358200599654654677019295463110010401777294258241 = (340191237096066245499116479497149577165246686884851707881437915048577539197358892702292769037611289186795070641084517543957367894081 : Int) * 4826314168781656479701852797350678405968465280932965517525930298184006626434145600923363054418358200599654654677019295463110010401777294258241 := rfl
  have hBridge19 : (q11EdgeS002G030082P08LogP5 * (q11EdgeS002G030082P08LogY ^ 2)) = q11EdgeS002G030082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G030082P08LogY ^ 2) 5 q11EdgeS002G030082P08LogP5 q11EdgeS002G030082P08LogP6 q11EdgeS002G030082P08LogP5_exact hBridge19
def q11EdgeS002G030082P08LogPositive : QI := ⟨((157825541449 : Rat) / 549755813888), ((315651082945 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G030082P08LogPositive_exact : logPos q11EdgeS002G030082P08LogArgument q11EdgeS002G030082P08LogK = q11EdgeS002G030082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G030082P08LogArgument q11EdgeS002G030082P08LogK q11EdgeS002G030082P08LogDown q11EdgeS002G030082P08LogUp q11EdgeS002G030082P08LogY q11EdgeS002G030082P08LogH0 q11EdgeS002G030082P08LogP6 q11EdgeS002G030082P08LogPositive
    q11EdgeS002G030082P08LogDown_exact q11EdgeS002G030082P08LogUp_exact q11EdgeS002G030082P08LogY_exact q11EdgeS002G030082P08LogH0_exact q11EdgeS002G030082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G030082P08LogDown = N3.frac (366284374735) (274877906944) := rfl
  have hBridge5 : q11EdgeS002G030082P08LogUp = N3.frac (1465137498941) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G030082P08LogY = N3.frac (91406467791) (641162281679) := rfl
  have hBridge7 : q11EdgeS002G030082P08LogH0 = N3.frac (4551021499573437338063333606781357602423607595827460852827040892176750072801507321695918139369005337448731180521356172172) (4520020316854339807582556936572004146855474107480402886023903032300275972193235371826152856599431343631723112143835212385) := rfl
  have hBridge8 : q11EdgeS002G030082P08LogP6 = N3.frac (340191237096066245499116479497149577165246686884851707881437915048577539197358892702292769037611289186795070641084517543957367894081) (4826314168781656479701852797350678405968465280932965517525930298184006626434145600923363054418358200599654654677019295463110010401777294258241) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (366284374735 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 366284374734 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G030082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (641162281679 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 641162281678 rfl
  have hInt15 : (0 : Int) * 641162281679 ≤ (91406467791 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 91406467791 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS002G030082P08LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (641162281679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4520020316854339807582556936572004146855474107480402886023903032300275972193235371826152856599431343631723112143835212385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2898066539589765050922830030613434659471705571803441196181262248322691778192794748889146118461915093216824296868500178006550159394415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (91406467791 : Int) * (4551021499573437338063333606781357602423607595827460852827040892176750072801507321695918139369005337448731180521356172172 : Int) * (2898066539589765050922830030613434659471705571803441196181262248322691778192794748889146118461915093216824296868500178006550159394415 : Int) = (415992800116907920280842881646348022865186471246025746437248304604594009408587884136848616902405635441214532766142749539278968512052 : Int) * 641162281679 * 4520020316854339807582556936572004146855474107480402886023903032300275972193235371826152856599431343631723112143835212385 := rfl
  have hBridge21 : (q11EdgeS002G030082P08LogY * q11EdgeS002G030082P08LogH0) = N3.frac (415992800116907920280842881646348022865186471246025746437248304604594009408587884136848616902405635441214532766142749539278968512052) (2898066539589765050922830030613434659471705571803441196181262248322691778192794748889146118461915093216824296868500178006550159394415) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (2898066539589765050922830030613434659471705571803441196181262248322691778192794748889146118461915093216824296868500178006550159394415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2898066539589765050922830030613434659471705571803441196181262248322691778192794748889146118461915093216824296868500178006550159394415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (415992800116907920280842881646348022865186471246025746437248304604594009408587884136848616902405635441214532766142749539278968512052 : Int) * (2898066539589765050922830030613434659471705571803441196181262248322691778192794748889146118461915093216824296868500178006550159394415 : Int) = (831985600233815840561685763292696045730372942492051492874496609209188018817175768273697233804811270882429065532285499078557937024104 : Int) * 1 * 2898066539589765050922830030613434659471705571803441196181262248322691778192794748889146118461915093216824296868500178006550159394415 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS002G030082P08LogY * q11EdgeS002G030082P08LogH0)) = N3.frac (831985600233815840561685763292696045730372942492051492874496609209188018817175768273697233804811270882429065532285499078557937024104) (2898066539589765050922830030613434659471705571803441196181262248322691778192794748889146118461915093216824296868500178006550159394415) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (641162281679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (4826314168781656479701852797350678405968465280932965517525930298184006626434145600923363054418358200599654654677019295463110010401777294258241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3094450604555733180086814889193149773069295851244873905064754533030774518790572189122924025188965186121595364412150520285836667242588953503428785409066639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (91406467791 : Int) * (340191237096066245499116479497149577165246686884851707881437915048577539197358892702292769037611289186795070641084517543957367894081 : Int) * (3094450604555733180086814889193149773069295851244873905064754533030774518790572189122924025188965186121595364412150520285836667242588953503428785409066639 : Int) = (31095679356402023642017289202113514701464390369309659762275995628653997037009425618059548944888618372630770207071861674190513575087452426045071 : Int) * 641162281679 * 4826314168781656479701852797350678405968465280932965517525930298184006626434145600923363054418358200599654654677019295463110010401777294258241 := rfl
  have hBridge31 : (q11EdgeS002G030082P08LogY * q11EdgeS002G030082P08LogP6) = N3.frac (31095679356402023642017289202113514701464390369309659762275995628653997037009425618059548944888618372630770207071861674190513575087452426045071) (3094450604555733180086814889193149773069295851244873905064754533030774518790572189122924025188965186121595364412150520285836667242588953503428785409066639) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (641162281679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (641162281679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (411089071447821339059041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (91406467791 : Int) * (91406467791 : Int) * (411089071447821339059041 : Int) = (8355142354027120419681 : Int) * 641162281679 * 641162281679 := rfl
  have hBridge36 : (q11EdgeS002G030082P08LogY * q11EdgeS002G030082P08LogY) = N3.frac (8355142354027120419681) (411089071447821339059041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS002G030082P08LogY ^ 2) = (q11EdgeS002G030082P08LogY * q11EdgeS002G030082P08LogY) := pow_two q11EdgeS002G030082P08LogY
  have hBridge38 : (q11EdgeS002G030082P08LogY ^ 2) = N3.frac (8355142354027120419681) (411089071447821339059041) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (411089071447821339059041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (411089071447821339059041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 411089071447821339059041 - (8355142354027120419681 : Int) * 1) * (411089071447821339059041 : Int) = (402733929093794218639360 : Int) * 1 * 411089071447821339059041 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS002G030082P08LogY ^ 2)) = N3.frac (402733929093794218639360) (411089071447821339059041) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (3094450604555733180086814889193149773069295851244873905064754533030774518790572189122924025188965186121595364412150520285836667242588953503428785409066639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (411089071447821339059041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3031557725361667568287616339052696167844521615106083090316664500102404056395795498153020918844611900972072855145435445176797243904723268818123164682813440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (402733929093794218639360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (31095679356402023642017289202113514701464390369309659762275995628653997037009425618059548944888618372630770207071861674190513575087452426045071 : Int) * 411089071447821339059041 * (3031557725361667568287616339052696167844521615106083090316664500102404056395795498153020918844611900972072855145435445176797243904723268818123164682813440 : Int) = (31095679356402023642017289202113514701464390369309659762275995628653997037009425618059548944888618372630770207071861674190513575087452426045071 : Int) * 3094450604555733180086814889193149773069295851244873905064754533030774518790572189122924025188965186121595364412150520285836667242588953503428785409066639 * (402733929093794218639360 : Int) := rfl
  have hBridge49 : ((q11EdgeS002G030082P08LogY * q11EdgeS002G030082P08LogP6) / ((1 : Rat) - (q11EdgeS002G030082P08LogY ^ 2))) = N3.frac (31095679356402023642017289202113514701464390369309659762275995628653997037009425618059548944888618372630770207071861674190513575087452426045071) (3031557725361667568287616339052696167844521615106083090316664500102404056395795498153020918844611900972072855145435445176797243904723268818123164682813440) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (3031557725361667568287616339052696167844521615106083090316664500102404056395795498153020918844611900972072855145435445176797243904723268818123164682813440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (1515778862680833784143808169526348083922260807553041545158332250051202028197897749076510459422305950486036427572717722588398621952361634409061582341406720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (31095679356402023642017289202113514701464390369309659762275995628653997037009425618059548944888618372630770207071861674190513575087452426045071 : Int) * (1515778862680833784143808169526348083922260807553041545158332250051202028197897749076510459422305950486036427572717722588398621952361634409061582341406720 : Int) = (31095679356402023642017289202113514701464390369309659762275995628653997037009425618059548944888618372630770207071861674190513575087452426045071 : Int) * 1 * 3031557725361667568287616339052696167844521615106083090316664500102404056395795498153020918844611900972072855145435445176797243904723268818123164682813440 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS002G030082P08LogY * q11EdgeS002G030082P08LogP6) / ((1 : Rat) - (q11EdgeS002G030082P08LogY ^ 2)))) = N3.frac (31095679356402023642017289202113514701464390369309659762275995628653997037009425618059548944888618372630770207071861674190513575087452426045071) (1515778862680833784143808169526348083922260807553041545158332250051202028197897749076510459422305950486036427572717722588398621952361634409061582341406720) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge60 : (q11EdgeS002G030082P08LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS002G030082P08LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge61 : (q11EdgeS002G030082P08LogK : Rat) = N3.frac (0) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS002G030082P08LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1465137498941 : Int) * 274877906944 - (366284374735 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge70 : (q11EdgeS002G030082P08LogUp - q11EdgeS002G030082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1465137498940 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (366284374735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 274877906944 * (1465137498940 : Int) = (1 : Int) * 1099511627776 * (366284374735 : Int) := rfl
  have hBridge76 : ((q11EdgeS002G030082P08LogUp - q11EdgeS002G030082P08LogDown) / q11EdgeS002G030082P08LogDown) = N3.frac (1) (1465137498940) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (2898066539589765050922830030613434659471705571803441196181262248322691778192794748889146118461915093216824296868500178006550159394415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (1515778862680833784143808169526348083922260807553041545158332250051202028197897749076510459422305950486036427572717722588398621952361634409061582341406720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (116714972426424201379073229053528802462014082181584198977191583253942556171238126678891305375517558187424804923099264639306693890331845849497741840288317440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((831985600233815840561685763292696045730372942492051492874496609209188018817175768273697233804811270882429065532285499078557937024104 : Int) * 1515778862680833784143808169526348083922260807553041545158332250051202028197897749076510459422305950486036427572717722588398621952361634409061582341406720 - (31095679356402023642017289202113514701464390369309659762275995628653997037009425618059548944888618372630770207071861674190513575087452426045071 : Int) * 2898066539589765050922830030613434659471705571803441196181262248322691778192794748889146118461915093216824296868500178006550159394415) * (116714972426424201379073229053528802462014082181584198977191583253942556171238126678891305375517558187424804923099264639306693890331845849497741840288317440 : Int) = (33506882970767973832054540339686663556542030378477808119886527080865538117256909282587511446546755075535621967413786062764950362026039513353454607834842877 : Int) * 2898066539589765050922830030613434659471705571803441196181262248322691778192794748889146118461915093216824296868500178006550159394415 * 1515778862680833784143808169526348083922260807553041545158332250051202028197897749076510459422305950486036427572717722588398621952361634409061582341406720 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS002G030082P08LogY * q11EdgeS002G030082P08LogH0)) - ((2 : Rat) * ((q11EdgeS002G030082P08LogY * q11EdgeS002G030082P08LogP6) / ((1 : Rat) - (q11EdgeS002G030082P08LogY ^ 2))))) = N3.frac (33506882970767973832054540339686663556542030378477808119886527080865538117256909282587511446546755075535621967413786062764950362026039513353454607834842877) (116714972426424201379073229053528802462014082181584198977191583253942556171238126678891305375517558187424804923099264639306693890331845849497741840288317440) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS002G030082P08LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (116714972426424201379073229053528802462014082181584198977191583253942556171238126678891305375517558187424804923099264639306693890331845849497741840288317440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (116714972426424201379073229053528802462014082181584198977191583253942556171238126678891305375517558187424804923099264639306693890331845849497741840288317440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((33506882970767973832054540339686663556542030378477808119886527080865538117256909282587511446546755075535621967413786062764950362026039513353454607834842877 : Int) * 1 + (0 : Int) * 116714972426424201379073229053528802462014082181584198977191583253942556171238126678891305375517558187424804923099264639306693890331845849497741840288317440) * (116714972426424201379073229053528802462014082181584198977191583253942556171238126678891305375517558187424804923099264639306693890331845849497741840288317440 : Int) = (33506882970767973832054540339686663556542030378477808119886527080865538117256909282587511446546755075535621967413786062764950362026039513353454607834842877 : Int) * 116714972426424201379073229053528802462014082181584198977191583253942556171238126678891305375517558187424804923099264639306693890331845849497741840288317440 * 1 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS002G030082P08LogY * q11EdgeS002G030082P08LogH0)) - ((2 : Rat) * ((q11EdgeS002G030082P08LogY * q11EdgeS002G030082P08LogP6) / ((1 : Rat) - (q11EdgeS002G030082P08LogY ^ 2))))) + ((q11EdgeS002G030082P08LogK : Rat) * L2.lo)) = N3.frac (33506882970767973832054540339686663556542030378477808119886527080865538117256909282587511446546755075535621967413786062764950362026039513353454607834842877) (116714972426424201379073229053528802462014082181584198977191583253942556171238126678891305375517558187424804923099264639306693890331845849497741840288317440) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (2898066539589765050922830030613434659471705571803441196181262248322691778192794748889146118461915093216824296868500178006550159394415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1515778862680833784143808169526348083922260807553041545158332250051202028197897749076510459422305950486036427572717722588398621952361634409061582341406720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (116714972426424201379073229053528802462014082181584198977191583253942556171238126678891305375517558187424804923099264639306693890331845849497741840288317440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((831985600233815840561685763292696045730372942492051492874496609209188018817175768273697233804811270882429065532285499078557937024104 : Int) * 1515778862680833784143808169526348083922260807553041545158332250051202028197897749076510459422305950486036427572717722588398621952361634409061582341406720 + (31095679356402023642017289202113514701464390369309659762275995628653997037009425618059548944888618372630770207071861674190513575087452426045071 : Int) * 2898066539589765050922830030613434659471705571803441196181262248322691778192794748889146118461915093216824296868500178006550159394415) * (116714972426424201379073229053528802462014082181584198977191583253942556171238126678891305375517558187424804923099264639306693890331845849497741840288317440 : Int) = (33506882975556708452940451980557326093667511642503324236760214684256041444069624826286962991727925613048469196798924674654017059851378603916922281445783811 : Int) * 2898066539589765050922830030613434659471705571803441196181262248322691778192794748889146118461915093216824296868500178006550159394415 * 1515778862680833784143808169526348083922260807553041545158332250051202028197897749076510459422305950486036427572717722588398621952361634409061582341406720 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS002G030082P08LogY * q11EdgeS002G030082P08LogH0)) + ((2 : Rat) * ((q11EdgeS002G030082P08LogY * q11EdgeS002G030082P08LogP6) / ((1 : Rat) - (q11EdgeS002G030082P08LogY ^ 2))))) = N3.frac (33506882975556708452940451980557326093667511642503324236760214684256041444069624826286962991727925613048469196798924674654017059851378603916922281445783811) (116714972426424201379073229053528802462014082181584198977191583253942556171238126678891305375517558187424804923099264639306693890331845849497741840288317440) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (116714972426424201379073229053528802462014082181584198977191583253942556171238126678891305375517558187424804923099264639306693890331845849497741840288317440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1465137498940 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (116714972426424201379073229053528802462014082181584198977191583253942556171238126678891305375517558187424804923099264639306693890331845849497741840288317440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((33506882975556708452940451980557326093667511642503324236760214684256041444069624826286962991727925613048469196798924674654017059851378603916922281445783811 : Int) * 1465137498940 + (1 : Int) * 116714972426424201379073229053528802462014082181584198977191583253942556171238126678891305375517558187424804923099264639306693890331845849497741840288317440) * (116714972426424201379073229053528802462014082181584198977191583253942556171238126678891305375517558187424804923099264639306693890331845849497741840288317440 : Int) = (33506882975636369899399139533517565003115520478859573017996929946194330349314715335355930284075569868460688506539053006122998842104871796930570918822115587 : Int) * 116714972426424201379073229053528802462014082181584198977191583253942556171238126678891305375517558187424804923099264639306693890331845849497741840288317440 * 1465137498940 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS002G030082P08LogY * q11EdgeS002G030082P08LogH0)) + ((2 : Rat) * ((q11EdgeS002G030082P08LogY * q11EdgeS002G030082P08LogP6) / ((1 : Rat) - (q11EdgeS002G030082P08LogY ^ 2))))) + ((q11EdgeS002G030082P08LogUp - q11EdgeS002G030082P08LogDown) / q11EdgeS002G030082P08LogDown)) = N3.frac (33506882975636369899399139533517565003115520478859573017996929946194330349314715335355930284075569868460688506539053006122998842104871796930570918822115587) (116714972426424201379073229053528802462014082181584198977191583253942556171238126678891305375517558187424804923099264639306693890331845849497741840288317440) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS002G030082P08LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (116714972426424201379073229053528802462014082181584198977191583253942556171238126678891305375517558187424804923099264639306693890331845849497741840288317440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (116714972426424201379073229053528802462014082181584198977191583253942556171238126678891305375517558187424804923099264639306693890331845849497741840288317440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((33506882975636369899399139533517565003115520478859573017996929946194330349314715335355930284075569868460688506539053006122998842104871796930570918822115587 : Int) * 1 + (0 : Int) * 116714972426424201379073229053528802462014082181584198977191583253942556171238126678891305375517558187424804923099264639306693890331845849497741840288317440) * (116714972426424201379073229053528802462014082181584198977191583253942556171238126678891305375517558187424804923099264639306693890331845849497741840288317440 : Int) = (33506882975636369899399139533517565003115520478859573017996929946194330349314715335355930284075569868460688506539053006122998842104871796930570918822115587 : Int) * 116714972426424201379073229053528802462014082181584198977191583253942556171238126678891305375517558187424804923099264639306693890331845849497741840288317440 * 1 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS002G030082P08LogY * q11EdgeS002G030082P08LogH0)) + ((2 : Rat) * ((q11EdgeS002G030082P08LogY * q11EdgeS002G030082P08LogP6) / ((1 : Rat) - (q11EdgeS002G030082P08LogY ^ 2))))) + ((q11EdgeS002G030082P08LogUp - q11EdgeS002G030082P08LogDown) / q11EdgeS002G030082P08LogDown)) + ((q11EdgeS002G030082P08LogK : Rat) * L2.hi)) = N3.frac (33506882975636369899399139533517565003115520478859573017996929946194330349314715335355930284075569868460688506539053006122998842104871796930570918822115587) (116714972426424201379073229053528802462014082181584198977191583253942556171238126678891305375517558187424804923099264639306693890331845849497741840288317440) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (116714972426424201379073229053528802462014082181584198977191583253942556171238126678891305375517558187424804923099264639306693890331845849497741840288317440 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (315651082898 : Int) * 116714972426424201379073229053528802462014082181584198977191583253942556171238126678891305375517558187424804923099264639306693890331845849497741840288317440 ≤ (33506882970767973832054540339686663556542030378477808119886527080865538117256909282587511446546755075535621967413786062764950362026039513353454607834842877 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 78019737672370348912377315484111684457557482672598290175883014949811273663614223942729308119595824541031045069075373407643607656582823000765050185089810432 rfl
  have hInt114 : (33506882970767973832054540339686663556542030378477808119886527080865538117256909282587511446546755075535621967413786062764950362026039513353454607834842877 : Int) * 1099511627776 < ((315651082898 : Int)+1) * 116714972426424201379073229053528802462014082181584198977191583253942556171238126678891305375517558187424804923099264639306693890331845849497741840288317440 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 38695234754053852466695913569417118004456599508985908801308568304131282507623902736161997255921733646393759854023891231663086233749022848732691655198507007 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS002G030082P08LogY * q11EdgeS002G030082P08LogH0)) - ((2 : Rat) * ((q11EdgeS002G030082P08LogY * q11EdgeS002G030082P08LogP6) / ((1 : Rat) - (q11EdgeS002G030082P08LogY ^ 2))))) + ((q11EdgeS002G030082P08LogK : Rat) * L2.lo))) = N3.frac (315651082898) 1099511627776 := root129_rdn_cert (315651082898 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (116714972426424201379073229053528802462014082181584198977191583253942556171238126678891305375517558187424804923099264639306693890331845849497741840288317440 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((315651082945 : Int)-1) * 116714972426424201379073229053528802462014082181584198977191583253942556171238126678891305375517558187424804923099264639306693890331845849497741840288317440 < (33506882975636369899399139533517565003115520478859573017996929946194330349314715335355930284075569868460688506539053006122998842104871796930570918822115587 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 61989090721194263006320565833237969085085664468832978241865045778436352993369943930778091118856426746223066668641075921735281618492301041565376522750001151 rfl
  have hInt118 : (33506882975636369899399139533517565003115520478859573017996929946194330349314715335355930284075569868460688506539053006122998842104871796930570918822115587 : Int) * 1099511627776 ≤ (315651082945 : Int) * 116714972426424201379073229053528802462014082181584198977191583253942556171238126678891305375517558187424804923099264639306693890331845849497741840288317440 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 54725881705229938372752663220290833376928417712751220735326537475506203177868182748113214256661131441201738254458188717571412271839544807932365317538316288 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS002G030082P08LogY * q11EdgeS002G030082P08LogH0)) + ((2 : Rat) * ((q11EdgeS002G030082P08LogY * q11EdgeS002G030082P08LogP6) / ((1 : Rat) - (q11EdgeS002G030082P08LogY ^ 2))))) + ((q11EdgeS002G030082P08LogUp - q11EdgeS002G030082P08LogDown) / q11EdgeS002G030082P08LogDown)) + ((q11EdgeS002G030082P08LogK : Rat) * L2.hi))) = N3.frac (315651082945) 1099511627776 := root129_rup_cert (315651082945 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS002G030082P08LogPositive.lo = N3.frac (157825541449) (549755813888) := rfl
  have hBridge121 : q11EdgeS002G030082P08LogPositive.hi = N3.frac (315651082945) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (315651082898 : Int) * 549755813888 = (157825541449 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS002G030082P08LogY * q11EdgeS002G030082P08LogH0)) - ((2 : Rat) * ((q11EdgeS002G030082P08LogY * q11EdgeS002G030082P08LogP6) / ((1 : Rat) - (q11EdgeS002G030082P08LogY ^ 2))))) + ((q11EdgeS002G030082P08LogK : Rat) * L2.lo))) = q11EdgeS002G030082P08LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (315651082945 : Int) * 1099511627776 = (315651082945 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS002G030082P08LogY * q11EdgeS002G030082P08LogH0)) + ((2 : Rat) * ((q11EdgeS002G030082P08LogY * q11EdgeS002G030082P08LogP6) / ((1 : Rat) - (q11EdgeS002G030082P08LogY ^ 2))))) + ((q11EdgeS002G030082P08LogUp - q11EdgeS002G030082P08LogDown) / q11EdgeS002G030082P08LogDown)) + ((q11EdgeS002G030082P08LogK : Rat) * L2.hi))) = q11EdgeS002G030082P08LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS002G030082P08LogValue : QI := ⟨((157825541449 : Rat) / 549755813888), ((315651082945 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G030082P08LogValue_exact : logI q11EdgeS002G030082P08LogArgument = q11EdgeS002G030082P08LogValue := by
  refine q11LogI082_exact q11EdgeS002G030082P08LogArgument q11EdgeS002G030082P08LogK q11EdgeS002G030082P08LogPositive q11EdgeS002G030082P08LogValue q11EdgeS002G030082P08LogK_exact q11EdgeS002G030082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G030082P08LogArgument = N3.frac (132015564683988286121084880687249286550561) (99071007685206487618886951142414025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (99071007685206487618886951142414025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 99071007685206487618886951142414024999999 rfl
  have hInt7 : (0 : Int) * 99071007685206487618886951142414025000000 < (132015564683988286121084880687249286550561 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 132015564683988286121084880687249286550560 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G030082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G030082P08LogPositive.lo = N3.frac (157825541449) (549755813888) := rfl
  have hBridge10 : q11EdgeS002G030082P08LogPositive.hi = N3.frac (315651082945) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G030082P08LogValue.lo = N3.frac (157825541449) (549755813888) := rfl
  have hBridge12 : q11EdgeS002G030082P08LogValue.hi = N3.frac (315651082945) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (157825541449 : Int) * 549755813888 = (157825541449 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS002G030082P08LogPositive.lo = q11EdgeS002G030082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (315651082945 : Int) * 1099511627776 = (315651082945 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G030082P08LogPositive.hi = q11EdgeS002G030082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G030082P08AtanMagnitude : Rat := ((51173840989132575833 : Rat) / 8685228612500000000)
def q11EdgeS002G030082P08AtanReduced : Rat := ((8685228612500000000 : Rat) / 51173840989132575833)
def q11EdgeS002G030082P08AtanRatio : Rat := ((-16432926539132575833 : Rat) / 213380592569030303332)
def q11EdgeS002G030082P08AtanDown : Rat := ((-42337950211 : Rat) / 549755813888)
def q11EdgeS002G030082P08AtanUp : Rat := ((-84675900421 : Rat) / 1099511627776)
def q11EdgeS002G030082P08AtanIndex : Nat := 1
theorem q11EdgeS002G030082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G030082P08AtanArgument = q11EdgeS002G030082P08AtanMagnitude := by
  have hBridge1 : q11EdgeS002G030082P08AtanArgument = N3.frac (51173840989132575833) (8685228612500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (8685228612500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8685228612499999999 rfl
  have hInt5 : (0 : Int) * 8685228612500000000 ≤ (51173840989132575833 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 51173840989132575833 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G030082P08AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G030082P08AtanMagnitude = N3.frac (51173840989132575833) (8685228612500000000) := rfl
  have hInt8 : (8685228612500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (8685228612500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (51173840989132575833 : Int) * 8685228612500000000 = (51173840989132575833 : Int) * 8685228612500000000 := rfl
  have hBridge11 : q11EdgeS002G030082P08AtanArgument = q11EdgeS002G030082P08AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G030082P08AtanReduced_exact : q11AtanPArg082 q11EdgeS002G030082P08AtanMagnitude = q11EdgeS002G030082P08AtanReduced := by
  have hBridge1 : q11EdgeS002G030082P08AtanMagnitude = N3.frac (51173840989132575833) (8685228612500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (8685228612500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8685228612499999999 rfl
  have hInt5 : (1 : Int) * 8685228612500000000 < (51173840989132575833 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42488612376632575832 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G030082P08AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (8685228612500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (51173840989132575833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (51173840989132575833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 8685228612500000000 * (51173840989132575833 : Int) = (8685228612500000000 : Int) * 1 * (51173840989132575833 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G030082P08AtanMagnitude) = N3.frac (8685228612500000000) (51173840989132575833) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G030082P08AtanReduced = N3.frac (8685228612500000000) (51173840989132575833) := rfl
  have hInt14 : (51173840989132575833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (51173840989132575833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (8685228612500000000 : Int) * 51173840989132575833 = (8685228612500000000 : Int) * 51173840989132575833 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G030082P08AtanMagnitude) = q11EdgeS002G030082P08AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G030082P08AtanIndex_exact : atIdx q11EdgeS002G030082P08AtanReduced = q11EdgeS002G030082P08AtanIndex := by
  have hBridge1 : q11EdgeS002G030082P08AtanReduced = N3.frac (8685228612500000000) (51173840989132575833) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (51173840989132575833 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51173840989132575832 rfl
  have hInt12 : (1 : Int) * 51173840989132575833 ≤ (8685228612500000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18307987910867424167 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS002G030082P08AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (51173840989132575833 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51173840989132575832 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (8685228612500000000 : Int) * 8 < (3 : Int) * 51173840989132575833 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 84039694067397727498 rfl
  have hBridge25 : q11EdgeS002G030082P08AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS002G030082P08AtanIndex]
theorem q11EdgeS002G030082P08AtanRatio_exact : (q11EdgeS002G030082P08AtanReduced - (q11EdgeS002G030082P08AtanIndex : Rat) / 4) / (1 + q11EdgeS002G030082P08AtanReduced * ((q11EdgeS002G030082P08AtanIndex : Rat) / 4)) = q11EdgeS002G030082P08AtanRatio := by
  have hBridge1 : q11EdgeS002G030082P08AtanReduced = N3.frac (8685228612500000000) (51173840989132575833) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS002G030082P08AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS002G030082P08AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS002G030082P08AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G030082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (51173840989132575833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (204695363956530303332 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((8685228612500000000 : Int) * 4 - (1 : Int) * 51173840989132575833) * (204695363956530303332 : Int) = (-16432926539132575833 : Int) * 51173840989132575833 * 4 := rfl
  have hBridge16 : (q11EdgeS002G030082P08AtanReduced - ((q11EdgeS002G030082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (-16432926539132575833) (204695363956530303332) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (51173840989132575833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (51173840989132575833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8685228612500000000 : Int) * (1 : Int) * (51173840989132575833 : Int) = (2171307153125000000 : Int) * 51173840989132575833 * 4 := rfl
  have hBridge22 : (q11EdgeS002G030082P08AtanReduced * ((q11EdgeS002G030082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (2171307153125000000) (51173840989132575833) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (51173840989132575833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (51173840989132575833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 51173840989132575833 + (2171307153125000000 : Int) * 1) * (51173840989132575833 : Int) = (53345148142257575833 : Int) * 1 * 51173840989132575833 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G030082P08AtanReduced * ((q11EdgeS002G030082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (53345148142257575833) (51173840989132575833) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (204695363956530303332 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (51173840989132575833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (213380592569030303332 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (53345148142257575833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-16432926539132575833 : Int) * 51173840989132575833 * (213380592569030303332 : Int) = (-16432926539132575833 : Int) * 204695363956530303332 * (53345148142257575833 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G030082P08AtanReduced - ((q11EdgeS002G030082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G030082P08AtanReduced * ((q11EdgeS002G030082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-16432926539132575833) (213380592569030303332) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G030082P08AtanRatio = N3.frac (-16432926539132575833) (213380592569030303332) := rfl
  have hInt35 : (213380592569030303332 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (213380592569030303332 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-16432926539132575833 : Int) * 213380592569030303332 = (-16432926539132575833 : Int) * 213380592569030303332 := rfl
  have hBridge38 : ((q11EdgeS002G030082P08AtanReduced - ((q11EdgeS002G030082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G030082P08AtanReduced * ((q11EdgeS002G030082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G030082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G030082P08AtanDown_exact : rdn q11EdgeS002G030082P08AtanRatio = q11EdgeS002G030082P08AtanDown := by
  have hBridge1 : q11EdgeS002G030082P08AtanRatio = N3.frac (-16432926539132575833) (213380592569030303332) := rfl
  have hInt2 : 0 < (213380592569030303332 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-84675900422 : Int) * 213380592569030303332 ≤ (-16432926539132575833 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 197474508831297668696 rfl
  have hInt4 : (-16432926539132575833 : Int) * 1099511627776 < ((-84675900422 : Int)+1) * 213380592569030303332 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15906083737732634635 rfl
  have hBridge5 : (rdn q11EdgeS002G030082P08AtanRatio) = N3.frac (-84675900422) 1099511627776 := root129_rdn_cert (-84675900422 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G030082P08AtanDown = N3.frac (-42337950211) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-84675900422 : Int) * 549755813888 = (-42337950211 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G030082P08AtanRatio) = q11EdgeS002G030082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G030082P08AtanUp_exact : rup q11EdgeS002G030082P08AtanRatio = q11EdgeS002G030082P08AtanUp := by
  have hBridge1 : q11EdgeS002G030082P08AtanRatio = N3.frac (-16432926539132575833) (213380592569030303332) := rfl
  have hInt2 : 0 < (213380592569030303332 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-84675900421 : Int)-1) * 213380592569030303332 < (-16432926539132575833 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 197474508831297668695 rfl
  have hInt4 : (-16432926539132575833 : Int) * 1099511627776 ≤ (-84675900421 : Int) * 213380592569030303332 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15906083737732634636 rfl
  have hBridge5 : (rup q11EdgeS002G030082P08AtanRatio) = N3.frac (-84675900421) 1099511627776 := root129_rup_cert (-84675900421 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G030082P08AtanUp = N3.frac (-84675900421) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-84675900421 : Int) * 1099511627776 = (-84675900421 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G030082P08AtanRatio) = q11EdgeS002G030082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G030082P08AtanH0 : Rat := ((8720575812855511607042370439129404958523173994057230669361302030660240176025307937594943417460944694334925873232114379277 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS002G030082P08AtanH1 : Rat := ((9602823867078160111187027211546001282475574053804690910310744922658131519678140300799810942064923 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS002G030082P08AtanH2 : Rat := ((19050964578220671479620701975545168131008586522787076802940247087961957117 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS002G030082P08AtanH3 : Rat := ((9001529015805458074023829762960879691611997346799 : Rat) / (693 * 2 ^ 156))
def q11EdgeS002G030082P08AtanH4 : Rat := ((3308413485687608195941295 : Rat) / (99 * 2 ^ 78))
def q11EdgeS002G030082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G030082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G030082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G030082P08AtanP1 : Rat := ((1792502028069114944521 : Rat) / (1 * 2 ^ 78))
def q11EdgeS002G030082P08AtanP2 : Rat := ((3213063520631890140442776852732140907919441 : Rat) / (1 * 2 ^ 156))
def q11EdgeS002G030082P08AtanP3 : Rat := ((5759422877047553625187804352393889338779124159250754734252332761 : Rat) / (1 * 2 ^ 234))
def q11EdgeS002G030082P08AtanP4 : Rat := ((10323777187615396718208011055616900820590665094709905361817494220208567385191345752481 : Rat) / (1 * 2 ^ 312))
def q11EdgeS002G030082P08AtanP5 : Rat := ((18505391546134262388981607895504067666630348085781400625217298475273312165687097721247768430120053313106601 : Rat) / (1 * 2 ^ 390))
def q11EdgeS002G030082P08AtanP6 : Rat := ((33170951876658720002584108964423574126071266072218065016346175510754288208959207539414181720314116885154504022791752970273883121 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS002G030082P08AtanH6_exact : hsum (-q11EdgeS002G030082P08AtanDown ^ 2) 6 0 = q11EdgeS002G030082P08AtanH6 := by
  have hBridge1 : q11EdgeS002G030082P08AtanDown = N3.frac (-42337950211) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-42337950211 : Int) * (-42337950211 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1792502028069114944521 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G030082P08AtanDown * q11EdgeS002G030082P08AtanDown) = N3.frac (1792502028069114944521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082P08AtanDown ^ 2) = (q11EdgeS002G030082P08AtanDown * q11EdgeS002G030082P08AtanDown) := pow_two q11EdgeS002G030082P08AtanDown
  have hBridge8 : (q11EdgeS002G030082P08AtanDown ^ 2) = N3.frac (1792502028069114944521) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G030082P08AtanDown ^ 2)) = N3.frac (-1792502028069114944521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1792502028069114944521) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G030082P08AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G030082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G030082P08AtanH5_exact : hsum (-q11EdgeS002G030082P08AtanDown ^ 2) 5 1 = q11EdgeS002G030082P08AtanH5 := by
  have hBridge1 : q11EdgeS002G030082P08AtanDown = N3.frac (-42337950211) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-42337950211 : Int) * (-42337950211 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1792502028069114944521 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G030082P08AtanDown * q11EdgeS002G030082P08AtanDown) = N3.frac (1792502028069114944521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082P08AtanDown ^ 2) = (q11EdgeS002G030082P08AtanDown * q11EdgeS002G030082P08AtanDown) := pow_two q11EdgeS002G030082P08AtanDown
  have hBridge8 : (q11EdgeS002G030082P08AtanDown ^ 2) = N3.frac (1792502028069114944521) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G030082P08AtanDown ^ 2)) = N3.frac (-1792502028069114944521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1792502028069114944521) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G030082P08AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G030082P08AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1792502028069114944521 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G030082P08AtanDown ^ 2)) * q11EdgeS002G030082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G030082P08AtanDown ^ 2)) * q11EdgeS002G030082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G030082P08AtanDown ^ 2)) * q11EdgeS002G030082P08AtanH6)) = q11EdgeS002G030082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G030082P08AtanDown ^ 2) 5 0 q11EdgeS002G030082P08AtanH6 q11EdgeS002G030082P08AtanH5 q11EdgeS002G030082P08AtanH6_exact hBridge33
private theorem root158SharedFracBridge_6f97e084c25a89ee : q11EdgeS002G030082P08AtanH4 = N3.frac (3308413485687608195941295) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G030082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G030082P08AtanH4_exact : hsum (-q11EdgeS002G030082P08AtanDown ^ 2) 4 2 = q11EdgeS002G030082P08AtanH4 := by
  have hBridge1 : q11EdgeS002G030082P08AtanDown = N3.frac (-42337950211) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-42337950211 : Int) * (-42337950211 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1792502028069114944521 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G030082P08AtanDown * q11EdgeS002G030082P08AtanDown) = N3.frac (1792502028069114944521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082P08AtanDown ^ 2) = (q11EdgeS002G030082P08AtanDown * q11EdgeS002G030082P08AtanDown) := pow_two q11EdgeS002G030082P08AtanDown
  have hBridge8 : (q11EdgeS002G030082P08AtanDown ^ 2) = N3.frac (1792502028069114944521) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G030082P08AtanDown ^ 2)) = N3.frac (-1792502028069114944521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1792502028069114944521) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G030082P08AtanH4 = N3.frac (3308413485687608195941295) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_6f97e084c25a89ee
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G030082P08AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1792502028069114944521 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-1792502028069114944521 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G030082P08AtanDown ^ 2)) * q11EdgeS002G030082P08AtanH5) = N3.frac (-1792502028069114944521) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-1792502028069114944521 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3308413485687608195941295 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G030082P08AtanDown ^ 2)) * q11EdgeS002G030082P08AtanH5)) = N3.frac (3308413485687608195941295) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3308413485687608195941295 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3308413485687608195941295 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G030082P08AtanDown ^ 2)) * q11EdgeS002G030082P08AtanH5)) = q11EdgeS002G030082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G030082P08AtanDown ^ 2) 4 1 q11EdgeS002G030082P08AtanH5 q11EdgeS002G030082P08AtanH4 q11EdgeS002G030082P08AtanH5_exact hBridge33
private theorem root158SharedFracBridge_faf66f468aa058a6 : q11EdgeS002G030082P08AtanH3 = N3.frac (9001529015805458074023829762960879691611997346799) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G030082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G030082P08AtanH3_exact : hsum (-q11EdgeS002G030082P08AtanDown ^ 2) 3 3 = q11EdgeS002G030082P08AtanH3 := by
  have hBridge1 : q11EdgeS002G030082P08AtanDown = N3.frac (-42337950211) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-42337950211 : Int) * (-42337950211 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1792502028069114944521 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G030082P08AtanDown * q11EdgeS002G030082P08AtanDown) = N3.frac (1792502028069114944521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082P08AtanDown ^ 2) = (q11EdgeS002G030082P08AtanDown * q11EdgeS002G030082P08AtanDown) := pow_two q11EdgeS002G030082P08AtanDown
  have hBridge8 : (q11EdgeS002G030082P08AtanDown ^ 2) = N3.frac (1792502028069114944521) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G030082P08AtanDown ^ 2)) = N3.frac (-1792502028069114944521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1792502028069114944521) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G030082P08AtanH3 = N3.frac (9001529015805458074023829762960879691611997346799) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_faf66f468aa058a6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G030082P08AtanH4 = N3.frac (3308413485687608195941295) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_6f97e084c25a89ee
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1792502028069114944521 : Int) * (3308413485687608195941295 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-5930337882786247480210019924445927501297894695 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G030082P08AtanDown ^ 2)) * q11EdgeS002G030082P08AtanH4) = N3.frac (-5930337882786247480210019924445927501297894695) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-5930337882786247480210019924445927501297894695 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9001529015805458074023829762960879691611997346799 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G030082P08AtanDown ^ 2)) * q11EdgeS002G030082P08AtanH4)) = N3.frac (9001529015805458074023829762960879691611997346799) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9001529015805458074023829762960879691611997346799 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9001529015805458074023829762960879691611997346799 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G030082P08AtanDown ^ 2)) * q11EdgeS002G030082P08AtanH4)) = q11EdgeS002G030082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G030082P08AtanDown ^ 2) 3 2 q11EdgeS002G030082P08AtanH4 q11EdgeS002G030082P08AtanH3 q11EdgeS002G030082P08AtanH4_exact hBridge33
private theorem root158SharedFracBridge_35970f646128d3bf : q11EdgeS002G030082P08AtanH2 = N3.frac (19050964578220671479620701975545168131008586522787076802940247087961957117) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G030082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G030082P08AtanH2_exact : hsum (-q11EdgeS002G030082P08AtanDown ^ 2) 2 4 = q11EdgeS002G030082P08AtanH2 := by
  have hBridge1 : q11EdgeS002G030082P08AtanDown = N3.frac (-42337950211) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-42337950211 : Int) * (-42337950211 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1792502028069114944521 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G030082P08AtanDown * q11EdgeS002G030082P08AtanDown) = N3.frac (1792502028069114944521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082P08AtanDown ^ 2) = (q11EdgeS002G030082P08AtanDown * q11EdgeS002G030082P08AtanDown) := pow_two q11EdgeS002G030082P08AtanDown
  have hBridge8 : (q11EdgeS002G030082P08AtanDown ^ 2) = N3.frac (1792502028069114944521) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G030082P08AtanDown ^ 2)) = N3.frac (-1792502028069114944521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1792502028069114944521) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G030082P08AtanH2 = N3.frac (19050964578220671479620701975545168131008586522787076802940247087961957117) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_35970f646128d3bf
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G030082P08AtanH3 = N3.frac (9001529015805458074023829762960879691611997346799) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_faf66f468aa058a6
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1792502028069114944521 : Int) * (9001529015805458074023829762960879691611997346799 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-16135259016554267829688254937349284637177509613846945594054012081938279 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G030082P08AtanDown ^ 2)) * q11EdgeS002G030082P08AtanH3) = N3.frac (-16135259016554267829688254937349284637177509613846945594054012081938279) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-16135259016554267829688254937349284637177509613846945594054012081938279 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19050964578220671479620701975545168131008586522787076802940247087961957117 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G030082P08AtanDown ^ 2)) * q11EdgeS002G030082P08AtanH3)) = N3.frac (19050964578220671479620701975545168131008586522787076802940247087961957117) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19050964578220671479620701975545168131008586522787076802940247087961957117 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19050964578220671479620701975545168131008586522787076802940247087961957117 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G030082P08AtanDown ^ 2)) * q11EdgeS002G030082P08AtanH3)) = q11EdgeS002G030082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G030082P08AtanDown ^ 2) 2 3 q11EdgeS002G030082P08AtanH3 q11EdgeS002G030082P08AtanH2 q11EdgeS002G030082P08AtanH3_exact hBridge33
private theorem root158SharedFracBridge_0caae54a6df025e0 : q11EdgeS002G030082P08AtanH1 = N3.frac (9602823867078160111187027211546001282475574053804690910310744922658131519678140300799810942064923) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G030082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G030082P08AtanH1_exact : hsum (-q11EdgeS002G030082P08AtanDown ^ 2) 1 5 = q11EdgeS002G030082P08AtanH1 := by
  have hBridge1 : q11EdgeS002G030082P08AtanDown = N3.frac (-42337950211) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-42337950211 : Int) * (-42337950211 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1792502028069114944521 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G030082P08AtanDown * q11EdgeS002G030082P08AtanDown) = N3.frac (1792502028069114944521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082P08AtanDown ^ 2) = (q11EdgeS002G030082P08AtanDown * q11EdgeS002G030082P08AtanDown) := pow_two q11EdgeS002G030082P08AtanDown
  have hBridge8 : (q11EdgeS002G030082P08AtanDown ^ 2) = N3.frac (1792502028069114944521) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G030082P08AtanDown ^ 2)) = N3.frac (-1792502028069114944521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1792502028069114944521) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G030082P08AtanH1 = N3.frac (9602823867078160111187027211546001282475574053804690910310744922658131519678140300799810942064923) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_0caae54a6df025e0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G030082P08AtanH2 = N3.frac (19050964578220671479620701975545168131008586522787076802940247087961957117) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_35970f646128d3bf
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1792502028069114944521 : Int) * (19050964578220671479620701975545168131008586522787076802940247087961957117 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-34148892643133424618637126836157672079596740421613579098759206383523883746234055749100036105957 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G030082P08AtanDown ^ 2)) * q11EdgeS002G030082P08AtanH2) = N3.frac (-34148892643133424618637126836157672079596740421613579098759206383523883746234055749100036105957) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-34148892643133424618637126836157672079596740421613579098759206383523883746234055749100036105957 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9602823867078160111187027211546001282475574053804690910310744922658131519678140300799810942064923 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G030082P08AtanDown ^ 2)) * q11EdgeS002G030082P08AtanH2)) = N3.frac (9602823867078160111187027211546001282475574053804690910310744922658131519678140300799810942064923) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9602823867078160111187027211546001282475574053804690910310744922658131519678140300799810942064923 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9602823867078160111187027211546001282475574053804690910310744922658131519678140300799810942064923 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G030082P08AtanDown ^ 2)) * q11EdgeS002G030082P08AtanH2)) = q11EdgeS002G030082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G030082P08AtanDown ^ 2) 1 4 q11EdgeS002G030082P08AtanH2 q11EdgeS002G030082P08AtanH1 q11EdgeS002G030082P08AtanH2_exact hBridge33
private theorem root158SharedFracBridge_a613a50232104421 : q11EdgeS002G030082P08AtanH0 = N3.frac (8720575812855511607042370439129404958523173994057230669361302030660240176025307937594943417460944694334925873232114379277) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G030082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G030082P08AtanH0_exact : hsum (-q11EdgeS002G030082P08AtanDown ^ 2) 0 6 = q11EdgeS002G030082P08AtanH0 := by
  have hBridge1 : q11EdgeS002G030082P08AtanDown = N3.frac (-42337950211) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-42337950211 : Int) * (-42337950211 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1792502028069114944521 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G030082P08AtanDown * q11EdgeS002G030082P08AtanDown) = N3.frac (1792502028069114944521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082P08AtanDown ^ 2) = (q11EdgeS002G030082P08AtanDown * q11EdgeS002G030082P08AtanDown) := pow_two q11EdgeS002G030082P08AtanDown
  have hBridge8 : (q11EdgeS002G030082P08AtanDown ^ 2) = N3.frac (1792502028069114944521) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G030082P08AtanDown ^ 2)) = N3.frac (-1792502028069114944521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1792502028069114944521) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G030082P08AtanH0 = N3.frac (8720575812855511607042370439129404958523173994057230669361302030660240176025307937594943417460944694334925873232114379277) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_a613a50232104421
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G030082P08AtanH1 = N3.frac (9602823867078160111187027211546001282475574053804690910310744922658131519678140300799810942064923) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_0caae54a6df025e0
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1792502028069114944521 : Int) * (9602823867078160111187027211546001282475574053804690910310744922658131519678140300799810942064923 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-17213081256928103072629493478442838891308986561186783722911514665291084021913487592284267222334198170351949898325136883 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G030082P08AtanDown ^ 2)) * q11EdgeS002G030082P08AtanH1) = N3.frac (-17213081256928103072629493478442838891308986561186783722911514665291084021913487592284267222334198170351949898325136883) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-17213081256928103072629493478442838891308986561186783722911514665291084021913487592284267222334198170351949898325136883 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8720575812855511607042370439129404958523173994057230669361302030660240176025307937594943417460944694334925873232114379277 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G030082P08AtanDown ^ 2)) * q11EdgeS002G030082P08AtanH1)) = N3.frac (8720575812855511607042370439129404958523173994057230669361302030660240176025307937594943417460944694334925873232114379277) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8720575812855511607042370439129404958523173994057230669361302030660240176025307937594943417460944694334925873232114379277 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8720575812855511607042370439129404958523173994057230669361302030660240176025307937594943417460944694334925873232114379277 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G030082P08AtanDown ^ 2)) * q11EdgeS002G030082P08AtanH1)) = q11EdgeS002G030082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G030082P08AtanDown ^ 2) 0 5 q11EdgeS002G030082P08AtanH1 q11EdgeS002G030082P08AtanH0 q11EdgeS002G030082P08AtanH1_exact hBridge33
theorem q11EdgeS002G030082P08AtanP0_exact : (q11EdgeS002G030082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G030082P08AtanP0 := by
  have hBridge1 : q11EdgeS002G030082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G030082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_5058740b37c6247e : q11EdgeS002G030082P08AtanP1 = N3.frac (1792502028069114944521) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G030082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G030082P08AtanP1_exact : (q11EdgeS002G030082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G030082P08AtanP1 := by
  have hBridge1 : q11EdgeS002G030082P08AtanP1 = N3.frac (1792502028069114944521) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_5058740b37c6247e
  have hBridge2 : q11EdgeS002G030082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G030082P08AtanDown = N3.frac (-42337950211) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-42337950211 : Int) * (-42337950211 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1792502028069114944521 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G030082P08AtanDown * q11EdgeS002G030082P08AtanDown) = N3.frac (1792502028069114944521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G030082P08AtanDown ^ 2) = (q11EdgeS002G030082P08AtanDown * q11EdgeS002G030082P08AtanDown) := pow_two q11EdgeS002G030082P08AtanDown
  have hBridge10 : (q11EdgeS002G030082P08AtanDown ^ 2) = N3.frac (1792502028069114944521) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1792502028069114944521 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1792502028069114944521 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G030082P08AtanP0 * (q11EdgeS002G030082P08AtanDown ^ 2)) = N3.frac (1792502028069114944521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1792502028069114944521 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (1792502028069114944521 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G030082P08AtanP0 * (q11EdgeS002G030082P08AtanDown ^ 2)) = q11EdgeS002G030082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G030082P08AtanDown ^ 2) 0 q11EdgeS002G030082P08AtanP0 q11EdgeS002G030082P08AtanP1 q11EdgeS002G030082P08AtanP0_exact hBridge19
private theorem root158SharedFracBridge_1d421b05e5bf5c1f : q11EdgeS002G030082P08AtanP2 = N3.frac (3213063520631890140442776852732140907919441) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G030082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G030082P08AtanP2_exact : (q11EdgeS002G030082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G030082P08AtanP2 := by
  have hBridge1 : q11EdgeS002G030082P08AtanP2 = N3.frac (3213063520631890140442776852732140907919441) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_1d421b05e5bf5c1f
  have hBridge2 : q11EdgeS002G030082P08AtanP1 = N3.frac (1792502028069114944521) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_5058740b37c6247e
  have hBridge3 : q11EdgeS002G030082P08AtanDown = N3.frac (-42337950211) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-42337950211 : Int) * (-42337950211 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1792502028069114944521 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G030082P08AtanDown * q11EdgeS002G030082P08AtanDown) = N3.frac (1792502028069114944521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G030082P08AtanDown ^ 2) = (q11EdgeS002G030082P08AtanDown * q11EdgeS002G030082P08AtanDown) := pow_two q11EdgeS002G030082P08AtanDown
  have hBridge10 : (q11EdgeS002G030082P08AtanDown ^ 2) = N3.frac (1792502028069114944521) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1792502028069114944521 : Int) * (1792502028069114944521 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (3213063520631890140442776852732140907919441 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G030082P08AtanP1 * (q11EdgeS002G030082P08AtanDown ^ 2)) = N3.frac (3213063520631890140442776852732140907919441) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3213063520631890140442776852732140907919441 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (3213063520631890140442776852732140907919441 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G030082P08AtanP1 * (q11EdgeS002G030082P08AtanDown ^ 2)) = q11EdgeS002G030082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G030082P08AtanDown ^ 2) 1 q11EdgeS002G030082P08AtanP1 q11EdgeS002G030082P08AtanP2 q11EdgeS002G030082P08AtanP1_exact hBridge19
private theorem root158SharedFracBridge_83fb47a0287c8cdf : q11EdgeS002G030082P08AtanP3 = N3.frac (5759422877047553625187804352393889338779124159250754734252332761) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G030082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G030082P08AtanP3_exact : (q11EdgeS002G030082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G030082P08AtanP3 := by
  have hBridge1 : q11EdgeS002G030082P08AtanP3 = N3.frac (5759422877047553625187804352393889338779124159250754734252332761) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_83fb47a0287c8cdf
  have hBridge2 : q11EdgeS002G030082P08AtanP2 = N3.frac (3213063520631890140442776852732140907919441) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_1d421b05e5bf5c1f
  have hBridge3 : q11EdgeS002G030082P08AtanDown = N3.frac (-42337950211) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-42337950211 : Int) * (-42337950211 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1792502028069114944521 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G030082P08AtanDown * q11EdgeS002G030082P08AtanDown) = N3.frac (1792502028069114944521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G030082P08AtanDown ^ 2) = (q11EdgeS002G030082P08AtanDown * q11EdgeS002G030082P08AtanDown) := pow_two q11EdgeS002G030082P08AtanDown
  have hBridge10 : (q11EdgeS002G030082P08AtanDown ^ 2) = N3.frac (1792502028069114944521) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3213063520631890140442776852732140907919441 : Int) * (1792502028069114944521 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (5759422877047553625187804352393889338779124159250754734252332761 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G030082P08AtanP2 * (q11EdgeS002G030082P08AtanDown ^ 2)) = N3.frac (5759422877047553625187804352393889338779124159250754734252332761) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5759422877047553625187804352393889338779124159250754734252332761 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (5759422877047553625187804352393889338779124159250754734252332761 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G030082P08AtanP2 * (q11EdgeS002G030082P08AtanDown ^ 2)) = q11EdgeS002G030082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G030082P08AtanDown ^ 2) 2 q11EdgeS002G030082P08AtanP2 q11EdgeS002G030082P08AtanP3 q11EdgeS002G030082P08AtanP2_exact hBridge19
private theorem root158SharedFracBridge_8f64fdd3afcb9f55 : q11EdgeS002G030082P08AtanP4 = N3.frac (10323777187615396718208011055616900820590665094709905361817494220208567385191345752481) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G030082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G030082P08AtanP4_exact : (q11EdgeS002G030082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G030082P08AtanP4 := by
  have hBridge1 : q11EdgeS002G030082P08AtanP4 = N3.frac (10323777187615396718208011055616900820590665094709905361817494220208567385191345752481) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_8f64fdd3afcb9f55
  have hBridge2 : q11EdgeS002G030082P08AtanP3 = N3.frac (5759422877047553625187804352393889338779124159250754734252332761) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_83fb47a0287c8cdf
  have hBridge3 : q11EdgeS002G030082P08AtanDown = N3.frac (-42337950211) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-42337950211 : Int) * (-42337950211 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1792502028069114944521 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G030082P08AtanDown * q11EdgeS002G030082P08AtanDown) = N3.frac (1792502028069114944521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G030082P08AtanDown ^ 2) = (q11EdgeS002G030082P08AtanDown * q11EdgeS002G030082P08AtanDown) := pow_two q11EdgeS002G030082P08AtanDown
  have hBridge10 : (q11EdgeS002G030082P08AtanDown ^ 2) = N3.frac (1792502028069114944521) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5759422877047553625187804352393889338779124159250754734252332761 : Int) * (1792502028069114944521 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (10323777187615396718208011055616900820590665094709905361817494220208567385191345752481 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G030082P08AtanP3 * (q11EdgeS002G030082P08AtanDown ^ 2)) = N3.frac (10323777187615396718208011055616900820590665094709905361817494220208567385191345752481) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10323777187615396718208011055616900820590665094709905361817494220208567385191345752481 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (10323777187615396718208011055616900820590665094709905361817494220208567385191345752481 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G030082P08AtanP3 * (q11EdgeS002G030082P08AtanDown ^ 2)) = q11EdgeS002G030082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G030082P08AtanDown ^ 2) 3 q11EdgeS002G030082P08AtanP3 q11EdgeS002G030082P08AtanP4 q11EdgeS002G030082P08AtanP3_exact hBridge19
private theorem root158SharedFracBridge_874d9de79fc73c7a : q11EdgeS002G030082P08AtanP5 = N3.frac (18505391546134262388981607895504067666630348085781400625217298475273312165687097721247768430120053313106601) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G030082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G030082P08AtanP5_exact : (q11EdgeS002G030082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G030082P08AtanP5 := by
  have hBridge1 : q11EdgeS002G030082P08AtanP5 = N3.frac (18505391546134262388981607895504067666630348085781400625217298475273312165687097721247768430120053313106601) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_874d9de79fc73c7a
  have hBridge2 : q11EdgeS002G030082P08AtanP4 = N3.frac (10323777187615396718208011055616900820590665094709905361817494220208567385191345752481) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_8f64fdd3afcb9f55
  have hBridge3 : q11EdgeS002G030082P08AtanDown = N3.frac (-42337950211) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-42337950211 : Int) * (-42337950211 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1792502028069114944521 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G030082P08AtanDown * q11EdgeS002G030082P08AtanDown) = N3.frac (1792502028069114944521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G030082P08AtanDown ^ 2) = (q11EdgeS002G030082P08AtanDown * q11EdgeS002G030082P08AtanDown) := pow_two q11EdgeS002G030082P08AtanDown
  have hBridge10 : (q11EdgeS002G030082P08AtanDown ^ 2) = N3.frac (1792502028069114944521) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10323777187615396718208011055616900820590665094709905361817494220208567385191345752481 : Int) * (1792502028069114944521 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (18505391546134262388981607895504067666630348085781400625217298475273312165687097721247768430120053313106601 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G030082P08AtanP4 * (q11EdgeS002G030082P08AtanDown ^ 2)) = N3.frac (18505391546134262388981607895504067666630348085781400625217298475273312165687097721247768430120053313106601) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (18505391546134262388981607895504067666630348085781400625217298475273312165687097721247768430120053313106601 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (18505391546134262388981607895504067666630348085781400625217298475273312165687097721247768430120053313106601 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G030082P08AtanP4 * (q11EdgeS002G030082P08AtanDown ^ 2)) = q11EdgeS002G030082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G030082P08AtanDown ^ 2) 4 q11EdgeS002G030082P08AtanP4 q11EdgeS002G030082P08AtanP5 q11EdgeS002G030082P08AtanP4_exact hBridge19
private theorem root158SharedFracBridge_90bd209657c11244 : q11EdgeS002G030082P08AtanP6 = N3.frac (33170951876658720002584108964423574126071266072218065016346175510754288208959207539414181720314116885154504022791752970273883121) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G030082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G030082P08AtanP6_exact : (q11EdgeS002G030082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G030082P08AtanP6 := by
  have hBridge1 : q11EdgeS002G030082P08AtanP6 = N3.frac (33170951876658720002584108964423574126071266072218065016346175510754288208959207539414181720314116885154504022791752970273883121) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_90bd209657c11244
  have hBridge2 : q11EdgeS002G030082P08AtanP5 = N3.frac (18505391546134262388981607895504067666630348085781400625217298475273312165687097721247768430120053313106601) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_874d9de79fc73c7a
  have hBridge3 : q11EdgeS002G030082P08AtanDown = N3.frac (-42337950211) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-42337950211 : Int) * (-42337950211 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1792502028069114944521 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G030082P08AtanDown * q11EdgeS002G030082P08AtanDown) = N3.frac (1792502028069114944521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G030082P08AtanDown ^ 2) = (q11EdgeS002G030082P08AtanDown * q11EdgeS002G030082P08AtanDown) := pow_two q11EdgeS002G030082P08AtanDown
  have hBridge10 : (q11EdgeS002G030082P08AtanDown ^ 2) = N3.frac (1792502028069114944521) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (18505391546134262388981607895504067666630348085781400625217298475273312165687097721247768430120053313106601 : Int) * (1792502028069114944521 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (33170951876658720002584108964423574126071266072218065016346175510754288208959207539414181720314116885154504022791752970273883121 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G030082P08AtanP5 * (q11EdgeS002G030082P08AtanDown ^ 2)) = N3.frac (33170951876658720002584108964423574126071266072218065016346175510754288208959207539414181720314116885154504022791752970273883121) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (33170951876658720002584108964423574126071266072218065016346175510754288208959207539414181720314116885154504022791752970273883121 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (33170951876658720002584108964423574126071266072218065016346175510754288208959207539414181720314116885154504022791752970273883121 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G030082P08AtanP5 * (q11EdgeS002G030082P08AtanDown ^ 2)) = q11EdgeS002G030082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G030082P08AtanDown ^ 2) 5 q11EdgeS002G030082P08AtanP5 q11EdgeS002G030082P08AtanP6 q11EdgeS002G030082P08AtanP5_exact hBridge19
def q11EdgeS002G030082P08AtanSeries : QI := ⟨((-1450634506735183712689166345055831590309337714780843788518437778509821464494915439231367982558543620025390706716206413425231744134025635922482123843508901099 : Rat) / (45045 * 2 ^ 507)), ((-1450634506718008555040004898434302037925290828287682844542336246656187890699055114819914949597856578948351794648945041982565444334827447954633032586823199509 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS002G030082P08AtanShifted : QI := ⟨((302600004641801477006752214652930136300437028901195348466283794039698889368789783100770728967156204888943204418163698610846942546039306824830799998825800950367373201345797 : Rat) / (4295825958251953125 * 2 ^ 507)), ((302600004643439427683375427074757077817403026954357192734307359707845031973339447453996528695225841596264985462391239747487004173899264470046149218614324616530085201474299 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS002G030082P08AtanPositive : QI := ⟨((2524716032766289201463715469881468319756990627090067435914103568841058429230847765999202439529858063614510994273674811816261679353900063582578822946743944932235163789266181 : Rat) / (4295825958251953125 * 2 ^ 507)), ((2524716032767927152149338308764030228957962004165055403461643653122730563866786276768193030936336426232765203376302032686718982844951301952807001226658775210341673611981563 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS002G030082P08AtanValue : QI := ⟨((1542261029927 : Rat) / 1099511627776), ((1542261029929 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_ff450c8dd3a48179 : q11EdgeS002G030082P08AtanSeries.lo = N3.frac (-1450634506735183712689166345055831590309337714780843788518437778509821464494915439231367982558543620025390706716206413425231744134025635922482123843508901099) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G030082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_086e7f9314db6f4f : q11EdgeS002G030082P08AtanSeries.hi = N3.frac (-1450634506718008555040004898434302037925290828287682844542336246656187890699055114819914949597856578948351794648945041982565444334827447954633032586823199509) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G030082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G030082P08AtanSeries_exact : atser q11EdgeS002G030082P08AtanRatio = q11EdgeS002G030082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G030082P08AtanRatio q11EdgeS002G030082P08AtanDown q11EdgeS002G030082P08AtanUp q11EdgeS002G030082P08AtanH0 q11EdgeS002G030082P08AtanP6 q11EdgeS002G030082P08AtanSeries
    q11EdgeS002G030082P08AtanDown_exact q11EdgeS002G030082P08AtanUp_exact q11EdgeS002G030082P08AtanH0_exact q11EdgeS002G030082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G030082P08AtanDown = N3.frac (-42337950211) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G030082P08AtanUp = N3.frac (-84675900421) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G030082P08AtanH0 = N3.frac (8720575812855511607042370439129404958523173994057230669361302030660240176025307937594943417460944694334925873232114379277) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_a613a50232104421
  have hBridge7 : q11EdgeS002G030082P08AtanP6 = N3.frac (33170951876658720002584108964423574126071266072218065016346175510754288208959207539414181720314116885154504022791752970273883121) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_90bd209657c11244
  have hInt8 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-42337950211 : Int) * 1 < (0 : Int) * 549755813888 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42337950210 rfl
  have hBridge11 : q11EdgeS002G030082P08AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-42337950211 : Int) * (8720575812855511607042370439129404958523173994057230669361302030660240176025307937594943417460944694334925873232114379277 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (-369211304575927504155892476619278953320010660650085041963961008544226444029861363337837809493823664505776705379276956236086796177447 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G030082P08AtanDown * q11EdgeS002G030082P08AtanH0) = N3.frac (-369211304575927504155892476619278953320010660650085041963961008544226444029861363337837809493823664505776705379276956236086796177447) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS002G030082P08AtanDown) = N3.frac (42337950211) (549755813888) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-42337950211) (549755813888))
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (42337950211 : Int) * (33170951876658720002584108964423574126071266072218065016346175510754288208959207539414181720314116885154504022791752970273883121 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (1404390109005453900508395796675564051664273100003301966996825279914582549245659292933733445781965407964105796359356446476867026610531288531 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS002G030082P08AtanDown) * q11EdgeS002G030082P08AtanP6) = N3.frac (1404390109005453900508395796675564051664273100003301966996825279914582549245659292933733445781965407964105796359356446476867026610531288531) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1404390109005453900508395796675564051664273100003301966996825279914582549245659292933733445781965407964105796359356446476867026610531288531 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (1404390109005453900508395796675564051664273100003301966996825279914582549245659292933733445781965407964105796359356446476867026610531288531 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS002G030082P08AtanDown) * q11EdgeS002G030082P08AtanP6) / (13 : Rat)) = N3.frac (1404390109005453900508395796675564051664273100003301966996825279914582549245659292933733445781965407964105796359356446476867026610531288531) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-369211304575927504155892476619278953320010660650085041963961008544226444029861363337837809493823664505776705379276956236086796177447 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (1404390109005453900508395796675564051664273100003301966996825279914582549245659292933733445781965407964105796359356446476867026610531288531 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (-1450634506735183712689166345055831590309337714780843788518437778509821464494915439231367982558543620025390706716206413425231744134025635922482123843508901099 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS002G030082P08AtanDown * q11EdgeS002G030082P08AtanH0) - (((-q11EdgeS002G030082P08AtanDown) * q11EdgeS002G030082P08AtanP6) / (13 : Rat))) = N3.frac (-1450634506735183712689166345055831590309337714780843788518437778509821464494915439231367982558543620025390706716206413425231744134025635922482123843508901099) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-369211304575927504155892476619278953320010660650085041963961008544226444029861363337837809493823664505776705379276956236086796177447 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (1404390109005453900508395796675564051664273100003301966996825279914582549245659292933733445781965407964105796359356446476867026610531288531 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (-1450634506735173980265710937260301067126466753121965755105854755627190176495725631174301710139643589252611437695929222172062973793851551233987712861679381269 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS002G030082P08AtanDown * q11EdgeS002G030082P08AtanH0) + (((-q11EdgeS002G030082P08AtanDown) * q11EdgeS002G030082P08AtanP6) / (13 : Rat))) = N3.frac (-1450634506735173980265710937260301067126466753121965755105854755627190176495725631174301710139643589252611437695929222172062973793851551233987712861679381269) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-84675900421 : Int) * 549755813888 - (-42337950211 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge44 : (q11EdgeS002G030082P08AtanUp - q11EdgeS002G030082P08AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-1450634506735173980265710937260301067126466753121965755105854755627190176495725631174301710139643589252611437695929222172062973793851551233987712861679381269 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (-1450634506718008555040004898434302037925290828287682844542336246656187890699055114819914949597856578948351794648945041982565444334827447954633032586823199509 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS002G030082P08AtanDown * q11EdgeS002G030082P08AtanH0) + (((-q11EdgeS002G030082P08AtanDown) * q11EdgeS002G030082P08AtanP6) / (13 : Rat))) + (q11EdgeS002G030082P08AtanUp - q11EdgeS002G030082P08AtanDown)) = N3.frac (-1450634506718008555040004898434302037925290828287682844542336246656187890699055114819914949597856578948351794648945041982565444334827447954633032586823199509) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS002G030082P08AtanSeries.lo = N3.frac (-1450634506735183712689166345055831590309337714780843788518437778509821464494915439231367982558543620025390706716206413425231744134025635922482123843508901099) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ff450c8dd3a48179
  have hBridge53 : q11EdgeS002G030082P08AtanSeries.hi = N3.frac (-1450634506718008555040004898434302037925290828287682844542336246656187890699055114819914949597856578948351794648945041982565444334827447954633032586823199509) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_086e7f9314db6f4f
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-1450634506735183712689166345055831590309337714780843788518437778509821464494915439231367982558543620025390706716206413425231744134025635922482123843508901099 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (-1450634506735183712689166345055831590309337714780843788518437778509821464494915439231367982558543620025390706716206413425231744134025635922482123843508901099 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS002G030082P08AtanDown * q11EdgeS002G030082P08AtanH0) - (((-q11EdgeS002G030082P08AtanDown) * q11EdgeS002G030082P08AtanP6) / (13 : Rat))) = q11EdgeS002G030082P08AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-1450634506718008555040004898434302037925290828287682844542336246656187890699055114819914949597856578948351794648945041982565444334827447954633032586823199509 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (-1450634506718008555040004898434302037925290828287682844542336246656187890699055114819914949597856578948351794648945041982565444334827447954633032586823199509 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS002G030082P08AtanDown * q11EdgeS002G030082P08AtanH0) + (((-q11EdgeS002G030082P08AtanDown) * q11EdgeS002G030082P08AtanP6) / (13 : Rat))) + (q11EdgeS002G030082P08AtanUp - q11EdgeS002G030082P08AtanDown)) = q11EdgeS002G030082P08AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_d97234ead45af436 : q11EdgeS002G030082P08AtanShifted.lo = N3.frac (302600004641801477006752214652930136300437028901195348466283794039698889368789783100770728967156204888943204418163698610846942546039306824830799998825800950367373201345797) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G030082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_53e259614a051a7d : q11EdgeS002G030082P08AtanShifted.hi = N3.frac (302600004643439427683375427074757077817403026954357192734307359707845031973339447453996528695225841596264985462391239747487004173899264470046149218614324616530085201474299) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G030082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G030082P08AtanShifted_exact : atanS q11EdgeS002G030082P08AtanReduced = q11EdgeS002G030082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G030082P08AtanReduced q11EdgeS002G030082P08AtanRatio q11EdgeS002G030082P08AtanIndex q11EdgeS002G030082P08AtanSeries q11EdgeS002G030082P08AtanShifted
    q11EdgeS002G030082P08AtanIndex_exact q11EdgeS002G030082P08AtanRatio_exact q11EdgeS002G030082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS002G030082P08AtanSeries.lo = N3.frac (-1450634506735183712689166345055831590309337714780843788518437778509821464494915439231367982558543620025390706716206413425231744134025635922482123843508901099) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ff450c8dd3a48179
  have hBridge9 : q11EdgeS002G030082P08AtanSeries.hi = N3.frac (-1450634506718008555040004898434302037925290828287682844542336246656187890699055114819914949597856578948351794648945041982565444334827447954633032586823199509) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_086e7f9314db6f4f
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (-1450634506735183712689166345055831590309337714780843788518437778509821464494915439231367982558543620025390706716206413425231744134025635922482123843508901099 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (302600004641801477006752214652930136300437028901195348466283794039698889368789783100770728967156204888943204418163698610846942546039306824830799998825800950367373201345797 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS002G030082P08AtanSeries.lo) = N3.frac (302600004641801477006752214652930136300437028901195348466283794039698889368789783100770728967156204888943204418163698610846942546039306824830799998825800950367373201345797) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (-1450634506718008555040004898434302037925290828287682844542336246656187890699055114819914949597856578948351794648945041982565444334827447954633032586823199509 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (302600004643439427683375427074757077817403026954357192734307359707845031973339447453996528695225841596264985462391239747487004173899264470046149218614324616530085201474299 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS002G030082P08AtanSeries.hi) = N3.frac (302600004643439427683375427074757077817403026954357192734307359707845031973339447453996528695225841596264985462391239747487004173899264470046149218614324616530085201474299) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS002G030082P08AtanShifted.lo = N3.frac (302600004641801477006752214652930136300437028901195348466283794039698889368789783100770728967156204888943204418163698610846942546039306824830799998825800950367373201345797) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d97234ead45af436
  have hBridge21 : q11EdgeS002G030082P08AtanShifted.hi = N3.frac (302600004643439427683375427074757077817403026954357192734307359707845031973339447453996528695225841596264985462391239747487004173899264470046149218614324616530085201474299) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_53e259614a051a7d
  have hInt22 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (302600004641801477006752214652930136300437028901195348466283794039698889368789783100770728967156204888943204418163698610846942546039306824830799998825800950367373201345797 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (302600004641801477006752214652930136300437028901195348466283794039698889368789783100770728967156204888943204418163698610846942546039306824830799998825800950367373201345797 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS002G030082P08AtanSeries.lo) = q11EdgeS002G030082P08AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (302600004643439427683375427074757077817403026954357192734307359707845031973339447453996528695225841596264985462391239747487004173899264470046149218614324616530085201474299 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (302600004643439427683375427074757077817403026954357192734307359707845031973339447453996528695225841596264985462391239747487004173899264470046149218614324616530085201474299 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS002G030082P08AtanSeries.hi) = q11EdgeS002G030082P08AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS002G030082P08AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_89ba6219291f9e2c : q11EdgeS002G030082P08AtanPositive.lo = N3.frac (2524716032766289201463715469881468319756990627090067435914103568841058429230847765999202439529858063614510994273674811816261679353900063582578822946743944932235163789266181) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G030082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_eca732832c6fbfd4 : q11EdgeS002G030082P08AtanPositive.hi = N3.frac (2524716032767927152149338308764030228957962004165055403461643653122730563866786276768193030936336426232765203376302032686718982844951301952807001226658775210341673611981563) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G030082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G030082P08AtanPositive_exact : atanP q11EdgeS002G030082P08AtanMagnitude = q11EdgeS002G030082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G030082P08AtanMagnitude q11EdgeS002G030082P08AtanReduced q11EdgeS002G030082P08AtanShifted q11EdgeS002G030082P08AtanPositive
    q11EdgeS002G030082P08AtanReduced_exact q11EdgeS002G030082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G030082P08AtanMagnitude = N3.frac (51173840989132575833) (8685228612500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (8685228612500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8685228612499999999 rfl
  have hInt7 : (1 : Int) * 8685228612500000000 < (51173840989132575833 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42488612376632575832 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G030082P08AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G030082P08AtanShifted.lo = N3.frac (302600004641801477006752214652930136300437028901195348466283794039698889368789783100770728967156204888943204418163698610846942546039306824830799998825800950367373201345797) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d97234ead45af436
  have hBridge24 : q11EdgeS002G030082P08AtanShifted.hi = N3.frac (302600004643439427683375427074757077817403026954357192734307359707845031973339447453996528695225841596264985462391239747487004173899264470046149218614324616530085201474299) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_53e259614a051a7d
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (302600004643439427683375427074757077817403026954357192734307359707845031973339447453996528695225841596264985462391239747487004173899264470046149218614324616530085201474299 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (2524716032766289201463715469881468319756990627090067435914103568841058429230847765999202439529858063614510994273674811816261679353900063582578822946743944932235163789266181 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G030082P08AtanShifted.hi) = N3.frac (2524716032766289201463715469881468319756990627090067435914103568841058429230847765999202439529858063614510994273674811816261679353900063582578822946743944932235163789266181) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (302600004641801477006752214652930136300437028901195348466283794039698889368789783100770728967156204888943204418163698610846942546039306824830799998825800950367373201345797 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (2524716032767927152149338308764030228957962004165055403461643653122730563866786276768193030936336426232765203376302032686718982844951301952807001226658775210341673611981563 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G030082P08AtanShifted.lo) = N3.frac (2524716032767927152149338308764030228957962004165055403461643653122730563866786276768193030936336426232765203376302032686718982844951301952807001226658775210341673611981563) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G030082P08AtanPositive.lo = N3.frac (2524716032766289201463715469881468319756990627090067435914103568841058429230847765999202439529858063614510994273674811816261679353900063582578822946743944932235163789266181) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_89ba6219291f9e2c
  have hBridge46 : q11EdgeS002G030082P08AtanPositive.hi = N3.frac (2524716032767927152149338308764030228957962004165055403461643653122730563866786276768193030936336426232765203376302032686718982844951301952807001226658775210341673611981563) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_eca732832c6fbfd4
  have hInt47 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (2524716032766289201463715469881468319756990627090067435914103568841058429230847765999202439529858063614510994273674811816261679353900063582578822946743944932235163789266181 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (2524716032766289201463715469881468319756990627090067435914103568841058429230847765999202439529858063614510994273674811816261679353900063582578822946743944932235163789266181 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G030082P08AtanShifted.hi) = q11EdgeS002G030082P08AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (2524716032767927152149338308764030228957962004165055403461643653122730563866786276768193030936336426232765203376302032686718982844951301952807001226658775210341673611981563 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (2524716032767927152149338308764030228957962004165055403461643653122730563866786276768193030936336426232765203376302032686718982844951301952807001226658775210341673611981563 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G030082P08AtanShifted.lo) = q11EdgeS002G030082P08AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G030082P08AtanValue_exact : atanI q11EdgeS002G030082P08AtanArgument = q11EdgeS002G030082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G030082P08AtanArgument q11EdgeS002G030082P08AtanMagnitude q11EdgeS002G030082P08AtanPositive q11EdgeS002G030082P08AtanValue
    q11EdgeS002G030082P08AtanMagnitude_exact q11EdgeS002G030082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G030082P08AtanArgument = N3.frac (51173840989132575833) (8685228612500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (8685228612500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8685228612499999999 rfl
  have hInt7 : (0 : Int) * 8685228612500000000 ≤ (51173840989132575833 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 51173840989132575833 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G030082P08AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G030082P08AtanPositive.lo = N3.frac (2524716032766289201463715469881468319756990627090067435914103568841058429230847765999202439529858063614510994273674811816261679353900063582578822946743944932235163789266181) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_89ba6219291f9e2c
  have hBridge10 : q11EdgeS002G030082P08AtanPositive.hi = N3.frac (2524716032767927152149338308764030228957962004165055403461643653122730563866786276768193030936336426232765203376302032686718982844951301952807001226658775210341673611981563) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_eca732832c6fbfd4
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1542261029927 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) ≤ (2524716032766289201463715469881468319756990627090067435914103568841058429230847765999202439529858063614510994273674811816261679353900063582578822946743944932235163789266181 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 748974937101451128374593756821045245762539960695140412717014680887008494536668155159853742244612064927398772494554781899422075104829953460221404002038951962030907857043456 rfl
  have hInt13 : (2524716032766289201463715469881468319756990627090067435914103568841058429230847765999202439529858063614510994273674811816261679353900063582578822946743944932235163789266181 : Int) * 1099511627776 < ((1542261029927 : Int)+1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1050950355045542408426482047544179410140763762010057993560754602265949841145077027026631869435323881836049600143701363103143736920431368928538160515337048037969092142956543 rfl
  have hBridge14 : (rdn q11EdgeS002G030082P08AtanPositive.lo) = N3.frac (1542261029927) 1099511627776 := root129_rdn_cert (1542261029927 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1542261029929 : Int)-1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) < (2524716032767927152149338308764030228957962004165055403461643653122730563866786276768193030936336426232765203376302032686718982844951301952807001226658775210341673611981563 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 749995469520440411741347639110170917963546051799602739588805834435431283913073634739309884684550859957082257259888027850250812949742268163744645208322342237953751030693887 rfl
  have hInt17 : (2524716032767927152149338308764030228957962004165055403461643653122730563866786276768193030936336426232765203376302032686718982844951301952807001226658775210341673611981563 : Int) * 1099511627776 ≤ (1542261029929 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1049929822626553125059728165255053737939757670905595666688963448717527051768671547447175726995385086806366115378368117152314999075519054225014919309053657762046248969306112 rfl
  have hBridge18 : (rup q11EdgeS002G030082P08AtanPositive.hi) = N3.frac (1542261029929) 1099511627776 := root129_rup_cert (1542261029929 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G030082P08AtanValue.lo = N3.frac (1542261029927) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G030082P08AtanValue.hi = N3.frac (1542261029929) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1542261029927 : Int) * 1099511627776 = (1542261029927 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G030082P08AtanPositive.lo) = q11EdgeS002G030082P08AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1542261029929 : Int) * 1099511627776 = (1542261029929 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G030082P08AtanPositive.hi) = q11EdgeS002G030082P08AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G030082P08 : EV := ⟨⟨((-773818573281 : Rat) / 1099511627776), ((-193454643313 : Rat) / 274877906944)⟩, ⟨((157825541449 : Rat) / 1099511627776), ((315651082945 : Rat) / 2199023255552)⟩, ⟨((1542261029927 : Rat) / 1099511627776), ((1542261029929 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G030082P08AtU_exact : edge q11EdgeS002G030082P08U q11EdgeS002G030082Y = q11EdgeS002G030082P08 := by
  refine q11Edge082_exact q11EdgeS002G030082P08U q11EdgeS002G030082Y q11EdgeS002G030082P08LogArgument q11EdgeS002G030082P08AtanArgument q11EdgeS002G030082P08LogValue q11EdgeS002G030082P08AtanValue q11EdgeS002G030082P08
    q11EdgeS002G030082P08LogArgument_exact q11EdgeS002G030082P08AtanArgument_exact q11EdgeS002G030082P08LogValue_exact q11EdgeS002G030082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G030082P08U = N3.frac (358216886923928030831) (314755472843930845000) := rfl
  have hBridge5 : q11EdgeS002G030082Y = N3.frac (12159320057500000) (62951094568786169) := rfl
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
  have hInt17 : 0 < (314755472843930845000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 314755472843930844999 rfl
  have hInt18 : (0 : Int) * 314755472843930845000 ≤ (358216886923928030831 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 358216886923928030831 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G030082P08U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (62951094568786169 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62951094568786168 rfl
  have hInt22 : (0 : Int) * 62951094568786169 ≤ (12159320057500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12159320057500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G030082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G030082P08LogValue.lo = N3.frac (157825541449) (549755813888) := rfl
  have hBridge25 : q11EdgeS002G030082P08LogValue.hi = N3.frac (315651082945) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (157825541449 : Int) * (1099511627776 : Int) = (157825541449 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G030082P08LogValue.lo) = N3.frac (157825541449) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (315651082945 : Int) * (2199023255552 : Int) = (315651082945 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G030082P08LogValue.hi) = N3.frac (315651082945) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G030082P08AtanValue.lo = N3.frac (1542261029927) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G030082P08AtanValue.hi = N3.frac (1542261029929) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((157825541449 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-941686086327 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G030082P08LogValue.lo) - (1 : Rat)) = N3.frac (-941686086327) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (314755472843930845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (346077302298034967388325150720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (358216886923928030831 : Int) * (-941686086327 : Int) * (346077302298034967388325150720000 : Int) = (-337327858303635289123056183547737 : Int) * 314755472843930845000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS002G030082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G030082P08LogValue.lo) - (1 : Rat))) = N3.frac (-337327858303635289123056183547737) (346077302298034967388325150720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (62951094568786169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2162983139362718546177032192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (12159320057500000 : Int) * (1542261029927 : Int) * (2162983139362718546177032192 : Int) = (586026421096624339400078125 : Int) * 62951094568786169 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G030082Y * q11EdgeS002G030082P08AtanValue.lo) = N3.frac (586026421096624339400078125) (2162983139362718546177032192) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (346077302298034967388325150720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2162983139362718546177032192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (346077302298034967388325150720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-337327858303635289123056183547737 : Int) * 2162983139362718546177032192 + (586026421096624339400078125 : Int) * 346077302298034967388325150720000) * (346077302298034967388325150720000 : Int) = (-243563630928175394819043683547737 : Int) * 346077302298034967388325150720000 * 2162983139362718546177032192 := rfl
  have hBridge57 : ((q11EdgeS002G030082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G030082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS002G030082Y * q11EdgeS002G030082P08AtanValue.lo)) = N3.frac (-243563630928175394819043683547737) (346077302298034967388325150720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((315651082945 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1883372172607 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G030082P08LogValue.hi) - (1 : Rat)) = N3.frac (-1883372172607) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (314755472843930845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (692154604596069934776650301440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (358216886923928030831 : Int) * (-1883372172607 : Int) * (692154604596069934776650301440000 : Int) = (-674655716590434384560687749646417 : Int) * 314755472843930845000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G030082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G030082P08LogValue.hi) - (1 : Rat))) = N3.frac (-674655716590434384560687749646417) (692154604596069934776650301440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (62951094568786169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2162983139362718546177032192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (12159320057500000 : Int) * (1542261029929 : Int) * (2162983139362718546177032192 : Int) = (586026421097384296903671875 : Int) * 62951094568786169 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G030082Y * q11EdgeS002G030082P08AtanValue.hi) = N3.frac (586026421097384296903671875) (2162983139362718546177032192) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (692154604596069934776650301440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2162983139362718546177032192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (692154604596069934776650301440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-674655716590434384560687749646417 : Int) * 2162983139362718546177032192 + (586026421097384296903671875 : Int) * 692154604596069934776650301440000) * (692154604596069934776650301440000 : Int) = (-487127261839271409551512749646417 : Int) * 692154604596069934776650301440000 * 2162983139362718546177032192 := rfl
  have hBridge77 : ((q11EdgeS002G030082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G030082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS002G030082Y * q11EdgeS002G030082P08AtanValue.hi)) = N3.frac (-487127261839271409551512749646417) (692154604596069934776650301440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (346077302298034967388325150720000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-773818573281 : Int) * 346077302298034967388325150720000 ≤ (-243563630928175394819043683547737 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 331735015164933365056350441177088 rfl
  have hInt80 : (-243563630928175394819043683547737 : Int) * 1099511627776 < ((-773818573281 : Int)+1) * 346077302298034967388325150720000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14342287133101602331974709542911 rfl
  have hBridge81 : (rdn ((q11EdgeS002G030082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G030082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS002G030082Y * q11EdgeS002G030082P08AtanValue.lo))) = N3.frac (-773818573281) 1099511627776 := root129_rdn_cert (-773818573281 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (692154604596069934776650301440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-773818573252 : Int)-1) * 692154604596069934776650301440000 < (-487127261839271409551512749646417 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62118102034565991863647268241407 rfl
  have hInt84 : (-487127261839271409551512749646417 : Int) * 1099511627776 ≤ (-773818573252 : Int) * 692154604596069934776650301440000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 630036502561503942913003033198592 rfl
  have hBridge85 : (rup ((q11EdgeS002G030082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G030082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS002G030082Y * q11EdgeS002G030082P08AtanValue.hi))) = N3.frac (-773818573252) 1099511627776 := root129_rup_cert (-773818573252 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G030082P08.g.lo = N3.frac (-773818573281) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-773818573281 : Int) * 1099511627776 = (-773818573281 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G030082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G030082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS002G030082Y * q11EdgeS002G030082P08AtanValue.lo))) = q11EdgeS002G030082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G030082P08.g.hi = N3.frac (-193454643313) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-773818573252 : Int) * 274877906944 = (-193454643313 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G030082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G030082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS002G030082Y * q11EdgeS002G030082P08AtanValue.hi))) = q11EdgeS002G030082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G030082P08.l.lo = N3.frac (157825541449) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (157825541449 : Int) * 1099511627776 = (157825541449 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G030082P08LogValue.lo) = q11EdgeS002G030082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G030082P08.l.hi = N3.frac (315651082945) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (315651082945 : Int) * 2199023255552 = (315651082945 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G030082P08LogValue.hi) = q11EdgeS002G030082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G030082P08.a.lo = N3.frac (1542261029927) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1542261029927 : Int) * 1099511627776 = (1542261029927 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G030082P08AtanValue.lo = q11EdgeS002G030082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G030082P08.a.hi = N3.frac (1542261029929) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1542261029929 : Int) * 1099511627776 = (1542261029929 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G030082P08AtanValue.hi = q11EdgeS002G030082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G030082P08_exact : edge (q11EdgeS002G030082X - pinnedEdge 8) q11EdgeS002G030082Y = q11EdgeS002G030082P08 := by
  rw [q11EdgeS002G030082P08U_exact]
  exact q11EdgeS002G030082P08AtU_exact

end Li2Lean.P0.Q11Data
end
