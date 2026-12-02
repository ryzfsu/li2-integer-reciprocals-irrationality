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
def q11EdgeS003G014082F02U : Rat := ((987898121944171985789 : Rat) / 202816461802779805000)
def q11EdgeS003G014082F02LogArgument : Rat := ((978896660808813618295144343686743617952521 : Rat) / 41134517178198439669195625315838025000000)
def q11EdgeS003G014082F02AtanArgument : Rat := ((987898121944171985789 : Rat) / 54350358490000000000)
theorem q11EdgeS003G014082F02U_exact : q11EdgeS003G014082X + frequencyEdge 2 = q11EdgeS003G014082F02U := by
  have hBridge1 : q11EdgeS003G014082X = N3.frac (480856967437222473289) (202816461802779805000) := rfl
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (202816461802779805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (202816461802779805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((480856967437222473289 : Int) * 2 + (5 : Int) * 202816461802779805000) * (202816461802779805000 : Int) = (987898121944171985789 : Int) * 202816461802779805000 * 2 := rfl
  have hBridge7 : (q11EdgeS003G014082X + frequencyEdge 2) = N3.frac (987898121944171985789) (202816461802779805000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G014082F02U = N3.frac (987898121944171985789) (202816461802779805000) := rfl
  have hInt9 : (202816461802779805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (202816461802779805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (987898121944171985789 : Int) * 202816461802779805000 = (987898121944171985789 : Int) * 202816461802779805000 := rfl
  have hBridge12 : (q11EdgeS003G014082X + frequencyEdge 2) = q11EdgeS003G014082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G014082F02LogArgument_exact : q11EdgeS003G014082F02U ^ 2 + q11EdgeS003G014082Y ^ 2 = q11EdgeS003G014082F02LogArgument := by
  have hBridge1 : q11EdgeS003G014082F02U = N3.frac (987898121944171985789) (202816461802779805000) := rfl
  have hInt2 : (202816461802779805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (202816461802779805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (41134517178198439669195625315838025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (987898121944171985789 : Int) * (987898121944171985789 : Int) * (41134517178198439669195625315838025000000 : Int) = (975942699340822103215044343686743617952521 : Int) * 202816461802779805000 * 202816461802779805000 := rfl
  have hBridge6 : (q11EdgeS003G014082F02U * q11EdgeS003G014082F02U) = N3.frac (975942699340822103215044343686743617952521) (41134517178198439669195625315838025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082F02U ^ 2) = (q11EdgeS003G014082F02U * q11EdgeS003G014082F02U) := pow_two q11EdgeS003G014082F02U
  have hBridge8 : (q11EdgeS003G014082F02U ^ 2) = N3.frac (975942699340822103215044343686743617952521) (41134517178198439669195625315838025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((975942699340822103215044343686743617952521 : Int) * 1645380687127937586767825012633521 + (118158458719660603204000000000000 : Int) * 41134517178198439669195625315838025000000) * (41134517178198439669195625315838025000000 : Int) = (978896660808813618295144343686743617952521 : Int) * 41134517178198439669195625315838025000000 * 1645380687127937586767825012633521 := rfl
  have hBridge21 : ((q11EdgeS003G014082F02U ^ 2) + (q11EdgeS003G014082Y ^ 2)) = N3.frac (978896660808813618295144343686743617952521) (41134517178198439669195625315838025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G014082F02LogArgument = N3.frac (978896660808813618295144343686743617952521) (41134517178198439669195625315838025000000) := rfl
  have hInt23 : (41134517178198439669195625315838025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (41134517178198439669195625315838025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (978896660808813618295144343686743617952521 : Int) * 41134517178198439669195625315838025000000 = (978896660808813618295144343686743617952521 : Int) * 41134517178198439669195625315838025000000 := rfl
  have hBridge26 : ((q11EdgeS003G014082F02U ^ 2) + (q11EdgeS003G014082Y ^ 2)) = q11EdgeS003G014082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G014082F02AtanArgument_exact : q11EdgeS003G014082F02U / q11EdgeS003G014082Y = q11EdgeS003G014082F02AtanArgument := by
  have hBridge1 : q11EdgeS003G014082F02U = N3.frac (987898121944171985789) (202816461802779805000) := rfl
  have hBridge2 : q11EdgeS003G014082Y = N3.frac (10870071698000000) (40563292360555961) := rfl
  have hInt3 : (202816461802779805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40563292360555961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (54350358490000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (10870071698000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (987898121944171985789 : Int) * 40563292360555961 * (54350358490000000000 : Int) = (987898121944171985789 : Int) * 202816461802779805000 * (10870071698000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G014082F02U / q11EdgeS003G014082Y) = N3.frac (987898121944171985789) (54350358490000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G014082F02AtanArgument = N3.frac (987898121944171985789) (54350358490000000000) := rfl
  have hInt10 : (54350358490000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (54350358490000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (987898121944171985789 : Int) * 54350358490000000000 = (987898121944171985789 : Int) * 54350358490000000000 := rfl
  have hBridge13 : (q11EdgeS003G014082F02U / q11EdgeS003G014082Y) = q11EdgeS003G014082F02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G014082F02LogK : Int := 5
def q11EdgeS003G014082F02LogDown : Rat := ((408837096701 : Rat) / 549755813888)
def q11EdgeS003G014082F02LogUp : Rat := ((817674193403 : Rat) / 1099511627776)
def q11EdgeS003G014082F02LogY : Rat := ((-140918717187 : Rat) / 958592910589)
theorem q11EdgeS003G014082F02LogK_exact : logRed q11EdgeS003G014082F02LogArgument = q11EdgeS003G014082F02LogK := by
  have hBridge1 : q11EdgeS003G014082F02LogArgument = N3.frac (978896660808813618295144343686743617952521) (41134517178198439669195625315838025000000) := rfl
  have hInt2 : (41134517178198439669195625315838025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-329736289368425589099943387348175650119 : Int) * 978896660808813618295144343686743617952521 + (7846883220044571663195216816090559029874 : Int) * 41134517178198439669195625315838025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G014082F02LogArgument.num = (978896660808813618295144343686743617952521 : Int) ∧ q11EdgeS003G014082F02LogArgument.den = (41134517178198439669195625315838025000000 : Nat) := N3.canonical hInt2 (-329736289368425589099943387348175650119) (7846883220044571663195216816090559029874) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 139 ≤ 978896660808813618295144343686743617952521 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (978896660808813618295144343686743617952521 : Nat) < 2 ^ (139 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 978896660808813618295144343686743617952521 = 139 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 134 ≤ 41134517178198439669195625315838025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (41134517178198439669195625315838025000000 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 41134517178198439669195625315838025000000 = 134 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (41134517178198439669195625315838025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1316304549702350069414260010106816800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (978896660808813618295144343686743617952521 : Int) * 1 * (1316304549702350069414260010106816800000000 : Int) = (978896660808813618295144343686743617952521 : Int) * 41134517178198439669195625315838025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS003G014082F02LogArgument / pow2z (5 : Int)) = N3.frac (978896660808813618295144343686743617952521) (1316304549702350069414260010106816800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (1316304549702350069414260010106816800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1316304549702350069414260010106816799999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (978896660808813618295144343686743617952521 : Int) * 3 ≤ (4 : Int) * 1316304549702350069414260010106816800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2328528216382959422771607009367036346142437 rfl
  have hBridge42 : (q11EdgeS003G014082F02LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (1316304549702350069414260010106816800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1316304549702350069414260010106816799999999 rfl
  have hInt45 : (2 : Int) * 1316304549702350069414260010106816800000000 ≤ (978896660808813618295144343686743617952521 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 304080883021740716056913010846597253857563 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G014082F02LogArgument / pow2z (5 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (139 : Int) - 134 = 5 := rfl
  have he : (Nat.log2 q11EdgeS003G014082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G014082F02LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 978896660808813618295144343686743617952521 : Int) - (Nat.log2 41134517178198439669195625315838025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G014082F02LogArgument (5) he hBridge42 hBridge46
theorem q11EdgeS003G014082F02LogDown_exact : rdn (q11EdgeS003G014082F02LogArgument / pow2z q11EdgeS003G014082F02LogK) = q11EdgeS003G014082F02LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G014082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS003G014082F02LogK]
  have hBridge8 : pow2z q11EdgeS003G014082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G014082F02LogArgument = N3.frac (978896660808813618295144343686743617952521) (41134517178198439669195625315838025000000) := rfl
  have hInt10 : (41134517178198439669195625315838025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1316304549702350069414260010106816800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (978896660808813618295144343686743617952521 : Int) * 1 * (1316304549702350069414260010106816800000000 : Int) = (978896660808813618295144343686743617952521 : Int) * 41134517178198439669195625315838025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS003G014082F02LogArgument / pow2z q11EdgeS003G014082F02LogK) = N3.frac (978896660808813618295144343686743617952521) (1316304549702350069414260010106816800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1316304549702350069414260010106816800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (817674193402 : Int) * 1316304549702350069414260010106816800000000 ≤ (978896660808813618295144343686743617952521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1137693986946726963094869605973067392823296 rfl
  have hInt18 : (978896660808813618295144343686743617952521 : Int) * 1099511627776 < ((817674193402 : Int)+1) * 1316304549702350069414260010106816800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 178610562755623106319390404133749407176703 rfl
  have hBridge19 : (rdn (q11EdgeS003G014082F02LogArgument / pow2z q11EdgeS003G014082F02LogK)) = N3.frac (817674193402) 1099511627776 := root129_rdn_cert (817674193402 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G014082F02LogDown = N3.frac (408837096701) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (817674193402 : Int) * 549755813888 = (408837096701 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G014082F02LogArgument / pow2z q11EdgeS003G014082F02LogK)) = q11EdgeS003G014082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G014082F02LogUp_exact : rup (q11EdgeS003G014082F02LogArgument / pow2z q11EdgeS003G014082F02LogK) = q11EdgeS003G014082F02LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G014082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS003G014082F02LogK]
  have hBridge8 : pow2z q11EdgeS003G014082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G014082F02LogArgument = N3.frac (978896660808813618295144343686743617952521) (41134517178198439669195625315838025000000) := rfl
  have hInt10 : (41134517178198439669195625315838025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1316304549702350069414260010106816800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (978896660808813618295144343686743617952521 : Int) * 1 * (1316304549702350069414260010106816800000000 : Int) = (978896660808813618295144343686743617952521 : Int) * 41134517178198439669195625315838025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS003G014082F02LogArgument / pow2z q11EdgeS003G014082F02LogK) = N3.frac (978896660808813618295144343686743617952521) (1316304549702350069414260010106816800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1316304549702350069414260010106816800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((817674193403 : Int)-1) * 1316304549702350069414260010106816800000000 < (978896660808813618295144343686743617952521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1137693986946726963094869605973067392823295 rfl
  have hInt18 : (978896660808813618295144343686743617952521 : Int) * 1099511627776 ≤ (817674193403 : Int) * 1316304549702350069414260010106816800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 178610562755623106319390404133749407176704 rfl
  have hBridge19 : (rup (q11EdgeS003G014082F02LogArgument / pow2z q11EdgeS003G014082F02LogK)) = N3.frac (817674193403) 1099511627776 := root129_rup_cert (817674193403 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G014082F02LogUp = N3.frac (817674193403) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (817674193403 : Int) * 1099511627776 = (817674193403 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G014082F02LogArgument / pow2z q11EdgeS003G014082F02LogK)) = q11EdgeS003G014082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G014082F02LogY_exact : logCoordinate q11EdgeS003G014082F02LogDown = q11EdgeS003G014082F02LogY := by
  have hBridge1 : q11EdgeS003G014082F02LogDown = N3.frac (408837096701) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((408837096701 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-140918717187 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS003G014082F02LogDown - (1 : Rat)) = N3.frac (-140918717187) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((408837096701 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (958592910589 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS003G014082F02LogDown + (1 : Rat)) = N3.frac (958592910589) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (958592910589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (958592910589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-140918717187 : Int) * 549755813888 * (958592910589 : Int) = (-140918717187 : Int) * 549755813888 * (958592910589 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G014082F02LogDown - (1 : Rat)) / (q11EdgeS003G014082F02LogDown + (1 : Rat))) = N3.frac (-140918717187) (958592910589) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G014082F02LogDown = ((q11EdgeS003G014082F02LogDown - (1 : Rat)) / (q11EdgeS003G014082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G014082F02LogDown = N3.frac (-140918717187) (958592910589) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G014082F02LogY = N3.frac (-140918717187) (958592910589) := rfl
  have hInt23 : (958592910589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (958592910589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-140918717187 : Int) * 958592910589 = (-140918717187 : Int) * 958592910589 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G014082F02LogDown = q11EdgeS003G014082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G014082F02LogH0 : Rat := ((254074464198500379549787654415737698427166233840005445909125607535744706484390760399740057254779120667770779898059002577132 : Rat) / 252233552910693054841676417287983785419788946210696294195992168925648496625061195409654717770292645379393670714525120761385)
def q11EdgeS003G014082F02LogH1 : Rat := ((278110094912426608871826512141039503802788672799167887284772556467106782496343456358155270857217089 : Rat) / 823484988028049383812444098251823107475715395990447972874293537989085778571800924118730343378483555)
def q11EdgeS003G014082F02LogH2 : Rat := ((60682234796273104388223682897000103121860128849860925721533183629145707872 : Rat) / 298721173153560720343480316027564668090393098503019981588946723163877264985)
def q11EdgeS003G014082F02LogH3 : Rat := ((9447035527089222863666733976300539877977785500775 : Rat) / 65017097278669607159230207941148700118406587198557)
def q11EdgeS003G014082F02LogH4 : Rat := ((10286626814229063234332852 : Rat) / 90971136454917564284365179)
def q11EdgeS003G014082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G014082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G014082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G014082F02LogP1 : Rat := ((19858084853629689192969 : Rat) / 918900368231490548326921)
def q11EdgeS003G014082F02LogP2 : Rat := ((394343534053956874459387494476855950519034961 : Rat) / 844377886735968924145846856378554546992293340241)
def q11EdgeS003G014082F02LogP3 : Rat := ((7830907360723684555128164840907935669628148015542342254264786389209 : Rat) / 775899151048209663229819002668999137897124931176675276854407073152927961)
def q11EdgeS003G014082F02LogP4 : Rat := ((155506822850164245118729752396243815997574456538919312427790365609767787091133190740271521 : Rat) / 712974015608700765205579305845734292186766576615106470021033366224316691404156644258640989938081)
def q11EdgeS003G014082F02LogP5 : Rat := ((3088067683476921850336119654578201811929152362537689994310959382356725489090489075081854423210302930746424135849 : Rat) / 655152085482319622965393291657100741350101158988821543366213425780905186039119988077025240961799078907516027829935378601)
def q11EdgeS003G014082F02LogP6 : Rat := ((61323110092236383018666662927249414892129822184691747785806716404039500092295203018739814936205372421964311750644372506082340031645681 : Rat) / 602019492597332474542349135737818892620376190840226832698215321662449501222260748262091246067885032412385600581494304089337264099123267255617521)
theorem q11EdgeS003G014082F02LogH6_exact : hsum (q11EdgeS003G014082F02LogY ^ 2) 6 0 = q11EdgeS003G014082F02LogH6 := by
  have hBridge1 : q11EdgeS003G014082F02LogY = N3.frac (-140918717187) (958592910589) := rfl
  have hInt2 : (958592910589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (958592910589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (918900368231490548326921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-140918717187 : Int) * (-140918717187 : Int) * (918900368231490548326921 : Int) = (19858084853629689192969 : Int) * 958592910589 * 958592910589 := rfl
  have hBridge6 : (q11EdgeS003G014082F02LogY * q11EdgeS003G014082F02LogY) = N3.frac (19858084853629689192969) (918900368231490548326921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082F02LogY ^ 2) = (q11EdgeS003G014082F02LogY * q11EdgeS003G014082F02LogY) := pow_two q11EdgeS003G014082F02LogY
  have hBridge8 : (q11EdgeS003G014082F02LogY ^ 2) = N3.frac (19858084853629689192969) (918900368231490548326921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G014082F02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G014082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G014082F02LogH5_exact : hsum (q11EdgeS003G014082F02LogY ^ 2) 5 1 = q11EdgeS003G014082F02LogH5 := by
  have hBridge1 : q11EdgeS003G014082F02LogY = N3.frac (-140918717187) (958592910589) := rfl
  have hInt2 : (958592910589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (958592910589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (918900368231490548326921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-140918717187 : Int) * (-140918717187 : Int) * (918900368231490548326921 : Int) = (19858084853629689192969 : Int) * 958592910589 * 958592910589 := rfl
  have hBridge6 : (q11EdgeS003G014082F02LogY * q11EdgeS003G014082F02LogY) = N3.frac (19858084853629689192969) (918900368231490548326921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082F02LogY ^ 2) = (q11EdgeS003G014082F02LogY * q11EdgeS003G014082F02LogY) := pow_two q11EdgeS003G014082F02LogY
  have hBridge8 : (q11EdgeS003G014082F02LogY ^ 2) = N3.frac (19858084853629689192969) (918900368231490548326921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G014082F02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G014082F02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (918900368231490548326921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19858084853629689192969 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 918900368231490548326921 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G014082F02LogY ^ 2) * q11EdgeS003G014082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G014082F02LogY ^ 2) * q11EdgeS003G014082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G014082F02LogY ^ 2) * q11EdgeS003G014082F02LogH6)) = q11EdgeS003G014082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G014082F02LogY ^ 2) 5 0 q11EdgeS003G014082F02LogH6 q11EdgeS003G014082F02LogH5 q11EdgeS003G014082F02LogH6_exact hBridge32
theorem q11EdgeS003G014082F02LogH4_exact : hsum (q11EdgeS003G014082F02LogY ^ 2) 4 2 = q11EdgeS003G014082F02LogH4 := by
  have hBridge1 : q11EdgeS003G014082F02LogY = N3.frac (-140918717187) (958592910589) := rfl
  have hInt2 : (958592910589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (958592910589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (918900368231490548326921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-140918717187 : Int) * (-140918717187 : Int) * (918900368231490548326921 : Int) = (19858084853629689192969 : Int) * 958592910589 * 958592910589 := rfl
  have hBridge6 : (q11EdgeS003G014082F02LogY * q11EdgeS003G014082F02LogY) = N3.frac (19858084853629689192969) (918900368231490548326921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082F02LogY ^ 2) = (q11EdgeS003G014082F02LogY * q11EdgeS003G014082F02LogY) := pow_two q11EdgeS003G014082F02LogY
  have hBridge8 : (q11EdgeS003G014082F02LogY ^ 2) = N3.frac (19858084853629689192969) (918900368231490548326921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G014082F02LogH4 = N3.frac (10286626814229063234332852) (90971136454917564284365179) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G014082F02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (918900368231490548326921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10107904050546396031596131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19858084853629689192969 : Int) * (1 : Int) * (10107904050546396031596131 : Int) = (19858084853629689192969 : Int) * 918900368231490548326921 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G014082F02LogY ^ 2) * q11EdgeS003G014082F02LogH5) = N3.frac (19858084853629689192969) (10107904050546396031596131) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10107904050546396031596131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (90971136454917564284365179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10107904050546396031596131 + (19858084853629689192969 : Int) * 9) * (90971136454917564284365179 : Int) = (10286626814229063234332852 : Int) * 9 * 10107904050546396031596131 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G014082F02LogY ^ 2) * q11EdgeS003G014082F02LogH5)) = N3.frac (10286626814229063234332852) (90971136454917564284365179) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (90971136454917564284365179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (90971136454917564284365179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10286626814229063234332852 : Int) * 90971136454917564284365179 = (10286626814229063234332852 : Int) * 90971136454917564284365179 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G014082F02LogY ^ 2) * q11EdgeS003G014082F02LogH5)) = q11EdgeS003G014082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G014082F02LogY ^ 2) 4 1 q11EdgeS003G014082F02LogH5 q11EdgeS003G014082F02LogH4 q11EdgeS003G014082F02LogH5_exact hBridge32
theorem q11EdgeS003G014082F02LogH3_exact : hsum (q11EdgeS003G014082F02LogY ^ 2) 3 3 = q11EdgeS003G014082F02LogH3 := by
  have hBridge1 : q11EdgeS003G014082F02LogY = N3.frac (-140918717187) (958592910589) := rfl
  have hInt2 : (958592910589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (958592910589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (918900368231490548326921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-140918717187 : Int) * (-140918717187 : Int) * (918900368231490548326921 : Int) = (19858084853629689192969 : Int) * 958592910589 * 958592910589 := rfl
  have hBridge6 : (q11EdgeS003G014082F02LogY * q11EdgeS003G014082F02LogY) = N3.frac (19858084853629689192969) (918900368231490548326921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082F02LogY ^ 2) = (q11EdgeS003G014082F02LogY * q11EdgeS003G014082F02LogY) := pow_two q11EdgeS003G014082F02LogY
  have hBridge8 : (q11EdgeS003G014082F02LogY ^ 2) = N3.frac (19858084853629689192969) (918900368231490548326921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G014082F02LogH3 = N3.frac (9447035527089222863666733976300539877977785500775) (65017097278669607159230207941148700118406587198557) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G014082F02LogH4 = N3.frac (10286626814229063234332852) (90971136454917564284365179) := rfl
  have hInt19 : (918900368231490548326921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (90971136454917564284365179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9288156754095658165604315420164100016915226742651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19858084853629689192969 : Int) * (10286626814229063234332852 : Int) * (9288156754095658165604315420164100016915226742651 : Int) = (22696967570509242580345508019491408723222679732 : Int) * 918900368231490548326921 * 90971136454917564284365179 := rfl
  have hBridge23 : ((q11EdgeS003G014082F02LogY ^ 2) * q11EdgeS003G014082F02LogH4) = N3.frac (22696967570509242580345508019491408723222679732) (9288156754095658165604315420164100016915226742651) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9288156754095658165604315420164100016915226742651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (65017097278669607159230207941148700118406587198557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9288156754095658165604315420164100016915226742651 + (22696967570509242580345508019491408723222679732 : Int) * 7) * (65017097278669607159230207941148700118406587198557 : Int) = (9447035527089222863666733976300539877977785500775 : Int) * 7 * 9288156754095658165604315420164100016915226742651 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G014082F02LogY ^ 2) * q11EdgeS003G014082F02LogH4)) = N3.frac (9447035527089222863666733976300539877977785500775) (65017097278669607159230207941148700118406587198557) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (65017097278669607159230207941148700118406587198557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (65017097278669607159230207941148700118406587198557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9447035527089222863666733976300539877977785500775 : Int) * 65017097278669607159230207941148700118406587198557 = (9447035527089222863666733976300539877977785500775 : Int) * 65017097278669607159230207941148700118406587198557 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G014082F02LogY ^ 2) * q11EdgeS003G014082F02LogH4)) = q11EdgeS003G014082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G014082F02LogY ^ 2) 3 2 q11EdgeS003G014082F02LogH4 q11EdgeS003G014082F02LogH3 q11EdgeS003G014082F02LogH4_exact hBridge32
theorem q11EdgeS003G014082F02LogH2_exact : hsum (q11EdgeS003G014082F02LogY ^ 2) 2 4 = q11EdgeS003G014082F02LogH2 := by
  have hBridge1 : q11EdgeS003G014082F02LogY = N3.frac (-140918717187) (958592910589) := rfl
  have hInt2 : (958592910589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (958592910589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (918900368231490548326921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-140918717187 : Int) * (-140918717187 : Int) * (918900368231490548326921 : Int) = (19858084853629689192969 : Int) * 958592910589 * 958592910589 := rfl
  have hBridge6 : (q11EdgeS003G014082F02LogY * q11EdgeS003G014082F02LogY) = N3.frac (19858084853629689192969) (918900368231490548326921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082F02LogY ^ 2) = (q11EdgeS003G014082F02LogY * q11EdgeS003G014082F02LogY) := pow_two q11EdgeS003G014082F02LogY
  have hBridge8 : (q11EdgeS003G014082F02LogY ^ 2) = N3.frac (19858084853629689192969) (918900368231490548326921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G014082F02LogH2 = N3.frac (60682234796273104388223682897000103121860128849860925721533183629145707872) (298721173153560720343480316027564668090393098503019981588946723163877264985) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G014082F02LogH3 = N3.frac (9447035527089222863666733976300539877977785500775) (65017097278669607159230207941148700118406587198557) := rfl
  have hInt19 : (918900368231490548326921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (65017097278669607159230207941148700118406587198557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (59744234630712144068696063205512933618078619700603996317789344632775452997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19858084853629689192969 : Int) * (9447035527089222863666733976300539877977785500775 : Int) * (59744234630712144068696063205512933618078619700603996317789344632775452997 : Int) = (187600033112192063905523938297433900756301829851385880748767799274050975 : Int) * 918900368231490548326921 * 65017097278669607159230207941148700118406587198557 := rfl
  have hBridge23 : ((q11EdgeS003G014082F02LogY ^ 2) * q11EdgeS003G014082F02LogH3) = N3.frac (187600033112192063905523938297433900756301829851385880748767799274050975) (59744234630712144068696063205512933618078619700603996317789344632775452997) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (59744234630712144068696063205512933618078619700603996317789344632775452997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (298721173153560720343480316027564668090393098503019981588946723163877264985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 59744234630712144068696063205512933618078619700603996317789344632775452997 + (187600033112192063905523938297433900756301829851385880748767799274050975 : Int) * 5) * (298721173153560720343480316027564668090393098503019981588946723163877264985 : Int) = (60682234796273104388223682897000103121860128849860925721533183629145707872 : Int) * 5 * 59744234630712144068696063205512933618078619700603996317789344632775452997 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G014082F02LogY ^ 2) * q11EdgeS003G014082F02LogH3)) = N3.frac (60682234796273104388223682897000103121860128849860925721533183629145707872) (298721173153560720343480316027564668090393098503019981588946723163877264985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (298721173153560720343480316027564668090393098503019981588946723163877264985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (298721173153560720343480316027564668090393098503019981588946723163877264985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (60682234796273104388223682897000103121860128849860925721533183629145707872 : Int) * 298721173153560720343480316027564668090393098503019981588946723163877264985 = (60682234796273104388223682897000103121860128849860925721533183629145707872 : Int) * 298721173153560720343480316027564668090393098503019981588946723163877264985 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G014082F02LogY ^ 2) * q11EdgeS003G014082F02LogH3)) = q11EdgeS003G014082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G014082F02LogY ^ 2) 2 3 q11EdgeS003G014082F02LogH3 q11EdgeS003G014082F02LogH2 q11EdgeS003G014082F02LogH3_exact hBridge32
theorem q11EdgeS003G014082F02LogH1_exact : hsum (q11EdgeS003G014082F02LogY ^ 2) 1 5 = q11EdgeS003G014082F02LogH1 := by
  have hBridge1 : q11EdgeS003G014082F02LogY = N3.frac (-140918717187) (958592910589) := rfl
  have hInt2 : (958592910589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (958592910589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (918900368231490548326921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-140918717187 : Int) * (-140918717187 : Int) * (918900368231490548326921 : Int) = (19858084853629689192969 : Int) * 958592910589 * 958592910589 := rfl
  have hBridge6 : (q11EdgeS003G014082F02LogY * q11EdgeS003G014082F02LogY) = N3.frac (19858084853629689192969) (918900368231490548326921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082F02LogY ^ 2) = (q11EdgeS003G014082F02LogY * q11EdgeS003G014082F02LogY) := pow_two q11EdgeS003G014082F02LogY
  have hBridge8 : (q11EdgeS003G014082F02LogY ^ 2) = N3.frac (19858084853629689192969) (918900368231490548326921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G014082F02LogH1 = N3.frac (278110094912426608871826512141039503802788672799167887284772556467106782496343456358155270857217089) (823484988028049383812444098251823107475715395990447972874293537989085778571800924118730343378483555) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G014082F02LogH2 = N3.frac (60682234796273104388223682897000103121860128849860925721533183629145707872) (298721173153560720343480316027564668090393098503019981588946723163877264985) := rfl
  have hInt19 : (918900368231490548326921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (298721173153560720343480316027564668090393098503019981588946723163877264985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (274494996009349794604148032750607702491905131996815990958097845996361926190600308039576781126161185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19858084853629689192969 : Int) * (60682234796273104388223682897000103121860128849860925721533183629145707872 : Int) * (274494996009349794604148032750607702491905131996815990958097845996361926190600308039576781126161185 : Int) = (1205032967692271422559493130143933770294513600783965442224903490248285435247716106192829910351968 : Int) * 918900368231490548326921 * 298721173153560720343480316027564668090393098503019981588946723163877264985 := rfl
  have hBridge23 : ((q11EdgeS003G014082F02LogY ^ 2) * q11EdgeS003G014082F02LogH2) = N3.frac (1205032967692271422559493130143933770294513600783965442224903490248285435247716106192829910351968) (274494996009349794604148032750607702491905131996815990958097845996361926190600308039576781126161185) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (274494996009349794604148032750607702491905131996815990958097845996361926190600308039576781126161185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (823484988028049383812444098251823107475715395990447972874293537989085778571800924118730343378483555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 274494996009349794604148032750607702491905131996815990958097845996361926190600308039576781126161185 + (1205032967692271422559493130143933770294513600783965442224903490248285435247716106192829910351968 : Int) * 3) * (823484988028049383812444098251823107475715395990447972874293537989085778571800924118730343378483555 : Int) = (278110094912426608871826512141039503802788672799167887284772556467106782496343456358155270857217089 : Int) * 3 * 274494996009349794604148032750607702491905131996815990958097845996361926190600308039576781126161185 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G014082F02LogY ^ 2) * q11EdgeS003G014082F02LogH2)) = N3.frac (278110094912426608871826512141039503802788672799167887284772556467106782496343456358155270857217089) (823484988028049383812444098251823107475715395990447972874293537989085778571800924118730343378483555) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (823484988028049383812444098251823107475715395990447972874293537989085778571800924118730343378483555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (823484988028049383812444098251823107475715395990447972874293537989085778571800924118730343378483555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (278110094912426608871826512141039503802788672799167887284772556467106782496343456358155270857217089 : Int) * 823484988028049383812444098251823107475715395990447972874293537989085778571800924118730343378483555 = (278110094912426608871826512141039503802788672799167887284772556467106782496343456358155270857217089 : Int) * 823484988028049383812444098251823107475715395990447972874293537989085778571800924118730343378483555 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G014082F02LogY ^ 2) * q11EdgeS003G014082F02LogH2)) = q11EdgeS003G014082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G014082F02LogY ^ 2) 1 4 q11EdgeS003G014082F02LogH2 q11EdgeS003G014082F02LogH1 q11EdgeS003G014082F02LogH2_exact hBridge32
theorem q11EdgeS003G014082F02LogH0_exact : hsum (q11EdgeS003G014082F02LogY ^ 2) 0 6 = q11EdgeS003G014082F02LogH0 := by
  have hBridge1 : q11EdgeS003G014082F02LogY = N3.frac (-140918717187) (958592910589) := rfl
  have hInt2 : (958592910589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (958592910589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (918900368231490548326921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-140918717187 : Int) * (-140918717187 : Int) * (918900368231490548326921 : Int) = (19858084853629689192969 : Int) * 958592910589 * 958592910589 := rfl
  have hBridge6 : (q11EdgeS003G014082F02LogY * q11EdgeS003G014082F02LogY) = N3.frac (19858084853629689192969) (918900368231490548326921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082F02LogY ^ 2) = (q11EdgeS003G014082F02LogY * q11EdgeS003G014082F02LogY) := pow_two q11EdgeS003G014082F02LogY
  have hBridge8 : (q11EdgeS003G014082F02LogY ^ 2) = N3.frac (19858084853629689192969) (918900368231490548326921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G014082F02LogH0 = N3.frac (254074464198500379549787654415737698427166233840005445909125607535744706484390760399740057254779120667770779898059002577132) (252233552910693054841676417287983785419788946210696294195992168925648496625061195409654717770292645379393670714525120761385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G014082F02LogH1 = N3.frac (278110094912426608871826512141039503802788672799167887284772556467106782496343456358155270857217089) (823484988028049383812444098251823107475715395990447972874293537989085778571800924118730343378483555) := rfl
  have hInt19 : (918900368231490548326921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (823484988028049383812444098251823107475715395990447972874293537989085778571800924118730343378483555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (252233552910693054841676417287983785419788946210696294195992168925648496625061195409654717770292645379393670714525120761385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19858084853629689192969 : Int) * (278110094912426608871826512141039503802788672799167887284772556467106782496343456358155270857217089 : Int) * (252233552910693054841676417287983785419788946210696294195992168925648496625061195409654717770292645379393670714525120761385 : Int) = (1840911287807324708111237127753913007377287629309151713133438610096209859329564990085339484486475288377109183533881815747 : Int) * 918900368231490548326921 * 823484988028049383812444098251823107475715395990447972874293537989085778571800924118730343378483555 := rfl
  have hBridge23 : ((q11EdgeS003G014082F02LogY ^ 2) * q11EdgeS003G014082F02LogH1) = N3.frac (1840911287807324708111237127753913007377287629309151713133438610096209859329564990085339484486475288377109183533881815747) (252233552910693054841676417287983785419788946210696294195992168925648496625061195409654717770292645379393670714525120761385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (252233552910693054841676417287983785419788946210696294195992168925648496625061195409654717770292645379393670714525120761385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (252233552910693054841676417287983785419788946210696294195992168925648496625061195409654717770292645379393670714525120761385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 252233552910693054841676417287983785419788946210696294195992168925648496625061195409654717770292645379393670714525120761385 + (1840911287807324708111237127753913007377287629309151713133438610096209859329564990085339484486475288377109183533881815747 : Int) * 1) * (252233552910693054841676417287983785419788946210696294195992168925648496625061195409654717770292645379393670714525120761385 : Int) = (254074464198500379549787654415737698427166233840005445909125607535744706484390760399740057254779120667770779898059002577132 : Int) * 1 * 252233552910693054841676417287983785419788946210696294195992168925648496625061195409654717770292645379393670714525120761385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G014082F02LogY ^ 2) * q11EdgeS003G014082F02LogH1)) = N3.frac (254074464198500379549787654415737698427166233840005445909125607535744706484390760399740057254779120667770779898059002577132) (252233552910693054841676417287983785419788946210696294195992168925648496625061195409654717770292645379393670714525120761385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (252233552910693054841676417287983785419788946210696294195992168925648496625061195409654717770292645379393670714525120761385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (252233552910693054841676417287983785419788946210696294195992168925648496625061195409654717770292645379393670714525120761385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (254074464198500379549787654415737698427166233840005445909125607535744706484390760399740057254779120667770779898059002577132 : Int) * 252233552910693054841676417287983785419788946210696294195992168925648496625061195409654717770292645379393670714525120761385 = (254074464198500379549787654415737698427166233840005445909125607535744706484390760399740057254779120667770779898059002577132 : Int) * 252233552910693054841676417287983785419788946210696294195992168925648496625061195409654717770292645379393670714525120761385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G014082F02LogY ^ 2) * q11EdgeS003G014082F02LogH1)) = q11EdgeS003G014082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G014082F02LogY ^ 2) 0 5 q11EdgeS003G014082F02LogH1 q11EdgeS003G014082F02LogH0 q11EdgeS003G014082F02LogH1_exact hBridge32
theorem q11EdgeS003G014082F02LogP0_exact : (q11EdgeS003G014082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G014082F02LogP0 := by
  have hBridge1 : q11EdgeS003G014082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G014082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G014082F02LogP1_exact : (q11EdgeS003G014082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G014082F02LogP1 := by
  have hBridge1 : q11EdgeS003G014082F02LogP1 = N3.frac (19858084853629689192969) (918900368231490548326921) := rfl
  have hBridge2 : q11EdgeS003G014082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G014082F02LogY = N3.frac (-140918717187) (958592910589) := rfl
  have hInt4 : (958592910589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (958592910589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (918900368231490548326921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-140918717187 : Int) * (-140918717187 : Int) * (918900368231490548326921 : Int) = (19858084853629689192969 : Int) * 958592910589 * 958592910589 := rfl
  have hBridge8 : (q11EdgeS003G014082F02LogY * q11EdgeS003G014082F02LogY) = N3.frac (19858084853629689192969) (918900368231490548326921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G014082F02LogY ^ 2) = (q11EdgeS003G014082F02LogY * q11EdgeS003G014082F02LogY) := pow_two q11EdgeS003G014082F02LogY
  have hBridge10 : (q11EdgeS003G014082F02LogY ^ 2) = N3.frac (19858084853629689192969) (918900368231490548326921) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (918900368231490548326921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (918900368231490548326921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (19858084853629689192969 : Int) * (918900368231490548326921 : Int) = (19858084853629689192969 : Int) * 1 * 918900368231490548326921 := rfl
  have hBridge15 : (q11EdgeS003G014082F02LogP0 * (q11EdgeS003G014082F02LogY ^ 2)) = N3.frac (19858084853629689192969) (918900368231490548326921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (918900368231490548326921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (918900368231490548326921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (19858084853629689192969 : Int) * 918900368231490548326921 = (19858084853629689192969 : Int) * 918900368231490548326921 := rfl
  have hBridge19 : (q11EdgeS003G014082F02LogP0 * (q11EdgeS003G014082F02LogY ^ 2)) = q11EdgeS003G014082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G014082F02LogY ^ 2) 0 q11EdgeS003G014082F02LogP0 q11EdgeS003G014082F02LogP1 q11EdgeS003G014082F02LogP0_exact hBridge19
theorem q11EdgeS003G014082F02LogP2_exact : (q11EdgeS003G014082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G014082F02LogP2 := by
  have hBridge1 : q11EdgeS003G014082F02LogP2 = N3.frac (394343534053956874459387494476855950519034961) (844377886735968924145846856378554546992293340241) := rfl
  have hBridge2 : q11EdgeS003G014082F02LogP1 = N3.frac (19858084853629689192969) (918900368231490548326921) := rfl
  have hBridge3 : q11EdgeS003G014082F02LogY = N3.frac (-140918717187) (958592910589) := rfl
  have hInt4 : (958592910589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (958592910589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (918900368231490548326921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-140918717187 : Int) * (-140918717187 : Int) * (918900368231490548326921 : Int) = (19858084853629689192969 : Int) * 958592910589 * 958592910589 := rfl
  have hBridge8 : (q11EdgeS003G014082F02LogY * q11EdgeS003G014082F02LogY) = N3.frac (19858084853629689192969) (918900368231490548326921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G014082F02LogY ^ 2) = (q11EdgeS003G014082F02LogY * q11EdgeS003G014082F02LogY) := pow_two q11EdgeS003G014082F02LogY
  have hBridge10 : (q11EdgeS003G014082F02LogY ^ 2) = N3.frac (19858084853629689192969) (918900368231490548326921) := hBridge9.trans hBridge8
  have hInt11 : (918900368231490548326921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (918900368231490548326921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (844377886735968924145846856378554546992293340241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19858084853629689192969 : Int) * (19858084853629689192969 : Int) * (844377886735968924145846856378554546992293340241 : Int) = (394343534053956874459387494476855950519034961 : Int) * 918900368231490548326921 * 918900368231490548326921 := rfl
  have hBridge15 : (q11EdgeS003G014082F02LogP1 * (q11EdgeS003G014082F02LogY ^ 2)) = N3.frac (394343534053956874459387494476855950519034961) (844377886735968924145846856378554546992293340241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (844377886735968924145846856378554546992293340241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (844377886735968924145846856378554546992293340241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (394343534053956874459387494476855950519034961 : Int) * 844377886735968924145846856378554546992293340241 = (394343534053956874459387494476855950519034961 : Int) * 844377886735968924145846856378554546992293340241 := rfl
  have hBridge19 : (q11EdgeS003G014082F02LogP1 * (q11EdgeS003G014082F02LogY ^ 2)) = q11EdgeS003G014082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G014082F02LogY ^ 2) 1 q11EdgeS003G014082F02LogP1 q11EdgeS003G014082F02LogP2 q11EdgeS003G014082F02LogP1_exact hBridge19
theorem q11EdgeS003G014082F02LogP3_exact : (q11EdgeS003G014082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G014082F02LogP3 := by
  have hBridge1 : q11EdgeS003G014082F02LogP3 = N3.frac (7830907360723684555128164840907935669628148015542342254264786389209) (775899151048209663229819002668999137897124931176675276854407073152927961) := rfl
  have hBridge2 : q11EdgeS003G014082F02LogP2 = N3.frac (394343534053956874459387494476855950519034961) (844377886735968924145846856378554546992293340241) := rfl
  have hBridge3 : q11EdgeS003G014082F02LogY = N3.frac (-140918717187) (958592910589) := rfl
  have hInt4 : (958592910589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (958592910589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (918900368231490548326921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-140918717187 : Int) * (-140918717187 : Int) * (918900368231490548326921 : Int) = (19858084853629689192969 : Int) * 958592910589 * 958592910589 := rfl
  have hBridge8 : (q11EdgeS003G014082F02LogY * q11EdgeS003G014082F02LogY) = N3.frac (19858084853629689192969) (918900368231490548326921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G014082F02LogY ^ 2) = (q11EdgeS003G014082F02LogY * q11EdgeS003G014082F02LogY) := pow_two q11EdgeS003G014082F02LogY
  have hBridge10 : (q11EdgeS003G014082F02LogY ^ 2) = N3.frac (19858084853629689192969) (918900368231490548326921) := hBridge9.trans hBridge8
  have hInt11 : (844377886735968924145846856378554546992293340241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (918900368231490548326921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (775899151048209663229819002668999137897124931176675276854407073152927961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (394343534053956874459387494476855950519034961 : Int) * (19858084853629689192969 : Int) * (775899151048209663229819002668999137897124931176675276854407073152927961 : Int) = (7830907360723684555128164840907935669628148015542342254264786389209 : Int) * 844377886735968924145846856378554546992293340241 * 918900368231490548326921 := rfl
  have hBridge15 : (q11EdgeS003G014082F02LogP2 * (q11EdgeS003G014082F02LogY ^ 2)) = N3.frac (7830907360723684555128164840907935669628148015542342254264786389209) (775899151048209663229819002668999137897124931176675276854407073152927961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (775899151048209663229819002668999137897124931176675276854407073152927961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (775899151048209663229819002668999137897124931176675276854407073152927961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7830907360723684555128164840907935669628148015542342254264786389209 : Int) * 775899151048209663229819002668999137897124931176675276854407073152927961 = (7830907360723684555128164840907935669628148015542342254264786389209 : Int) * 775899151048209663229819002668999137897124931176675276854407073152927961 := rfl
  have hBridge19 : (q11EdgeS003G014082F02LogP2 * (q11EdgeS003G014082F02LogY ^ 2)) = q11EdgeS003G014082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G014082F02LogY ^ 2) 2 q11EdgeS003G014082F02LogP2 q11EdgeS003G014082F02LogP3 q11EdgeS003G014082F02LogP2_exact hBridge19
theorem q11EdgeS003G014082F02LogP4_exact : (q11EdgeS003G014082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G014082F02LogP4 := by
  have hBridge1 : q11EdgeS003G014082F02LogP4 = N3.frac (155506822850164245118729752396243815997574456538919312427790365609767787091133190740271521) (712974015608700765205579305845734292186766576615106470021033366224316691404156644258640989938081) := rfl
  have hBridge2 : q11EdgeS003G014082F02LogP3 = N3.frac (7830907360723684555128164840907935669628148015542342254264786389209) (775899151048209663229819002668999137897124931176675276854407073152927961) := rfl
  have hBridge3 : q11EdgeS003G014082F02LogY = N3.frac (-140918717187) (958592910589) := rfl
  have hInt4 : (958592910589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (958592910589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (918900368231490548326921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-140918717187 : Int) * (-140918717187 : Int) * (918900368231490548326921 : Int) = (19858084853629689192969 : Int) * 958592910589 * 958592910589 := rfl
  have hBridge8 : (q11EdgeS003G014082F02LogY * q11EdgeS003G014082F02LogY) = N3.frac (19858084853629689192969) (918900368231490548326921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G014082F02LogY ^ 2) = (q11EdgeS003G014082F02LogY * q11EdgeS003G014082F02LogY) := pow_two q11EdgeS003G014082F02LogY
  have hBridge10 : (q11EdgeS003G014082F02LogY ^ 2) = N3.frac (19858084853629689192969) (918900368231490548326921) := hBridge9.trans hBridge8
  have hInt11 : (775899151048209663229819002668999137897124931176675276854407073152927961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (918900368231490548326921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (712974015608700765205579305845734292186766576615106470021033366224316691404156644258640989938081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7830907360723684555128164840907935669628148015542342254264786389209 : Int) * (19858084853629689192969 : Int) * (712974015608700765205579305845734292186766576615106470021033366224316691404156644258640989938081 : Int) = (155506822850164245118729752396243815997574456538919312427790365609767787091133190740271521 : Int) * 775899151048209663229819002668999137897124931176675276854407073152927961 * 918900368231490548326921 := rfl
  have hBridge15 : (q11EdgeS003G014082F02LogP3 * (q11EdgeS003G014082F02LogY ^ 2)) = N3.frac (155506822850164245118729752396243815997574456538919312427790365609767787091133190740271521) (712974015608700765205579305845734292186766576615106470021033366224316691404156644258640989938081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (712974015608700765205579305845734292186766576615106470021033366224316691404156644258640989938081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (712974015608700765205579305845734292186766576615106470021033366224316691404156644258640989938081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (155506822850164245118729752396243815997574456538919312427790365609767787091133190740271521 : Int) * 712974015608700765205579305845734292186766576615106470021033366224316691404156644258640989938081 = (155506822850164245118729752396243815997574456538919312427790365609767787091133190740271521 : Int) * 712974015608700765205579305845734292186766576615106470021033366224316691404156644258640989938081 := rfl
  have hBridge19 : (q11EdgeS003G014082F02LogP3 * (q11EdgeS003G014082F02LogY ^ 2)) = q11EdgeS003G014082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G014082F02LogY ^ 2) 3 q11EdgeS003G014082F02LogP3 q11EdgeS003G014082F02LogP4 q11EdgeS003G014082F02LogP3_exact hBridge19
theorem q11EdgeS003G014082F02LogP5_exact : (q11EdgeS003G014082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G014082F02LogP5 := by
  have hBridge1 : q11EdgeS003G014082F02LogP5 = N3.frac (3088067683476921850336119654578201811929152362537689994310959382356725489090489075081854423210302930746424135849) (655152085482319622965393291657100741350101158988821543366213425780905186039119988077025240961799078907516027829935378601) := rfl
  have hBridge2 : q11EdgeS003G014082F02LogP4 = N3.frac (155506822850164245118729752396243815997574456538919312427790365609767787091133190740271521) (712974015608700765205579305845734292186766576615106470021033366224316691404156644258640989938081) := rfl
  have hBridge3 : q11EdgeS003G014082F02LogY = N3.frac (-140918717187) (958592910589) := rfl
  have hInt4 : (958592910589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (958592910589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (918900368231490548326921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-140918717187 : Int) * (-140918717187 : Int) * (918900368231490548326921 : Int) = (19858084853629689192969 : Int) * 958592910589 * 958592910589 := rfl
  have hBridge8 : (q11EdgeS003G014082F02LogY * q11EdgeS003G014082F02LogY) = N3.frac (19858084853629689192969) (918900368231490548326921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G014082F02LogY ^ 2) = (q11EdgeS003G014082F02LogY * q11EdgeS003G014082F02LogY) := pow_two q11EdgeS003G014082F02LogY
  have hBridge10 : (q11EdgeS003G014082F02LogY ^ 2) = N3.frac (19858084853629689192969) (918900368231490548326921) := hBridge9.trans hBridge8
  have hInt11 : (712974015608700765205579305845734292186766576615106470021033366224316691404156644258640989938081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (918900368231490548326921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (655152085482319622965393291657100741350101158988821543366213425780905186039119988077025240961799078907516027829935378601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (155506822850164245118729752396243815997574456538919312427790365609767787091133190740271521 : Int) * (19858084853629689192969 : Int) * (655152085482319622965393291657100741350101158988821543366213425780905186039119988077025240961799078907516027829935378601 : Int) = (3088067683476921850336119654578201811929152362537689994310959382356725489090489075081854423210302930746424135849 : Int) * 712974015608700765205579305845734292186766576615106470021033366224316691404156644258640989938081 * 918900368231490548326921 := rfl
  have hBridge15 : (q11EdgeS003G014082F02LogP4 * (q11EdgeS003G014082F02LogY ^ 2)) = N3.frac (3088067683476921850336119654578201811929152362537689994310959382356725489090489075081854423210302930746424135849) (655152085482319622965393291657100741350101158988821543366213425780905186039119988077025240961799078907516027829935378601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (655152085482319622965393291657100741350101158988821543366213425780905186039119988077025240961799078907516027829935378601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (655152085482319622965393291657100741350101158988821543366213425780905186039119988077025240961799078907516027829935378601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3088067683476921850336119654578201811929152362537689994310959382356725489090489075081854423210302930746424135849 : Int) * 655152085482319622965393291657100741350101158988821543366213425780905186039119988077025240961799078907516027829935378601 = (3088067683476921850336119654578201811929152362537689994310959382356725489090489075081854423210302930746424135849 : Int) * 655152085482319622965393291657100741350101158988821543366213425780905186039119988077025240961799078907516027829935378601 := rfl
  have hBridge19 : (q11EdgeS003G014082F02LogP4 * (q11EdgeS003G014082F02LogY ^ 2)) = q11EdgeS003G014082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G014082F02LogY ^ 2) 4 q11EdgeS003G014082F02LogP4 q11EdgeS003G014082F02LogP5 q11EdgeS003G014082F02LogP4_exact hBridge19
theorem q11EdgeS003G014082F02LogP6_exact : (q11EdgeS003G014082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G014082F02LogP6 := by
  have hBridge1 : q11EdgeS003G014082F02LogP6 = N3.frac (61323110092236383018666662927249414892129822184691747785806716404039500092295203018739814936205372421964311750644372506082340031645681) (602019492597332474542349135737818892620376190840226832698215321662449501222260748262091246067885032412385600581494304089337264099123267255617521) := rfl
  have hBridge2 : q11EdgeS003G014082F02LogP5 = N3.frac (3088067683476921850336119654578201811929152362537689994310959382356725489090489075081854423210302930746424135849) (655152085482319622965393291657100741350101158988821543366213425780905186039119988077025240961799078907516027829935378601) := rfl
  have hBridge3 : q11EdgeS003G014082F02LogY = N3.frac (-140918717187) (958592910589) := rfl
  have hInt4 : (958592910589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (958592910589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (918900368231490548326921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-140918717187 : Int) * (-140918717187 : Int) * (918900368231490548326921 : Int) = (19858084853629689192969 : Int) * 958592910589 * 958592910589 := rfl
  have hBridge8 : (q11EdgeS003G014082F02LogY * q11EdgeS003G014082F02LogY) = N3.frac (19858084853629689192969) (918900368231490548326921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G014082F02LogY ^ 2) = (q11EdgeS003G014082F02LogY * q11EdgeS003G014082F02LogY) := pow_two q11EdgeS003G014082F02LogY
  have hBridge10 : (q11EdgeS003G014082F02LogY ^ 2) = N3.frac (19858084853629689192969) (918900368231490548326921) := hBridge9.trans hBridge8
  have hInt11 : (655152085482319622965393291657100741350101158988821543366213425780905186039119988077025240961799078907516027829935378601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (918900368231490548326921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (602019492597332474542349135737818892620376190840226832698215321662449501222260748262091246067885032412385600581494304089337264099123267255617521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3088067683476921850336119654578201811929152362537689994310959382356725489090489075081854423210302930746424135849 : Int) * (19858084853629689192969 : Int) * (602019492597332474542349135737818892620376190840226832698215321662449501222260748262091246067885032412385600581494304089337264099123267255617521 : Int) = (61323110092236383018666662927249414892129822184691747785806716404039500092295203018739814936205372421964311750644372506082340031645681 : Int) * 655152085482319622965393291657100741350101158988821543366213425780905186039119988077025240961799078907516027829935378601 * 918900368231490548326921 := rfl
  have hBridge15 : (q11EdgeS003G014082F02LogP5 * (q11EdgeS003G014082F02LogY ^ 2)) = N3.frac (61323110092236383018666662927249414892129822184691747785806716404039500092295203018739814936205372421964311750644372506082340031645681) (602019492597332474542349135737818892620376190840226832698215321662449501222260748262091246067885032412385600581494304089337264099123267255617521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (602019492597332474542349135737818892620376190840226832698215321662449501222260748262091246067885032412385600581494304089337264099123267255617521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (602019492597332474542349135737818892620376190840226832698215321662449501222260748262091246067885032412385600581494304089337264099123267255617521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (61323110092236383018666662927249414892129822184691747785806716404039500092295203018739814936205372421964311750644372506082340031645681 : Int) * 602019492597332474542349135737818892620376190840226832698215321662449501222260748262091246067885032412385600581494304089337264099123267255617521 = (61323110092236383018666662927249414892129822184691747785806716404039500092295203018739814936205372421964311750644372506082340031645681 : Int) * 602019492597332474542349135737818892620376190840226832698215321662449501222260748262091246067885032412385600581494304089337264099123267255617521 := rfl
  have hBridge19 : (q11EdgeS003G014082F02LogP5 * (q11EdgeS003G014082F02LogY ^ 2)) = q11EdgeS003G014082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G014082F02LogY ^ 2) 5 q11EdgeS003G014082F02LogP5 q11EdgeS003G014082F02LogP6 q11EdgeS003G014082F02LogP5_exact hBridge19
def q11EdgeS003G014082F02LogPositive : QI := ⟨((3484988391717 : Rat) / 1099511627776), ((3484988391787 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G014082F02LogPositive_exact : logPos q11EdgeS003G014082F02LogArgument q11EdgeS003G014082F02LogK = q11EdgeS003G014082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G014082F02LogArgument q11EdgeS003G014082F02LogK q11EdgeS003G014082F02LogDown q11EdgeS003G014082F02LogUp q11EdgeS003G014082F02LogY q11EdgeS003G014082F02LogH0 q11EdgeS003G014082F02LogP6 q11EdgeS003G014082F02LogPositive
    q11EdgeS003G014082F02LogDown_exact q11EdgeS003G014082F02LogUp_exact q11EdgeS003G014082F02LogY_exact q11EdgeS003G014082F02LogH0_exact q11EdgeS003G014082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G014082F02LogDown = N3.frac (408837096701) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G014082F02LogUp = N3.frac (817674193403) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G014082F02LogY = N3.frac (-140918717187) (958592910589) := rfl
  have hBridge7 : q11EdgeS003G014082F02LogH0 = N3.frac (254074464198500379549787654415737698427166233840005445909125607535744706484390760399740057254779120667770779898059002577132) (252233552910693054841676417287983785419788946210696294195992168925648496625061195409654717770292645379393670714525120761385) := rfl
  have hBridge8 : q11EdgeS003G014082F02LogP6 = N3.frac (61323110092236383018666662927249414892129822184691747785806716404039500092295203018739814936205372421964311750644372506082340031645681) (602019492597332474542349135737818892620376190840226832698215321662449501222260748262091246067885032412385600581494304089337264099123267255617521) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (408837096701 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 408837096700 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G014082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (958592910589 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 958592910588 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-140918717187 : Int) * 1 < (0 : Int) * 958592910589 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 140918717186 rfl
  have hBridge16 : q11EdgeS003G014082F02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G014082F02LogY) = N3.frac (140918717187) (958592910589) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-140918717187) (958592910589))
  have hInt18 : (958592910589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (252233552910693054841676417287983785419788946210696294195992168925648496625061195409654717770292645379393670714525120761385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (241789295632865788221870395428210094680993507146200523097652360829088353514149554747980602098940167252533400974281286829612758908805765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-140918717187 : Int) * (254074464198500379549787654415737698427166233840005445909125607535744706484390760399740057254779120667770779898059002577132 : Int) * (241789295632865788221870395428210094680993507146200523097652360829088353514149554747980602098940167252533400974281286829612758908805765 : Int) = (-35803847564827031615288684858515432446632133224335636438607897590789164286506186594766848196601406509534137118197001274406168461567684 : Int) * 958592910589 * 252233552910693054841676417287983785419788946210696294195992168925648496625061195409654717770292645379393670714525120761385 := rfl
  have hBridge22 : (q11EdgeS003G014082F02LogY * q11EdgeS003G014082F02LogH0) = N3.frac (-35803847564827031615288684858515432446632133224335636438607897590789164286506186594766848196601406509534137118197001274406168461567684) (241789295632865788221870395428210094680993507146200523097652360829088353514149554747980602098940167252533400974281286829612758908805765) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (241789295632865788221870395428210094680993507146200523097652360829088353514149554747980602098940167252533400974281286829612758908805765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (241789295632865788221870395428210094680993507146200523097652360829088353514149554747980602098940167252533400974281286829612758908805765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-35803847564827031615288684858515432446632133224335636438607897590789164286506186594766848196601406509534137118197001274406168461567684 : Int) * (241789295632865788221870395428210094680993507146200523097652360829088353514149554747980602098940167252533400974281286829612758908805765 : Int) = (-71607695129654063230577369717030864893264266448671272877215795181578328573012373189533696393202813019068274236394002548812336923135368 : Int) * 1 * 241789295632865788221870395428210094680993507146200523097652360829088353514149554747980602098940167252533400974281286829612758908805765 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G014082F02LogY * q11EdgeS003G014082F02LogH0)) = N3.frac (-71607695129654063230577369717030864893264266448671272877215795181578328573012373189533696393202813019068274236394002548812336923135368) (241789295632865788221870395428210094680993507146200523097652360829088353514149554747980602098940167252533400974281286829612758908805765) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (958592910589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (602019492597332474542349135737818892620376190840226832698215321662449501222260748262091246067885032412385600581494304089337264099123267255617521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (577091617640189876148880203768344450279519265825649961021158981458242329563878243675247070980111714699617316994407435847922853072836749761653717715934829869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (140918717187 : Int) * (61323110092236383018666662927249414892129822184691747785806716404039500092295203018739814936205372421964311750644372506082340031645681 : Int) * (577091617640189876148880203768344450279519265825649961021158981458242329563878243675247070980111714699617316994407435847922853072836749761653717715934829869 : Int) = (8641574008115124342959296814870117852995268524533174887000830121585955937883008111914544642131843323280798074596155194197695712254646351029019347 : Int) * 958592910589 * 602019492597332474542349135737818892620376190840226832698215321662449501222260748262091246067885032412385600581494304089337264099123267255617521 := rfl
  have hBridge32 : ((-q11EdgeS003G014082F02LogY) * q11EdgeS003G014082F02LogP6) = N3.frac (8641574008115124342959296814870117852995268524533174887000830121585955937883008111914544642131843323280798074596155194197695712254646351029019347) (577091617640189876148880203768344450279519265825649961021158981458242329563878243675247070980111714699617316994407435847922853072836749761653717715934829869) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (958592910589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (958592910589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (918900368231490548326921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-140918717187 : Int) * (-140918717187 : Int) * (918900368231490548326921 : Int) = (19858084853629689192969 : Int) * 958592910589 * 958592910589 := rfl
  have hBridge37 : (q11EdgeS003G014082F02LogY * q11EdgeS003G014082F02LogY) = N3.frac (19858084853629689192969) (918900368231490548326921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G014082F02LogY ^ 2) = (q11EdgeS003G014082F02LogY * q11EdgeS003G014082F02LogY) := pow_two q11EdgeS003G014082F02LogY
  have hBridge39 : (q11EdgeS003G014082F02LogY ^ 2) = N3.frac (19858084853629689192969) (918900368231490548326921) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (918900368231490548326921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (918900368231490548326921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 918900368231490548326921 - (19858084853629689192969 : Int) * 1) * (918900368231490548326921 : Int) = (899042283377860859133952 : Int) * 1 * 918900368231490548326921 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G014082F02LogY ^ 2)) = N3.frac (899042283377860859133952) (918900368231490548326921) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (577091617640189876148880203768344450279519265825649961021158981458242329563878243675247070980111714699617316994407435847922853072836749761653717715934829869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (918900368231490548326921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (564620260888561815721591288139564764656404368285527452591953301125453196281314532435294110888863895660165450767988172721084687926418479016111772229622038528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (899042283377860859133952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (8641574008115124342959296814870117852995268524533174887000830121585955937883008111914544642131843323280798074596155194197695712254646351029019347 : Int) * 918900368231490548326921 * (564620260888561815721591288139564764656404368285527452591953301125453196281314532435294110888863895660165450767988172721084687926418479016111772229622038528 : Int) = (8641574008115124342959296814870117852995268524533174887000830121585955937883008111914544642131843323280798074596155194197695712254646351029019347 : Int) * 577091617640189876148880203768344450279519265825649961021158981458242329563878243675247070980111714699617316994407435847922853072836749761653717715934829869 * (899042283377860859133952 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G014082F02LogY) * q11EdgeS003G014082F02LogP6) / ((1 : Rat) - (q11EdgeS003G014082F02LogY ^ 2))) = N3.frac (8641574008115124342959296814870117852995268524533174887000830121585955937883008111914544642131843323280798074596155194197695712254646351029019347) (564620260888561815721591288139564764656404368285527452591953301125453196281314532435294110888863895660165450767988172721084687926418479016111772229622038528) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (564620260888561815721591288139564764656404368285527452591953301125453196281314532435294110888863895660165450767988172721084687926418479016111772229622038528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (282310130444280907860795644069782382328202184142763726295976650562726598140657266217647055444431947830082725383994086360542343963209239508055886114811019264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (8641574008115124342959296814870117852995268524533174887000830121585955937883008111914544642131843323280798074596155194197695712254646351029019347 : Int) * (282310130444280907860795644069782382328202184142763726295976650562726598140657266217647055444431947830082725383994086360542343963209239508055886114811019264 : Int) = (8641574008115124342959296814870117852995268524533174887000830121585955937883008111914544642131843323280798074596155194197695712254646351029019347 : Int) * 1 * 564620260888561815721591288139564764656404368285527452591953301125453196281314532435294110888863895660165450767988172721084687926418479016111772229622038528 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G014082F02LogY) * q11EdgeS003G014082F02LogP6) / ((1 : Rat) - (q11EdgeS003G014082F02LogY ^ 2)))) = N3.frac (8641574008115124342959296814870117852995268524533174887000830121585955937883008111914544642131843323280798074596155194197695712254646351029019347) (282310130444280907860795644069782382328202184142763726295976650562726598140657266217647055444431947830082725383994086360542343963209239508055886114811019264) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge61 : (q11EdgeS003G014082F02LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS003G014082F02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G014082F02LogK : Rat) = N3.frac (5) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G014082F02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((817674193403 : Int) * 549755813888 - (408837096701 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS003G014082F02LogUp - q11EdgeS003G014082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (817674193402 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (408837096701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (817674193402 : Int) = (1 : Int) * 1099511627776 * (408837096701 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G014082F02LogUp - q11EdgeS003G014082F02LogDown) / q11EdgeS003G014082F02LogDown) = N3.frac (1) (817674193402) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (241789295632865788221870395428210094680993507146200523097652360829088353514149554747980602098940167252533400974281286829612758908805765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (282310130444280907860795644069782382328202184142763726295976650562726598140657266217647055444431947830082725383994086360542343963209239508055886114811019264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (9880854565549831775127847542442383381487076444996730420359182769695430934923004317617646940555118174052895388439793022618982038712323382781956014018385674240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-71607695129654063230577369717030864893264266448671272877215795181578328573012373189533696393202813019068274236394002548812336923135368 : Int) * 282310130444280907860795644069782382328202184142763726295976650562726598140657266217647055444431947830082725383994086360542343963209239508055886114811019264 - (8641574008115124342959296814870117852995268524533174887000830121585955937883008111914544642131843323280798074596155194197695712254646351029019347 : Int) * 241789295632865788221870395428210094680993507146200523097652360829088353514149554747980602098940167252533400974281286829612758908805765) * (9880854565549831775127847542442383381487076444996730420359182769695430934923004317617646940555118174052895388439793022618982038712323382781956014018385674240 : Int) = (-2926288442883814872526657922989402380347955342888980804382770611092627068061564575376443735317547627963273524961262952207851916433132316008776316890058441433 : Int) * 241789295632865788221870395428210094680993507146200523097652360829088353514149554747980602098940167252533400974281286829612758908805765 * 282310130444280907860795644069782382328202184142763726295976650562726598140657266217647055444431947830082725383994086360542343963209239508055886114811019264 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G014082F02LogY * q11EdgeS003G014082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G014082F02LogY) * q11EdgeS003G014082F02LogP6) / ((1 : Rat) - (q11EdgeS003G014082F02LogY ^ 2))))) = N3.frac (-2926288442883814872526657922989402380347955342888980804382770611092627068061564575376443735317547627963273524961262952207851916433132316008776316890058441433) (9880854565549831775127847542442383381487076444996730420359182769695430934923004317617646940555118174052895388439793022618982038712323382781956014018385674240) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G014082F02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (9880854565549831775127847542442383381487076444996730420359182769695430934923004317617646940555118174052895388439793022618982038712323382781956014018385674240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (188462344466206202986294699524734180097333458805021866233047156709583872507534109451630533991911281090791614311977253391627922796484439521445389061324800000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-2926288442883814872526657922989402380347955342888980804382770611092627068061564575376443735317547627963273524961262952207851916433132316008776316890058441433 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 9880854565549831775127847542442383381487076444996730420359182769695430934923004317617646940555118174052895388439793022618982038712323382781956014018385674240) * (188462344466206202986294699524734180097333458805021866233047156709583872507534109451630533991911281090791614311977253391627922796484439521445389061324800000000000000000000 : Int) = (597346190934845565501223348710274585168184621635230294112782916877919299132222573329527167484048703360315127949985800950537256264047136133761929649894647643972740086475083 : Int) * 9880854565549831775127847542442383381487076444996730420359182769695430934923004317617646940555118174052895388439793022618982038712323382781956014018385674240 * 200000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G014082F02LogY * q11EdgeS003G014082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G014082F02LogY) * q11EdgeS003G014082F02LogP6) / ((1 : Rat) - (q11EdgeS003G014082F02LogY ^ 2))))) + ((q11EdgeS003G014082F02LogK : Rat) * L2.lo)) = N3.frac (597346190934845565501223348710274585168184621635230294112782916877919299132222573329527167484048703360315127949985800950537256264047136133761929649894647643972740086475083) (188462344466206202986294699524734180097333458805021866233047156709583872507534109451630533991911281090791614311977253391627922796484439521445389061324800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (241789295632865788221870395428210094680993507146200523097652360829088353514149554747980602098940167252533400974281286829612758908805765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (282310130444280907860795644069782382328202184142763726295976650562726598140657266217647055444431947830082725383994086360542343963209239508055886114811019264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (9880854565549831775127847542442383381487076444996730420359182769695430934923004317617646940555118174052895388439793022618982038712323382781956014018385674240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-71607695129654063230577369717030864893264266448671272877215795181578328573012373189533696393202813019068274236394002548812336923135368 : Int) * 282310130444280907860795644069782382328202184142763726295976650562726598140657266217647055444431947830082725383994086360542343963209239508055886114811019264 + (8641574008115124342959296814870117852995268524533174887000830121585955937883008111914544642131843323280798074596155194197695712254646351029019347 : Int) * 241789295632865788221870395428210094680993507146200523097652360829088353514149554747980602098940167252533400974281286829612758908805765) * (9880854565549831775127847542442383381487076444996730420359182769695430934923004317617646940555118174052895388439793022618982038712323382781956014018385674240 : Int) = (-2926288442278904691958599218982251603307047093179312007665448369002568959550547659724633167483529503014044492331607086986121052839293616150951072318027087143 : Int) * 241789295632865788221870395428210094680993507146200523097652360829088353514149554747980602098940167252533400974281286829612758908805765 * 282310130444280907860795644069782382328202184142763726295976650562726598140657266217647055444431947830082725383994086360542343963209239508055886114811019264 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G014082F02LogY * q11EdgeS003G014082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G014082F02LogY) * q11EdgeS003G014082F02LogP6) / ((1 : Rat) - (q11EdgeS003G014082F02LogY ^ 2))))) = N3.frac (-2926288442278904691958599218982251603307047093179312007665448369002568959550547659724633167483529503014044492331607086986121052839293616150951072318027087143) (9880854565549831775127847542442383381487076444996730420359182769695430934923004317617646940555118174052895388439793022618982038712323382781956014018385674240) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (9880854565549831775127847542442383381487076444996730420359182769695430934923004317617646940555118174052895388439793022618982038712323382781956014018385674240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (817674193402 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (9880854565549831775127847542442383381487076444996730420359182769695430934923004317617646940555118174052895388439793022618982038712323382781956014018385674240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-2926288442278904691958599218982251603307047093179312007665448369002568959550547659724633167483529503014044492331607086986121052839293616150951072318027087143 : Int) * 817674193402 + (1 : Int) * 9880854565549831775127847542442383381487076444996730420359182769695430934923004317617646940555118174052895388439793022618982038712323382781956014018385674240) * (9880854565549831775127847542442383381487076444996730420359182769695430934923004317617646940555118174052895388439793022618982038712323382781956014018385674240 : Int) = (-2926288442266820594594049003032634784801566362736002269006757186022350667138758558065430153538563240229377298445231510196800992748669821836971105399146954023 : Int) * 9880854565549831775127847542442383381487076444996730420359182769695430934923004317617646940555118174052895388439793022618982038712323382781956014018385674240 * 817674193402 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G014082F02LogY * q11EdgeS003G014082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G014082F02LogY) * q11EdgeS003G014082F02LogP6) / ((1 : Rat) - (q11EdgeS003G014082F02LogY ^ 2))))) + ((q11EdgeS003G014082F02LogUp - q11EdgeS003G014082F02LogDown) / q11EdgeS003G014082F02LogDown)) = N3.frac (-2926288442266820594594049003032634784801566362736002269006757186022350667138758558065430153538563240229377298445231510196800992748669821836971105399146954023) (9880854565549831775127847542442383381487076444996730420359182769695430934923004317617646940555118174052895388439793022618982038712323382781956014018385674240) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G014082F02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (9880854565549831775127847542442383381487076444996730420359182769695430934923004317617646940555118174052895388439793022618982038712323382781956014018385674240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (188462344466206202986294699524734180097333458805021866233047156709583872507534109451630533991911281090791614311977253391627922796484439521445389061324800000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-2926288442266820594594049003032634784801566362736002269006757186022350667138758558065430153538563240229377298445231510196800992748669821836971105399146954023 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 9880854565549831775127847542442383381487076444996730420359182769695430934923004317617646940555118174052895388439793022618982038712323382781956014018385674240) * (188462344466206202986294699524734180097333458805021866233047156709583872507534109451630533991911281090791614311977253391627922796484439521445389061324800000000000000000000 : Int) = (597346190946613797426844633057513445382838174985014963078760562891088779513703780817768186474634019242463574247036411166321622883665770534795333460099594244389110098187957 : Int) * 9880854565549831775127847542442383381487076444996730420359182769695430934923004317617646940555118174052895388439793022618982038712323382781956014018385674240 * 100000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G014082F02LogY * q11EdgeS003G014082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G014082F02LogY) * q11EdgeS003G014082F02LogP6) / ((1 : Rat) - (q11EdgeS003G014082F02LogY ^ 2))))) + ((q11EdgeS003G014082F02LogUp - q11EdgeS003G014082F02LogDown) / q11EdgeS003G014082F02LogDown)) + ((q11EdgeS003G014082F02LogK : Rat) * L2.hi)) = N3.frac (597346190946613797426844633057513445382838174985014963078760562891088779513703780817768186474634019242463574247036411166321622883665770534795333460099594244389110098187957) (188462344466206202986294699524734180097333458805021866233047156709583872507534109451630533991911281090791614311977253391627922796484439521445389061324800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (188462344466206202986294699524734180097333458805021866233047156709583872507534109451630533991911281090791614311977253391627922796484439521445389061324800000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (3484988391717 : Int) * 188462344466206202986294699524734180097333458805021866233047156709583872507534109451630533991911281090791614311977253391627922796484439521445389061324800000000000000000000 ≤ (597346190934845565501223348710274585168184621635230294112782916877919299132222573329527167484048703360315127949985800950537256264047136133761929649894647643972740086475083 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 66132681728905970066544794849058939876701302048254888213986970483037790922196505040172971015265953118834131635968477625571126565526983742802780567749167851185511394705408 rfl
  have hInt115 : (597346190934845565501223348710274585168184621635230294112782916877919299132222573329527167484048703360315127949985800950537256264047136133761929649894647643972740086475083 : Int) * 1099511627776 < ((3484988391717 : Int)+1) * 188462344466206202986294699524734180097333458805021866233047156709583872507534109451630533991911281090791614311977253391627922796484439521445389061324800000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 122329662737300232919749904675675240220632156756766978019060186226546081585337604411457562976645327971957482676008775766056796230957455778642608493575632148814488605294591 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G014082F02LogY * q11EdgeS003G014082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G014082F02LogY) * q11EdgeS003G014082F02LogP6) / ((1 : Rat) - (q11EdgeS003G014082F02LogY ^ 2))))) + ((q11EdgeS003G014082F02LogK : Rat) * L2.lo))) = N3.frac (3484988391717) 1099511627776 := root129_rdn_cert (3484988391717 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (188462344466206202986294699524734180097333458805021866233047156709583872507534109451630533991911281090791614311977253391627922796484439521445389061324800000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((3484988391787 : Int)-1) * 188462344466206202986294699524734180097333458805021866233047156709583872507534109451630533991911281090791614311977253391627922796484439521445389061324800000000000000000000 < (597346190946613797426844633057513445382838174985014963078760562891088779513703780817768186474634019242463574247036411166321622883665770534795333460099594244389110098187957 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1538754146027276756559333339053724684891518373138449302425264728250479252226122229055210157571125993648810320701544153287780230569256671432332127298398786719789069893631 rfl
  have hInt119 : (597346190946613797426844633057513445382838174985014963078760562891088779513703780817768186474634019242463574247036411166321622883665770534795333460099594244389110098187957 : Int) * 1099511627776 ≤ (3484988391787 : Int) * 188462344466206202986294699524734180097333458805021866233047156709583872507534109451630533991911281090791614311977253391627922796484439521445389061324800000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 186923590320178926229735366185680455412441940431883416930621891981333393255307987222575323834340155097142803991275709238340142565915182850013056934026401213280210930106368 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G014082F02LogY * q11EdgeS003G014082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G014082F02LogY) * q11EdgeS003G014082F02LogP6) / ((1 : Rat) - (q11EdgeS003G014082F02LogY ^ 2))))) + ((q11EdgeS003G014082F02LogUp - q11EdgeS003G014082F02LogDown) / q11EdgeS003G014082F02LogDown)) + ((q11EdgeS003G014082F02LogK : Rat) * L2.hi))) = N3.frac (3484988391787) 1099511627776 := root129_rup_cert (3484988391787 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G014082F02LogPositive.lo = N3.frac (3484988391717) (1099511627776) := rfl
  have hBridge122 : q11EdgeS003G014082F02LogPositive.hi = N3.frac (3484988391787) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (3484988391717 : Int) * 1099511627776 = (3484988391717 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G014082F02LogY * q11EdgeS003G014082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G014082F02LogY) * q11EdgeS003G014082F02LogP6) / ((1 : Rat) - (q11EdgeS003G014082F02LogY ^ 2))))) + ((q11EdgeS003G014082F02LogK : Rat) * L2.lo))) = q11EdgeS003G014082F02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (3484988391787 : Int) * 1099511627776 = (3484988391787 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G014082F02LogY * q11EdgeS003G014082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G014082F02LogY) * q11EdgeS003G014082F02LogP6) / ((1 : Rat) - (q11EdgeS003G014082F02LogY ^ 2))))) + ((q11EdgeS003G014082F02LogUp - q11EdgeS003G014082F02LogDown) / q11EdgeS003G014082F02LogDown)) + ((q11EdgeS003G014082F02LogK : Rat) * L2.hi))) = q11EdgeS003G014082F02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G014082F02LogValue : QI := ⟨((3484988391717 : Rat) / 1099511627776), ((3484988391787 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G014082F02LogValue_exact : logI q11EdgeS003G014082F02LogArgument = q11EdgeS003G014082F02LogValue := by
  refine q11LogI082_exact q11EdgeS003G014082F02LogArgument q11EdgeS003G014082F02LogK q11EdgeS003G014082F02LogPositive q11EdgeS003G014082F02LogValue q11EdgeS003G014082F02LogK_exact q11EdgeS003G014082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G014082F02LogArgument = N3.frac (978896660808813618295144343686743617952521) (41134517178198439669195625315838025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (41134517178198439669195625315838025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 41134517178198439669195625315838024999999 rfl
  have hInt7 : (0 : Int) * 41134517178198439669195625315838025000000 < (978896660808813618295144343686743617952521 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 978896660808813618295144343686743617952520 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G014082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G014082F02LogPositive.lo = N3.frac (3484988391717) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G014082F02LogPositive.hi = N3.frac (3484988391787) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G014082F02LogValue.lo = N3.frac (3484988391717) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G014082F02LogValue.hi = N3.frac (3484988391787) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3484988391717 : Int) * 1099511627776 = (3484988391717 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G014082F02LogPositive.lo = q11EdgeS003G014082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3484988391787 : Int) * 1099511627776 = (3484988391787 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G014082F02LogPositive.hi = q11EdgeS003G014082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G014082F02AtanMagnitude : Rat := ((987898121944171985789 : Rat) / 54350358490000000000)
def q11EdgeS003G014082F02AtanReduced : Rat := ((54350358490000000000 : Rat) / 987898121944171985789)
def q11EdgeS003G014082F02AtanRatio : Rat := ((54350358490000000000 : Rat) / 987898121944171985789)
def q11EdgeS003G014082F02AtanDown : Rat := ((60490904685 : Rat) / 1099511627776)
def q11EdgeS003G014082F02AtanUp : Rat := ((30245452343 : Rat) / 549755813888)
def q11EdgeS003G014082F02AtanIndex : Nat := 0
theorem q11EdgeS003G014082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G014082F02AtanArgument = q11EdgeS003G014082F02AtanMagnitude := by
  have hBridge1 : q11EdgeS003G014082F02AtanArgument = N3.frac (987898121944171985789) (54350358490000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (54350358490000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54350358489999999999 rfl
  have hInt5 : (0 : Int) * 54350358490000000000 ≤ (987898121944171985789 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 987898121944171985789 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G014082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G014082F02AtanMagnitude = N3.frac (987898121944171985789) (54350358490000000000) := rfl
  have hInt8 : (54350358490000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (54350358490000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (987898121944171985789 : Int) * 54350358490000000000 = (987898121944171985789 : Int) * 54350358490000000000 := rfl
  have hBridge11 : q11EdgeS003G014082F02AtanArgument = q11EdgeS003G014082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G014082F02AtanReduced_exact : q11AtanPArg082 q11EdgeS003G014082F02AtanMagnitude = q11EdgeS003G014082F02AtanReduced := by
  have hBridge1 : q11EdgeS003G014082F02AtanMagnitude = N3.frac (987898121944171985789) (54350358490000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (54350358490000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54350358489999999999 rfl
  have hInt5 : (1 : Int) * 54350358490000000000 < (987898121944171985789 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 933547763454171985788 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G014082F02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (54350358490000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (987898121944171985789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (987898121944171985789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 54350358490000000000 * (987898121944171985789 : Int) = (54350358490000000000 : Int) * 1 * (987898121944171985789 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G014082F02AtanMagnitude) = N3.frac (54350358490000000000) (987898121944171985789) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G014082F02AtanReduced = N3.frac (54350358490000000000) (987898121944171985789) := rfl
  have hInt14 : (987898121944171985789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (987898121944171985789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (54350358490000000000 : Int) * 987898121944171985789 = (54350358490000000000 : Int) * 987898121944171985789 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G014082F02AtanMagnitude) = q11EdgeS003G014082F02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G014082F02AtanIndex_exact : atIdx q11EdgeS003G014082F02AtanReduced = q11EdgeS003G014082F02AtanIndex := by
  have hBridge1 : q11EdgeS003G014082F02AtanReduced = N3.frac (54350358490000000000) (987898121944171985789) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (987898121944171985789 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 987898121944171985788 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (54350358490000000000 : Int) * 8 < (1 : Int) * 987898121944171985789 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 553095254024171985788 rfl
  have hBridge13 : q11EdgeS003G014082F02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS003G014082F02AtanIndex]
theorem q11EdgeS003G014082F02AtanRatio_exact : (q11EdgeS003G014082F02AtanReduced - (q11EdgeS003G014082F02AtanIndex : Rat) / 4) / (1 + q11EdgeS003G014082F02AtanReduced * ((q11EdgeS003G014082F02AtanIndex : Rat) / 4)) = q11EdgeS003G014082F02AtanRatio := by
  have hBridge1 : q11EdgeS003G014082F02AtanReduced = N3.frac (54350358490000000000) (987898121944171985789) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS003G014082F02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS003G014082F02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS003G014082F02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G014082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (987898121944171985789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (987898121944171985789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((54350358490000000000 : Int) * 1 - (0 : Int) * 987898121944171985789) * (987898121944171985789 : Int) = (54350358490000000000 : Int) * 987898121944171985789 * 1 := rfl
  have hBridge16 : (q11EdgeS003G014082F02AtanReduced - ((q11EdgeS003G014082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (54350358490000000000) (987898121944171985789) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (987898121944171985789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (54350358490000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 987898121944171985789 * 1 := rfl
  have hBridge22 : (q11EdgeS003G014082F02AtanReduced * ((q11EdgeS003G014082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G014082F02AtanReduced * ((q11EdgeS003G014082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (987898121944171985789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (987898121944171985789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (54350358490000000000 : Int) * 1 * (987898121944171985789 : Int) = (54350358490000000000 : Int) * 987898121944171985789 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G014082F02AtanReduced - ((q11EdgeS003G014082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G014082F02AtanReduced * ((q11EdgeS003G014082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (54350358490000000000) (987898121944171985789) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G014082F02AtanRatio = N3.frac (54350358490000000000) (987898121944171985789) := rfl
  have hInt35 : (987898121944171985789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (987898121944171985789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (54350358490000000000 : Int) * 987898121944171985789 = (54350358490000000000 : Int) * 987898121944171985789 := rfl
  have hBridge38 : ((q11EdgeS003G014082F02AtanReduced - ((q11EdgeS003G014082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G014082F02AtanReduced * ((q11EdgeS003G014082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G014082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G014082F02AtanDown_exact : rdn q11EdgeS003G014082F02AtanRatio = q11EdgeS003G014082F02AtanDown := by
  have hBridge1 : q11EdgeS003G014082F02AtanRatio = N3.frac (54350358490000000000) (987898121944171985789) := rfl
  have hInt2 : 0 < (987898121944171985789 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (60490904685 : Int) * 987898121944171985789 ≤ (54350358490000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 533626934630426478535 rfl
  have hInt4 : (54350358490000000000 : Int) * 1099511627776 < ((60490904685 : Int)+1) * 987898121944171985789 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 454271187313745507253 rfl
  have hBridge5 : (rdn q11EdgeS003G014082F02AtanRatio) = N3.frac (60490904685) 1099511627776 := root129_rdn_cert (60490904685 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G014082F02AtanDown = N3.frac (60490904685) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (60490904685 : Int) * 1099511627776 = (60490904685 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G014082F02AtanRatio) = q11EdgeS003G014082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G014082F02AtanUp_exact : rup q11EdgeS003G014082F02AtanRatio = q11EdgeS003G014082F02AtanUp := by
  have hBridge1 : q11EdgeS003G014082F02AtanRatio = N3.frac (54350358490000000000) (987898121944171985789) := rfl
  have hInt2 : 0 < (987898121944171985789 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((60490904686 : Int)-1) * 987898121944171985789 < (54350358490000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 533626934630426478534 rfl
  have hInt4 : (54350358490000000000 : Int) * 1099511627776 ≤ (60490904686 : Int) * 987898121944171985789 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 454271187313745507254 rfl
  have hBridge5 : (rup q11EdgeS003G014082F02AtanRatio) = N3.frac (60490904686) 1099511627776 := root129_rup_cert (60490904686 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G014082F02AtanUp = N3.frac (30245452343) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (60490904686 : Int) * 549755813888 = (30245452343 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G014082F02AtanRatio) = q11EdgeS003G014082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G014082F02AtanH0 : Rat := ((198632996147019425561988145959597966493185175657758275177941711724629833188493328401040567607287357382422066309883229722177 : Rat) / (77 * 2 ^ 400))
def q11EdgeS003G014082F02AtanH1 : Rat := ((164172955730020711505938480610960565874264917466117550467305282678138502272061179934014108244639157 : Rat) / (231 * 2 ^ 320))
def q11EdgeS003G014082F02AtanH2 : Rat := ((135753782788658812625165799227483689099618084827758079626704129251572677877 : Rat) / (385 * 2 ^ 240))
def q11EdgeS003G014082F02AtanH3 : Rat := ((16038765035338662019213097418556096743103733416311 : Rat) / (77 * 2 ^ 160))
def q11EdgeS003G014082F02AtanH4 : Rat := ((13265251669814433127224911 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G014082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G014082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G014082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G014082F02AtanP1 : Rat := ((3659149549609754949225 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G014082F02AtanP2 : Rat := ((13389375426409272496286154397154382328100625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G014082F02AtanP3 : Rat := ((48993727061101410077488234712333978054750352876325358887565765625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G014082F02AtanP4 : Rat := ((179275374309332487684790527874817762408969738305013355438854014907626019027520125390625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G014082F02AtanP5 : Rat := ((655995405160114205562129214704493729905041223347247100457794321834644331637402581708943335513351180166015625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G014082F02AtanP6 : Rat := ((2400385291337700613036397147873409711950387102895066773245328326559170509652184951675214127731055311657439407517425809492431640625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G014082F02AtanH6_exact : hsum (-q11EdgeS003G014082F02AtanDown ^ 2) 6 0 = q11EdgeS003G014082F02AtanH6 := by
  have hBridge1 : q11EdgeS003G014082F02AtanDown = N3.frac (60490904685) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (60490904685 : Int) * (60490904685 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3659149549609754949225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G014082F02AtanDown * q11EdgeS003G014082F02AtanDown) = N3.frac (3659149549609754949225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082F02AtanDown ^ 2) = (q11EdgeS003G014082F02AtanDown * q11EdgeS003G014082F02AtanDown) := pow_two q11EdgeS003G014082F02AtanDown
  have hBridge8 : (q11EdgeS003G014082F02AtanDown ^ 2) = N3.frac (3659149549609754949225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G014082F02AtanDown ^ 2)) = N3.frac (-3659149549609754949225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3659149549609754949225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G014082F02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G014082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G014082F02AtanH5_exact : hsum (-q11EdgeS003G014082F02AtanDown ^ 2) 5 1 = q11EdgeS003G014082F02AtanH5 := by
  have hBridge1 : q11EdgeS003G014082F02AtanDown = N3.frac (60490904685) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (60490904685 : Int) * (60490904685 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3659149549609754949225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G014082F02AtanDown * q11EdgeS003G014082F02AtanDown) = N3.frac (3659149549609754949225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082F02AtanDown ^ 2) = (q11EdgeS003G014082F02AtanDown * q11EdgeS003G014082F02AtanDown) := pow_two q11EdgeS003G014082F02AtanDown
  have hBridge8 : (q11EdgeS003G014082F02AtanDown ^ 2) = N3.frac (3659149549609754949225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G014082F02AtanDown ^ 2)) = N3.frac (-3659149549609754949225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3659149549609754949225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G014082F02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G014082F02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-3659149549609754949225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G014082F02AtanDown ^ 2)) * q11EdgeS003G014082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G014082F02AtanDown ^ 2)) * q11EdgeS003G014082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G014082F02AtanDown ^ 2)) * q11EdgeS003G014082F02AtanH6)) = q11EdgeS003G014082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G014082F02AtanDown ^ 2) 5 0 q11EdgeS003G014082F02AtanH6 q11EdgeS003G014082F02AtanH5 q11EdgeS003G014082F02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_5bd700a664a12e66 : q11EdgeS003G014082F02AtanH4 = N3.frac (13265251669814433127224911) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G014082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G014082F02AtanH4_exact : hsum (-q11EdgeS003G014082F02AtanDown ^ 2) 4 2 = q11EdgeS003G014082F02AtanH4 := by
  have hBridge1 : q11EdgeS003G014082F02AtanDown = N3.frac (60490904685) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (60490904685 : Int) * (60490904685 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3659149549609754949225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G014082F02AtanDown * q11EdgeS003G014082F02AtanDown) = N3.frac (3659149549609754949225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082F02AtanDown ^ 2) = (q11EdgeS003G014082F02AtanDown * q11EdgeS003G014082F02AtanDown) := pow_two q11EdgeS003G014082F02AtanDown
  have hBridge8 : (q11EdgeS003G014082F02AtanDown ^ 2) = N3.frac (3659149549609754949225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G014082F02AtanDown ^ 2)) = N3.frac (-3659149549609754949225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3659149549609754949225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G014082F02AtanH4 = N3.frac (13265251669814433127224911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5bd700a664a12e66
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G014082F02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3659149549609754949225 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-3659149549609754949225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G014082F02AtanDown ^ 2)) * q11EdgeS003G014082F02AtanH5) = N3.frac (-3659149549609754949225) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-3659149549609754949225 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13265251669814433127224911 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G014082F02AtanDown ^ 2)) * q11EdgeS003G014082F02AtanH5)) = N3.frac (13265251669814433127224911) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13265251669814433127224911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13265251669814433127224911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G014082F02AtanDown ^ 2)) * q11EdgeS003G014082F02AtanH5)) = q11EdgeS003G014082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G014082F02AtanDown ^ 2) 4 1 q11EdgeS003G014082F02AtanH5 q11EdgeS003G014082F02AtanH4 q11EdgeS003G014082F02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_e24694455ae69943 : q11EdgeS003G014082F02AtanH3 = N3.frac (16038765035338662019213097418556096743103733416311) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G014082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G014082F02AtanH3_exact : hsum (-q11EdgeS003G014082F02AtanDown ^ 2) 3 3 = q11EdgeS003G014082F02AtanH3 := by
  have hBridge1 : q11EdgeS003G014082F02AtanDown = N3.frac (60490904685) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (60490904685 : Int) * (60490904685 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3659149549609754949225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G014082F02AtanDown * q11EdgeS003G014082F02AtanDown) = N3.frac (3659149549609754949225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082F02AtanDown ^ 2) = (q11EdgeS003G014082F02AtanDown * q11EdgeS003G014082F02AtanDown) := pow_two q11EdgeS003G014082F02AtanDown
  have hBridge8 : (q11EdgeS003G014082F02AtanDown ^ 2) = N3.frac (3659149549609754949225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G014082F02AtanDown ^ 2)) = N3.frac (-3659149549609754949225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3659149549609754949225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G014082F02AtanH3 = N3.frac (16038765035338662019213097418556096743103733416311) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e24694455ae69943
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G014082F02AtanH4 = N3.frac (13265251669814433127224911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5bd700a664a12e66
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3659149549609754949225 : Int) * (13265251669814433127224911 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-5393282185895725861062248760430924730217793775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G014082F02AtanDown ^ 2)) * q11EdgeS003G014082F02AtanH4) = N3.frac (-5393282185895725861062248760430924730217793775) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-5393282185895725861062248760430924730217793775 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16038765035338662019213097418556096743103733416311 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G014082F02AtanDown ^ 2)) * q11EdgeS003G014082F02AtanH4)) = N3.frac (16038765035338662019213097418556096743103733416311) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16038765035338662019213097418556096743103733416311 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16038765035338662019213097418556096743103733416311 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G014082F02AtanDown ^ 2)) * q11EdgeS003G014082F02AtanH4)) = q11EdgeS003G014082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G014082F02AtanDown ^ 2) 3 2 q11EdgeS003G014082F02AtanH4 q11EdgeS003G014082F02AtanH3 q11EdgeS003G014082F02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_c5ad3fb047f320aa : q11EdgeS003G014082F02AtanH2 = N3.frac (135753782788658812625165799227483689099618084827758079626704129251572677877) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G014082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G014082F02AtanH2_exact : hsum (-q11EdgeS003G014082F02AtanDown ^ 2) 2 4 = q11EdgeS003G014082F02AtanH2 := by
  have hBridge1 : q11EdgeS003G014082F02AtanDown = N3.frac (60490904685) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (60490904685 : Int) * (60490904685 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3659149549609754949225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G014082F02AtanDown * q11EdgeS003G014082F02AtanDown) = N3.frac (3659149549609754949225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082F02AtanDown ^ 2) = (q11EdgeS003G014082F02AtanDown * q11EdgeS003G014082F02AtanDown) := pow_two q11EdgeS003G014082F02AtanDown
  have hBridge8 : (q11EdgeS003G014082F02AtanDown ^ 2) = N3.frac (3659149549609754949225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G014082F02AtanDown ^ 2)) = N3.frac (-3659149549609754949225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3659149549609754949225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G014082F02AtanH2 = N3.frac (135753782788658812625165799227483689099618084827758079626704129251572677877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c5ad3fb047f320aa
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G014082F02AtanH3 = N3.frac (16038765035338662019213097418556096743103733416311) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e24694455ae69943
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-3659149549609754949225 : Int) * (16038765035338662019213097418556096743103733416311 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-58688239855356150549621665944207323819635046332916029731909649591808975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G014082F02AtanDown ^ 2)) * q11EdgeS003G014082F02AtanH3) = N3.frac (-58688239855356150549621665944207323819635046332916029731909649591808975) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-58688239855356150549621665944207323819635046332916029731909649591808975 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135753782788658812625165799227483689099618084827758079626704129251572677877 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G014082F02AtanDown ^ 2)) * q11EdgeS003G014082F02AtanH3)) = N3.frac (135753782788658812625165799227483689099618084827758079626704129251572677877) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135753782788658812625165799227483689099618084827758079626704129251572677877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135753782788658812625165799227483689099618084827758079626704129251572677877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G014082F02AtanDown ^ 2)) * q11EdgeS003G014082F02AtanH3)) = q11EdgeS003G014082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G014082F02AtanDown ^ 2) 2 3 q11EdgeS003G014082F02AtanH3 q11EdgeS003G014082F02AtanH2 q11EdgeS003G014082F02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_525d26dc7a690d68 : q11EdgeS003G014082F02AtanH1 = N3.frac (164172955730020711505938480610960565874264917466117550467305282678138502272061179934014108244639157) (((231 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G014082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G014082F02AtanH1_exact : hsum (-q11EdgeS003G014082F02AtanDown ^ 2) 1 5 = q11EdgeS003G014082F02AtanH1 := by
  have hBridge1 : q11EdgeS003G014082F02AtanDown = N3.frac (60490904685) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (60490904685 : Int) * (60490904685 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3659149549609754949225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G014082F02AtanDown * q11EdgeS003G014082F02AtanDown) = N3.frac (3659149549609754949225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082F02AtanDown ^ 2) = (q11EdgeS003G014082F02AtanDown * q11EdgeS003G014082F02AtanDown) := pow_two q11EdgeS003G014082F02AtanDown
  have hBridge8 : (q11EdgeS003G014082F02AtanDown ^ 2) = N3.frac (3659149549609754949225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G014082F02AtanDown ^ 2)) = N3.frac (-3659149549609754949225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3659149549609754949225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G014082F02AtanH1 = N3.frac (164172955730020711505938480610960565874264917466117550467305282678138502272061179934014108244639157) (((231 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_525d26dc7a690d68
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G014082F02AtanH2 = N3.frac (135753782788658812625165799227483689099618084827758079626704129251572677877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c5ad3fb047f320aa
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((77 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-3659149549609754949225 : Int) * (135753782788658812625165799227483689099618084827758079626704129251572677877 : Int) * (((77 * 2 ^ 320 : Nat) : Int) : Int) = (-99348678629788279492730254698315650047776918448237606205640374724138871016047472584657483159065 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G014082F02AtanDown ^ 2)) * q11EdgeS003G014082F02AtanH2) = N3.frac (-99348678629788279492730254698315650047776918448237606205640374724138871016047472584657483159065) (((77 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 320 : Nat) : Int) + (-99348678629788279492730254698315650047776918448237606205640374724138871016047472584657483159065 : Int) * 3) * (((231 * 2 ^ 320 : Nat) : Int) : Int) = (164172955730020711505938480610960565874264917466117550467305282678138502272061179934014108244639157 : Int) * 3 * ((77 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G014082F02AtanDown ^ 2)) * q11EdgeS003G014082F02AtanH2)) = N3.frac (164172955730020711505938480610960565874264917466117550467305282678138502272061179934014108244639157) (((231 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt31 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt32 : (164172955730020711505938480610960565874264917466117550467305282678138502272061179934014108244639157 : Int) * ((231 * 2 ^ 320 : Nat) : Int) = (164172955730020711505938480610960565874264917466117550467305282678138502272061179934014108244639157 : Int) * ((231 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G014082F02AtanDown ^ 2)) * q11EdgeS003G014082F02AtanH2)) = q11EdgeS003G014082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G014082F02AtanDown ^ 2) 1 4 q11EdgeS003G014082F02AtanH2 q11EdgeS003G014082F02AtanH1 q11EdgeS003G014082F02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_0a31369dd570a059 : q11EdgeS003G014082F02AtanH0 = N3.frac (198632996147019425561988145959597966493185175657758275177941711724629833188493328401040567607287357382422066309883229722177) (((77 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G014082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G014082F02AtanH0_exact : hsum (-q11EdgeS003G014082F02AtanDown ^ 2) 0 6 = q11EdgeS003G014082F02AtanH0 := by
  have hBridge1 : q11EdgeS003G014082F02AtanDown = N3.frac (60490904685) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (60490904685 : Int) * (60490904685 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3659149549609754949225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G014082F02AtanDown * q11EdgeS003G014082F02AtanDown) = N3.frac (3659149549609754949225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082F02AtanDown ^ 2) = (q11EdgeS003G014082F02AtanDown * q11EdgeS003G014082F02AtanDown) := pow_two q11EdgeS003G014082F02AtanDown
  have hBridge8 : (q11EdgeS003G014082F02AtanDown ^ 2) = N3.frac (3659149549609754949225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G014082F02AtanDown ^ 2)) = N3.frac (-3659149549609754949225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3659149549609754949225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G014082F02AtanH0 = N3.frac (198632996147019425561988145959597966493185175657758275177941711724629833188493328401040567607287357382422066309883229722177) (((77 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0a31369dd570a059
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G014082F02AtanH1 = N3.frac (164172955730020711505938480610960565874264917466117550467305282678138502272061179934014108244639157) (((231 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_525d26dc7a690d68
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt22 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-3659149549609754949225 : Int) * (164172955730020711505938480610960565874264917466117550467305282678138502272061179934014108244639157 : Int) * (((77 * 2 ^ 400 : Nat) : Int) : Int) = (-200244465672535841517630284633947830202170390091935310019058729000033706803443585442124595283255638142477932018327267775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((231 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G014082F02AtanDown ^ 2)) * q11EdgeS003G014082F02AtanH1) = N3.frac (-200244465672535841517630284633947830202170390091935310019058729000033706803443585442124595283255638142477932018327267775) (((77 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 400 : Nat) : Int) + (-200244465672535841517630284633947830202170390091935310019058729000033706803443585442124595283255638142477932018327267775 : Int) * 1) * (((77 * 2 ^ 400 : Nat) : Int) : Int) = (198632996147019425561988145959597966493185175657758275177941711724629833188493328401040567607287357382422066309883229722177 : Int) * 1 * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G014082F02AtanDown ^ 2)) * q11EdgeS003G014082F02AtanH1)) = N3.frac (198632996147019425561988145959597966493185175657758275177941711724629833188493328401040567607287357382422066309883229722177) (((77 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (198632996147019425561988145959597966493185175657758275177941711724629833188493328401040567607287357382422066309883229722177 : Int) * ((77 * 2 ^ 400 : Nat) : Int) = (198632996147019425561988145959597966493185175657758275177941711724629833188493328401040567607287357382422066309883229722177 : Int) * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G014082F02AtanDown ^ 2)) * q11EdgeS003G014082F02AtanH1)) = q11EdgeS003G014082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G014082F02AtanDown ^ 2) 0 5 q11EdgeS003G014082F02AtanH1 q11EdgeS003G014082F02AtanH0 q11EdgeS003G014082F02AtanH1_exact hBridge33
theorem q11EdgeS003G014082F02AtanP0_exact : (q11EdgeS003G014082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G014082F02AtanP0 := by
  have hBridge1 : q11EdgeS003G014082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G014082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_026e6a3c1115cd83 : q11EdgeS003G014082F02AtanP1 = N3.frac (3659149549609754949225) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G014082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G014082F02AtanP1_exact : (q11EdgeS003G014082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G014082F02AtanP1 := by
  have hBridge1 : q11EdgeS003G014082F02AtanP1 = N3.frac (3659149549609754949225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_026e6a3c1115cd83
  have hBridge2 : q11EdgeS003G014082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G014082F02AtanDown = N3.frac (60490904685) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (60490904685 : Int) * (60490904685 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3659149549609754949225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G014082F02AtanDown * q11EdgeS003G014082F02AtanDown) = N3.frac (3659149549609754949225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G014082F02AtanDown ^ 2) = (q11EdgeS003G014082F02AtanDown * q11EdgeS003G014082F02AtanDown) := pow_two q11EdgeS003G014082F02AtanDown
  have hBridge10 : (q11EdgeS003G014082F02AtanDown ^ 2) = N3.frac (3659149549609754949225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (3659149549609754949225 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3659149549609754949225 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G014082F02AtanP0 * (q11EdgeS003G014082F02AtanDown ^ 2)) = N3.frac (3659149549609754949225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3659149549609754949225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (3659149549609754949225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G014082F02AtanP0 * (q11EdgeS003G014082F02AtanDown ^ 2)) = q11EdgeS003G014082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G014082F02AtanDown ^ 2) 0 q11EdgeS003G014082F02AtanP0 q11EdgeS003G014082F02AtanP1 q11EdgeS003G014082F02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_591235dee1d5bfdc : q11EdgeS003G014082F02AtanP2 = N3.frac (13389375426409272496286154397154382328100625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G014082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G014082F02AtanP2_exact : (q11EdgeS003G014082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G014082F02AtanP2 := by
  have hBridge1 : q11EdgeS003G014082F02AtanP2 = N3.frac (13389375426409272496286154397154382328100625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_591235dee1d5bfdc
  have hBridge2 : q11EdgeS003G014082F02AtanP1 = N3.frac (3659149549609754949225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_026e6a3c1115cd83
  have hBridge3 : q11EdgeS003G014082F02AtanDown = N3.frac (60490904685) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (60490904685 : Int) * (60490904685 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3659149549609754949225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G014082F02AtanDown * q11EdgeS003G014082F02AtanDown) = N3.frac (3659149549609754949225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G014082F02AtanDown ^ 2) = (q11EdgeS003G014082F02AtanDown * q11EdgeS003G014082F02AtanDown) := pow_two q11EdgeS003G014082F02AtanDown
  have hBridge10 : (q11EdgeS003G014082F02AtanDown ^ 2) = N3.frac (3659149549609754949225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3659149549609754949225 : Int) * (3659149549609754949225 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (13389375426409272496286154397154382328100625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G014082F02AtanP1 * (q11EdgeS003G014082F02AtanDown ^ 2)) = N3.frac (13389375426409272496286154397154382328100625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13389375426409272496286154397154382328100625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (13389375426409272496286154397154382328100625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G014082F02AtanP1 * (q11EdgeS003G014082F02AtanDown ^ 2)) = q11EdgeS003G014082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G014082F02AtanDown ^ 2) 1 q11EdgeS003G014082F02AtanP1 q11EdgeS003G014082F02AtanP2 q11EdgeS003G014082F02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_da647fb28195043d : q11EdgeS003G014082F02AtanP3 = N3.frac (48993727061101410077488234712333978054750352876325358887565765625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G014082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G014082F02AtanP3_exact : (q11EdgeS003G014082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G014082F02AtanP3 := by
  have hBridge1 : q11EdgeS003G014082F02AtanP3 = N3.frac (48993727061101410077488234712333978054750352876325358887565765625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_da647fb28195043d
  have hBridge2 : q11EdgeS003G014082F02AtanP2 = N3.frac (13389375426409272496286154397154382328100625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_591235dee1d5bfdc
  have hBridge3 : q11EdgeS003G014082F02AtanDown = N3.frac (60490904685) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (60490904685 : Int) * (60490904685 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3659149549609754949225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G014082F02AtanDown * q11EdgeS003G014082F02AtanDown) = N3.frac (3659149549609754949225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G014082F02AtanDown ^ 2) = (q11EdgeS003G014082F02AtanDown * q11EdgeS003G014082F02AtanDown) := pow_two q11EdgeS003G014082F02AtanDown
  have hBridge10 : (q11EdgeS003G014082F02AtanDown ^ 2) = N3.frac (3659149549609754949225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (13389375426409272496286154397154382328100625 : Int) * (3659149549609754949225 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (48993727061101410077488234712333978054750352876325358887565765625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G014082F02AtanP2 * (q11EdgeS003G014082F02AtanDown ^ 2)) = N3.frac (48993727061101410077488234712333978054750352876325358887565765625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (48993727061101410077488234712333978054750352876325358887565765625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (48993727061101410077488234712333978054750352876325358887565765625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G014082F02AtanP2 * (q11EdgeS003G014082F02AtanDown ^ 2)) = q11EdgeS003G014082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G014082F02AtanDown ^ 2) 2 q11EdgeS003G014082F02AtanP2 q11EdgeS003G014082F02AtanP3 q11EdgeS003G014082F02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_9b024e9709ac4201 : q11EdgeS003G014082F02AtanP4 = N3.frac (179275374309332487684790527874817762408969738305013355438854014907626019027520125390625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G014082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G014082F02AtanP4_exact : (q11EdgeS003G014082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G014082F02AtanP4 := by
  have hBridge1 : q11EdgeS003G014082F02AtanP4 = N3.frac (179275374309332487684790527874817762408969738305013355438854014907626019027520125390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_9b024e9709ac4201
  have hBridge2 : q11EdgeS003G014082F02AtanP3 = N3.frac (48993727061101410077488234712333978054750352876325358887565765625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_da647fb28195043d
  have hBridge3 : q11EdgeS003G014082F02AtanDown = N3.frac (60490904685) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (60490904685 : Int) * (60490904685 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3659149549609754949225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G014082F02AtanDown * q11EdgeS003G014082F02AtanDown) = N3.frac (3659149549609754949225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G014082F02AtanDown ^ 2) = (q11EdgeS003G014082F02AtanDown * q11EdgeS003G014082F02AtanDown) := pow_two q11EdgeS003G014082F02AtanDown
  have hBridge10 : (q11EdgeS003G014082F02AtanDown ^ 2) = N3.frac (3659149549609754949225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (48993727061101410077488234712333978054750352876325358887565765625 : Int) * (3659149549609754949225 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (179275374309332487684790527874817762408969738305013355438854014907626019027520125390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G014082F02AtanP3 * (q11EdgeS003G014082F02AtanDown ^ 2)) = N3.frac (179275374309332487684790527874817762408969738305013355438854014907626019027520125390625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (179275374309332487684790527874817762408969738305013355438854014907626019027520125390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (179275374309332487684790527874817762408969738305013355438854014907626019027520125390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G014082F02AtanP3 * (q11EdgeS003G014082F02AtanDown ^ 2)) = q11EdgeS003G014082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G014082F02AtanDown ^ 2) 3 q11EdgeS003G014082F02AtanP3 q11EdgeS003G014082F02AtanP4 q11EdgeS003G014082F02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_0ae4a0a9bea2b71b : q11EdgeS003G014082F02AtanP5 = N3.frac (655995405160114205562129214704493729905041223347247100457794321834644331637402581708943335513351180166015625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G014082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G014082F02AtanP5_exact : (q11EdgeS003G014082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G014082F02AtanP5 := by
  have hBridge1 : q11EdgeS003G014082F02AtanP5 = N3.frac (655995405160114205562129214704493729905041223347247100457794321834644331637402581708943335513351180166015625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0ae4a0a9bea2b71b
  have hBridge2 : q11EdgeS003G014082F02AtanP4 = N3.frac (179275374309332487684790527874817762408969738305013355438854014907626019027520125390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_9b024e9709ac4201
  have hBridge3 : q11EdgeS003G014082F02AtanDown = N3.frac (60490904685) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (60490904685 : Int) * (60490904685 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3659149549609754949225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G014082F02AtanDown * q11EdgeS003G014082F02AtanDown) = N3.frac (3659149549609754949225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G014082F02AtanDown ^ 2) = (q11EdgeS003G014082F02AtanDown * q11EdgeS003G014082F02AtanDown) := pow_two q11EdgeS003G014082F02AtanDown
  have hBridge10 : (q11EdgeS003G014082F02AtanDown ^ 2) = N3.frac (3659149549609754949225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (179275374309332487684790527874817762408969738305013355438854014907626019027520125390625 : Int) * (3659149549609754949225 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (655995405160114205562129214704493729905041223347247100457794321834644331637402581708943335513351180166015625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G014082F02AtanP4 * (q11EdgeS003G014082F02AtanDown ^ 2)) = N3.frac (655995405160114205562129214704493729905041223347247100457794321834644331637402581708943335513351180166015625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (655995405160114205562129214704493729905041223347247100457794321834644331637402581708943335513351180166015625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (655995405160114205562129214704493729905041223347247100457794321834644331637402581708943335513351180166015625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G014082F02AtanP4 * (q11EdgeS003G014082F02AtanDown ^ 2)) = q11EdgeS003G014082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G014082F02AtanDown ^ 2) 4 q11EdgeS003G014082F02AtanP4 q11EdgeS003G014082F02AtanP5 q11EdgeS003G014082F02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_84cd1f9503c8ee82 : q11EdgeS003G014082F02AtanP6 = N3.frac (2400385291337700613036397147873409711950387102895066773245328326559170509652184951675214127731055311657439407517425809492431640625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G014082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G014082F02AtanP6_exact : (q11EdgeS003G014082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G014082F02AtanP6 := by
  have hBridge1 : q11EdgeS003G014082F02AtanP6 = N3.frac (2400385291337700613036397147873409711950387102895066773245328326559170509652184951675214127731055311657439407517425809492431640625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_84cd1f9503c8ee82
  have hBridge2 : q11EdgeS003G014082F02AtanP5 = N3.frac (655995405160114205562129214704493729905041223347247100457794321834644331637402581708943335513351180166015625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0ae4a0a9bea2b71b
  have hBridge3 : q11EdgeS003G014082F02AtanDown = N3.frac (60490904685) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (60490904685 : Int) * (60490904685 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3659149549609754949225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G014082F02AtanDown * q11EdgeS003G014082F02AtanDown) = N3.frac (3659149549609754949225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G014082F02AtanDown ^ 2) = (q11EdgeS003G014082F02AtanDown * q11EdgeS003G014082F02AtanDown) := pow_two q11EdgeS003G014082F02AtanDown
  have hBridge10 : (q11EdgeS003G014082F02AtanDown ^ 2) = N3.frac (3659149549609754949225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (655995405160114205562129214704493729905041223347247100457794321834644331637402581708943335513351180166015625 : Int) * (3659149549609754949225 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (2400385291337700613036397147873409711950387102895066773245328326559170509652184951675214127731055311657439407517425809492431640625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G014082F02AtanP5 * (q11EdgeS003G014082F02AtanDown ^ 2)) = N3.frac (2400385291337700613036397147873409711950387102895066773245328326559170509652184951675214127731055311657439407517425809492431640625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2400385291337700613036397147873409711950387102895066773245328326559170509652184951675214127731055311657439407517425809492431640625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (2400385291337700613036397147873409711950387102895066773245328326559170509652184951675214127731055311657439407517425809492431640625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G014082F02AtanP5 * (q11EdgeS003G014082F02AtanDown ^ 2)) = q11EdgeS003G014082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G014082F02AtanDown ^ 2) 5 q11EdgeS003G014082F02AtanP5 q11EdgeS003G014082F02AtanP6 q11EdgeS003G014082F02AtanP5_exact hBridge19
def q11EdgeS003G014082F02AtanSeries : QI := ⟨((188835863550798200212822486861297509435248549545213868853574260479036194632862840962536387390411954766191315782454070701697264271180296417590805712273556716935 : Rat) / (1001 * 2 ^ 520)), ((188835863553923092872716386384970293520889828420974924652184336873177058261872082279980918829264012896971038387466111937452824280818116100355965982322672714361 : Rat) / (1001 * 2 ^ 520))⟩
def q11EdgeS003G014082F02AtanShifted : QI := ⟨((188835863550798200212822486861297509435248549545213868853574260479036194632862840962536387390411954766191315782454070701697264271180296417590805712273556716935 : Rat) / (1001 * 2 ^ 520)), ((188835863553923092872716386384970293520889828420974924652184336873177058261872082279980918829264012896971038387466111937452824280818116100355965982322672714361 : Rat) / (1001 * 2 ^ 520))⟩
def q11EdgeS003G014082F02AtanPositive : QI := ⟨((496688385990345003571321949708731370110601482696683600985821824074719099317931140260183704280507172932860564480970749380445751626040618032285847089254508897051797298708062423 : Rat) / (95462799072265625 * 2 ^ 520)), ((496688385990643016560087003998372715601761254198745658702651776146171191051483966771953604912917669873589365073943250301655682430187861582586736871685005770770723395223576361 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS003G014082F02AtanValue : QI := ⟨((1666678841733 : Rat) / 1099511627776), ((1666678841735 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_cd4d4d32b6469fd4 : q11EdgeS003G014082F02AtanSeries.lo = N3.frac (188835863550798200212822486861297509435248549545213868853574260479036194632862840962536387390411954766191315782454070701697264271180296417590805712273556716935) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G014082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_477f50f114a0fecc : q11EdgeS003G014082F02AtanSeries.hi = N3.frac (188835863553923092872716386384970293520889828420974924652184336873177058261872082279980918829264012896971038387466111937452824280818116100355965982322672714361) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G014082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G014082F02AtanSeries_exact : atser q11EdgeS003G014082F02AtanRatio = q11EdgeS003G014082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G014082F02AtanRatio q11EdgeS003G014082F02AtanDown q11EdgeS003G014082F02AtanUp q11EdgeS003G014082F02AtanH0 q11EdgeS003G014082F02AtanP6 q11EdgeS003G014082F02AtanSeries
    q11EdgeS003G014082F02AtanDown_exact q11EdgeS003G014082F02AtanUp_exact q11EdgeS003G014082F02AtanH0_exact q11EdgeS003G014082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G014082F02AtanDown = N3.frac (60490904685) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G014082F02AtanUp = N3.frac (30245452343) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G014082F02AtanH0 = N3.frac (198632996147019425561988145959597966493185175657758275177941711724629833188493328401040567607287357382422066309883229722177) (((77 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0a31369dd570a059
  have hBridge7 : q11EdgeS003G014082F02AtanP6 = N3.frac (2400385291337700613036397147873409711950387102895066773245328326559170509652184951675214127731055311657439407517425809492431640625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_84cd1f9503c8ee82
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (60490904685 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 60490904685 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G014082F02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt14 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt15 : (60490904685 : Int) * (198632996147019425561988145959597966493185175657758275177941711724629833188493328401040567607287357382422066309883229722177 : Int) * (((77 * 2 ^ 440 : Nat) : Int) : Int) = (12015489637225324318513677496341908452059088162768438004558873498420330206312599567065748429950718046825624307591896122604167937699245 : Int) * 1099511627776 * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G014082F02AtanDown * q11EdgeS003G014082F02AtanH0) = N3.frac (12015489637225324318513677496341908452059088162768438004558873498420330206312599567065748429950718046825624307591896122604167937699245) (((77 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (60490904685 : Int) * (2400385291337700613036397147873409711950387102895066773245328326559170509652184951675214127731055311657439407517425809492431640625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (145201477865584803930250768307816277331544171690078771737093663923421337312033192413776708877544682171933136571299477118565650601925048828125 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G014082F02AtanDown * q11EdgeS003G014082F02AtanP6) = N3.frac (145201477865584803930250768307816277331544171690078771737093663923421337312033192413776708877544682171933136571299477118565650601925048828125) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (145201477865584803930250768307816277331544171690078771737093663923421337312033192413776708877544682171933136571299477118565650601925048828125 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (145201477865584803930250768307816277331544171690078771737093663923421337312033192413776708877544682171933136571299477118565650601925048828125 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G014082F02AtanDown * q11EdgeS003G014082F02AtanP6) / (13 : Rat)) = N3.frac (145201477865584803930250768307816277331544171690078771737093663923421337312033192413776708877544682171933136571299477118565650601925048828125) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt32 : ((12015489637225324318513677496341908452059088162768438004558873498420330206312599567065748429950718046825624307591896122604167937699245 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (145201477865584803930250768307816277331544171690078771737093663923421337312033192413776708877544682171933136571299477118565650601925048828125 : Int) * ((77 * 2 ^ 440 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (188835863550798200212822486861297509435248549545213868853574260479036194632862840962536387390411954766191315782454070701697264271180296417590805712273556716935 : Int) * ((77 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G014082F02AtanDown * q11EdgeS003G014082F02AtanH0) - ((q11EdgeS003G014082F02AtanDown * q11EdgeS003G014082F02AtanP6) / (13 : Rat))) = N3.frac (188835863550798200212822486861297509435248549545213868853574260479036194632862840962536387390411954766191315782454070701697264271180296417590805712273556716935) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt37 : ((12015489637225324318513677496341908452059088162768438004558873498420330206312599567065748429950718046825624307591896122604167937699245 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (145201477865584803930250768307816277331544171690078771737093663923421337312033192413776708877544682171933136571299477118565650601925048828125 : Int) * ((77 * 2 ^ 440 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (188835863550798222573850078161357314693866868948920577911376700751167042145287085169422333443523586487804482924335125179400296251299772676700998408731076248185 : Int) * ((77 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G014082F02AtanDown * q11EdgeS003G014082F02AtanH0) + ((q11EdgeS003G014082F02AtanDown * q11EdgeS003G014082F02AtanP6) / (13 : Rat))) = N3.frac (188835863550798222573850078161357314693866868948920577911376700751167042145287085169422333443523586487804482924335125179400296251299772676700998408731076248185) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((30245452343 : Int) * 1099511627776 - (60490904685 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS003G014082F02AtanUp - q11EdgeS003G014082F02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt47 : ((188835863550798222573850078161357314693866868948920577911376700751167042145287085169422333443523586487804482924335125179400296251299772676700998408731076248185 : Int) * 1099511627776 + (1 : Int) * ((1001 * 2 ^ 520 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (188835863553923092872716386384970293520889828420974924652184336873177058261872082279980918829264012896971038387466111937452824280818116100355965982322672714361 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G014082F02AtanDown * q11EdgeS003G014082F02AtanH0) + ((q11EdgeS003G014082F02AtanDown * q11EdgeS003G014082F02AtanP6) / (13 : Rat))) + (q11EdgeS003G014082F02AtanUp - q11EdgeS003G014082F02AtanDown)) = N3.frac (188835863553923092872716386384970293520889828420974924652184336873177058261872082279980918829264012896971038387466111937452824280818116100355965982322672714361) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G014082F02AtanSeries.lo = N3.frac (188835863550798200212822486861297509435248549545213868853574260479036194632862840962536387390411954766191315782454070701697264271180296417590805712273556716935) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cd4d4d32b6469fd4
  have hBridge52 : q11EdgeS003G014082F02AtanSeries.hi = N3.frac (188835863553923092872716386384970293520889828420974924652184336873177058261872082279980918829264012896971038387466111937452824280818116100355965982322672714361) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_477f50f114a0fecc
  have hInt53 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt54 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt55 : (188835863550798200212822486861297509435248549545213868853574260479036194632862840962536387390411954766191315782454070701697264271180296417590805712273556716935 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (188835863550798200212822486861297509435248549545213868853574260479036194632862840962536387390411954766191315782454070701697264271180296417590805712273556716935 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G014082F02AtanDown * q11EdgeS003G014082F02AtanH0) - ((q11EdgeS003G014082F02AtanDown * q11EdgeS003G014082F02AtanP6) / (13 : Rat))) = q11EdgeS003G014082F02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt58 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt59 : (188835863553923092872716386384970293520889828420974924652184336873177058261872082279980918829264012896971038387466111937452824280818116100355965982322672714361 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (188835863553923092872716386384970293520889828420974924652184336873177058261872082279980918829264012896971038387466111937452824280818116100355965982322672714361 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G014082F02AtanDown * q11EdgeS003G014082F02AtanH0) + ((q11EdgeS003G014082F02AtanDown * q11EdgeS003G014082F02AtanP6) / (13 : Rat))) + (q11EdgeS003G014082F02AtanUp - q11EdgeS003G014082F02AtanDown)) = q11EdgeS003G014082F02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_6b82f9a399cd6830 : q11EdgeS003G014082F02AtanShifted.lo = N3.frac (188835863550798200212822486861297509435248549545213868853574260479036194632862840962536387390411954766191315782454070701697264271180296417590805712273556716935) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G014082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9418aa5ad60fc76e : q11EdgeS003G014082F02AtanShifted.hi = N3.frac (188835863553923092872716386384970293520889828420974924652184336873177058261872082279980918829264012896971038387466111937452824280818116100355965982322672714361) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G014082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G014082F02AtanShifted_exact : atanS q11EdgeS003G014082F02AtanReduced = q11EdgeS003G014082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G014082F02AtanReduced q11EdgeS003G014082F02AtanRatio q11EdgeS003G014082F02AtanIndex q11EdgeS003G014082F02AtanSeries q11EdgeS003G014082F02AtanShifted
    q11EdgeS003G014082F02AtanIndex_exact q11EdgeS003G014082F02AtanRatio_exact q11EdgeS003G014082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G014082F02AtanSeries.lo = N3.frac (188835863550798200212822486861297509435248549545213868853574260479036194632862840962536387390411954766191315782454070701697264271180296417590805712273556716935) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cd4d4d32b6469fd4
  have hBridge5 : q11EdgeS003G014082F02AtanSeries.hi = N3.frac (188835863553923092872716386384970293520889828420974924652184336873177058261872082279980918829264012896971038387466111937452824280818116100355965982322672714361) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_477f50f114a0fecc
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt8 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt9 : ((0 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) + (188835863550798200212822486861297509435248549545213868853574260479036194632862840962536387390411954766191315782454070701697264271180296417590805712273556716935 : Int) * 1) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (188835863550798200212822486861297509435248549545213868853574260479036194632862840962536387390411954766191315782454070701697264271180296417590805712273556716935 : Int) * 1 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS003G014082F02AtanSeries.lo) = N3.frac (188835863550798200212822486861297509435248549545213868853574260479036194632862840962536387390411954766191315782454070701697264271180296417590805712273556716935) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt13 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt14 : ((0 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) + (188835863553923092872716386384970293520889828420974924652184336873177058261872082279980918829264012896971038387466111937452824280818116100355965982322672714361 : Int) * 1) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (188835863553923092872716386384970293520889828420974924652184336873177058261872082279980918829264012896971038387466111937452824280818116100355965982322672714361 : Int) * 1 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS003G014082F02AtanSeries.hi) = N3.frac (188835863553923092872716386384970293520889828420974924652184336873177058261872082279980918829264012896971038387466111937452824280818116100355965982322672714361) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS003G014082F02AtanShifted.lo = N3.frac (188835863550798200212822486861297509435248549545213868853574260479036194632862840962536387390411954766191315782454070701697264271180296417590805712273556716935) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6b82f9a399cd6830
  have hBridge17 : q11EdgeS003G014082F02AtanShifted.hi = N3.frac (188835863553923092872716386384970293520889828420974924652184336873177058261872082279980918829264012896971038387466111937452824280818116100355965982322672714361) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9418aa5ad60fc76e
  have hInt18 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt19 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt20 : (188835863550798200212822486861297509435248549545213868853574260479036194632862840962536387390411954766191315782454070701697264271180296417590805712273556716935 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (188835863550798200212822486861297509435248549545213868853574260479036194632862840962536387390411954766191315782454070701697264271180296417590805712273556716935 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS003G014082F02AtanSeries.lo) = q11EdgeS003G014082F02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt23 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt24 : (188835863553923092872716386384970293520889828420974924652184336873177058261872082279980918829264012896971038387466111937452824280818116100355965982322672714361 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (188835863553923092872716386384970293520889828420974924652184336873177058261872082279980918829264012896971038387466111937452824280818116100355965982322672714361 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS003G014082F02AtanSeries.hi) = q11EdgeS003G014082F02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS003G014082F02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_12bf1bf05041727e : q11EdgeS003G014082F02AtanPositive.lo = N3.frac (496688385990345003571321949708731370110601482696683600985821824074719099317931140260183704280507172932860564480970749380445751626040618032285847089254508897051797298708062423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G014082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d5182608bd184630 : q11EdgeS003G014082F02AtanPositive.hi = N3.frac (496688385990643016560087003998372715601761254198745658702651776146171191051483966771953604912917669873589365073943250301655682430187861582586736871685005770770723395223576361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G014082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G014082F02AtanPositive_exact : atanP q11EdgeS003G014082F02AtanMagnitude = q11EdgeS003G014082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G014082F02AtanMagnitude q11EdgeS003G014082F02AtanReduced q11EdgeS003G014082F02AtanShifted q11EdgeS003G014082F02AtanPositive
    q11EdgeS003G014082F02AtanReduced_exact q11EdgeS003G014082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G014082F02AtanMagnitude = N3.frac (987898121944171985789) (54350358490000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (54350358490000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54350358489999999999 rfl
  have hInt7 : (1 : Int) * 54350358490000000000 < (987898121944171985789 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 933547763454171985788 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G014082F02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G014082F02AtanShifted.lo = N3.frac (188835863550798200212822486861297509435248549545213868853574260479036194632862840962536387390411954766191315782454070701697264271180296417590805712273556716935) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6b82f9a399cd6830
  have hBridge24 : q11EdgeS003G014082F02AtanShifted.hi = N3.frac (188835863553923092872716386384970293520889828420974924652184336873177058261872082279980918829264012896971038387466111937452824280818116100355965982322672714361) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9418aa5ad60fc76e
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) - (188835863553923092872716386384970293520889828420974924652184336873177058261872082279980918829264012896971038387466111937452824280818116100355965982322672714361 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (496688385990345003571321949708731370110601482696683600985821824074719099317931140260183704280507172932860564480970749380445751626040618032285847089254508897051797298708062423 : Int) * 100000000000000000000 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G014082F02AtanShifted.hi) = N3.frac (496688385990345003571321949708731370110601482696683600985821824074719099317931140260183704280507172932860564480970749380445751626040618032285847089254508897051797298708062423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) - (188835863550798200212822486861297509435248549545213868853574260479036194632862840962536387390411954766191315782454070701697264271180296417590805712273556716935 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (496688385990643016560087003998372715601761254198745658702651776146171191051483966771953604912917669873589365073943250301655682430187861582586736871685005770770723395223576361 : Int) * 200000000000000000000 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G014082F02AtanShifted.lo) = N3.frac (496688385990643016560087003998372715601761254198745658702651776146171191051483966771953604912917669873589365073943250301655682430187861582586736871685005770770723395223576361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G014082F02AtanPositive.lo = N3.frac (496688385990345003571321949708731370110601482696683600985821824074719099317931140260183704280507172932860564480970749380445751626040618032285847089254508897051797298708062423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_12bf1bf05041727e
  have hBridge46 : q11EdgeS003G014082F02AtanPositive.hi = N3.frac (496688385990643016560087003998372715601761254198745658702651776146171191051483966771953604912917669873589365073943250301655682430187861582586736871685005770770723395223576361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d5182608bd184630
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (496688385990345003571321949708731370110601482696683600985821824074719099317931140260183704280507172932860564480970749380445751626040618032285847089254508897051797298708062423 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (496688385990345003571321949708731370110601482696683600985821824074719099317931140260183704280507172932860564480970749380445751626040618032285847089254508897051797298708062423 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G014082F02AtanShifted.hi) = q11EdgeS003G014082F02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (496688385990643016560087003998372715601761254198745658702651776146171191051483966771953604912917669873589365073943250301655682430187861582586736871685005770770723395223576361 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (496688385990643016560087003998372715601761254198745658702651776146171191051483966771953604912917669873589365073943250301655682430187861582586736871685005770770723395223576361 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G014082F02AtanShifted.lo) = q11EdgeS003G014082F02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G014082F02AtanValue_exact : atanI q11EdgeS003G014082F02AtanArgument = q11EdgeS003G014082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G014082F02AtanArgument q11EdgeS003G014082F02AtanMagnitude q11EdgeS003G014082F02AtanPositive q11EdgeS003G014082F02AtanValue
    q11EdgeS003G014082F02AtanMagnitude_exact q11EdgeS003G014082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G014082F02AtanArgument = N3.frac (987898121944171985789) (54350358490000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (54350358490000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54350358489999999999 rfl
  have hInt7 : (0 : Int) * 54350358490000000000 ≤ (987898121944171985789 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 987898121944171985789 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G014082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G014082F02AtanPositive.lo = N3.frac (496688385990345003571321949708731370110601482696683600985821824074719099317931140260183704280507172932860564480970749380445751626040618032285847089254508897051797298708062423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_12bf1bf05041727e
  have hBridge10 : q11EdgeS003G014082F02AtanPositive.hi = N3.frac (496688385990643016560087003998372715601761254198745658702651776146171191051483966771953604912917669873589365073943250301655682430187861582586736871685005770770723395223576361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d5182608bd184630
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1666678841733 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (496688385990345003571321949708731370110601482696683600985821824074719099317931140260183704280507172932860564480970749380445751626040618032285847089254508897051797298708062423 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 185376859642662537327856631897212343218864031500129638304277299782462781499792610886355567773283468143306265157004779175815618537057885468205251490412394488901416527748661248 rfl
  have hInt13 : (496688385990345003571321949708731370110601482696683600985821824074719099317931140260183704280507172932860564480970749380445751626040618032285847089254508897051797298708062423 : Int) * 1099511627776 < ((1666678841733 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 142289540207741263860463656755230331918021837308781147123000166163960211520315312057459768468539537987497491924163983932207028843185242376432934121284143111098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS003G014082F02AtanPositive.lo) = N3.frac (1666678841733) 1099511627776 := root129_rdn_cert (1666678841733 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1666678841735 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (496688385990643016560087003998372715601761254198745658702651776146171191051483966771953604912917669873589365073943250301655682430187861582586736871685005770770723395223576361 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 185379206167714378168103499460648250402447783490981525551352275794781742121536155045977545461252193755811022361026557952053378731663416884889169085891403967319828135344603135 rfl
  have hInt17 : (496688385990643016560087003998372715601761254198745658702651776146171191051483966771953604912917669873589365073943250301655682430187861582586736871685005770770723395223576361 : Int) * 1099511627776 ≤ (1666678841735 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 142287193682689423020216789191794424734438085317929259875925190151641250898571767897837790780570812374992734720142205155969268648579710959749016525805133632680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS003G014082F02AtanPositive.hi) = N3.frac (1666678841735) 1099511627776 := root129_rup_cert (1666678841735 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G014082F02AtanValue.lo = N3.frac (1666678841733) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G014082F02AtanValue.hi = N3.frac (1666678841735) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1666678841733 : Int) * 1099511627776 = (1666678841733 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G014082F02AtanPositive.lo) = q11EdgeS003G014082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1666678841735 : Int) * 1099511627776 = (1666678841735 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G014082F02AtanPositive.hi) = q11EdgeS003G014082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G014082F02 : EV := ⟨⟨((1789267640151 : Rat) / 549755813888), ((1789267640237 : Rat) / 549755813888)⟩, ⟨((3484988391717 : Rat) / 2199023255552), ((3484988391787 : Rat) / 2199023255552)⟩, ⟨((1666678841733 : Rat) / 1099511627776), ((1666678841735 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G014082F02AtU_exact : edge q11EdgeS003G014082F02U q11EdgeS003G014082Y = q11EdgeS003G014082F02 := by
  refine q11Edge082_exact q11EdgeS003G014082F02U q11EdgeS003G014082Y q11EdgeS003G014082F02LogArgument q11EdgeS003G014082F02AtanArgument q11EdgeS003G014082F02LogValue q11EdgeS003G014082F02AtanValue q11EdgeS003G014082F02
    q11EdgeS003G014082F02LogArgument_exact q11EdgeS003G014082F02AtanArgument_exact q11EdgeS003G014082F02LogValue_exact q11EdgeS003G014082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G014082F02U = N3.frac (987898121944171985789) (202816461802779805000) := rfl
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
  have hInt18 : (0 : Int) * 202816461802779805000 ≤ (987898121944171985789 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 987898121944171985789 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G014082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (40563292360555961 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40563292360555960 rfl
  have hInt22 : (0 : Int) * 40563292360555961 ≤ (10870071698000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10870071698000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G014082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G014082F02LogValue.lo = N3.frac (3484988391717) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G014082F02LogValue.hi = N3.frac (3484988391787) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (3484988391717 : Int) * (2199023255552 : Int) = (3484988391717 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G014082F02LogValue.lo) = N3.frac (3484988391717) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (3484988391787 : Int) * (2199023255552 : Int) = (3484988391787 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G014082F02LogValue.hi) = N3.frac (3484988391787) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G014082F02AtanValue.lo = N3.frac (1666678841733) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G014082F02AtanValue.hi = N3.frac (1666678841735) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((3484988391717 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1285965136165 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G014082F02LogValue.lo) - (1 : Rat)) = N3.frac (1285965136165) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (202816461802779805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (89199623222617340350899945472000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (987898121944171985789 : Int) * (1285965136165 : Int) * (89199623222617340350899945472000 : Int) = (254080508580616980446665965991837 : Int) * 202816461802779805000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G014082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G014082F02LogValue.lo) - (1 : Rat))) = N3.frac (254080508580616980446665965991837) (89199623222617340350899945472000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (40563292360555961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (348436028213348985745702912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (10870071698000000 : Int) * (1666678841733 : Int) * (348436028213348985745702912 : Int) = (141538425837322691973703125 : Int) * 40563292360555961 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G014082Y * q11EdgeS003G014082F02AtanValue.lo) = N3.frac (141538425837322691973703125) (348436028213348985745702912) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (89199623222617340350899945472000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (348436028213348985745702912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (89199623222617340350899945472000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((254080508580616980446665965991837 : Int) * 348436028213348985745702912 + (141538425837322691973703125 : Int) * 89199623222617340350899945472000) * (89199623222617340350899945472000 : Int) = (290314345594971589591933965991837 : Int) * 89199623222617340350899945472000 * 348436028213348985745702912 := rfl
  have hBridge57 : ((q11EdgeS003G014082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G014082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G014082Y * q11EdgeS003G014082F02AtanValue.lo)) = N3.frac (290314345594971589591933965991837) (89199623222617340350899945472000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((3484988391787 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1285965136235 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G014082F02LogValue.hi) - (1 : Rat)) = N3.frac (1285965136235) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (202816461802779805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (89199623222617340350899945472000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (987898121944171985789 : Int) * (1285965136235 : Int) * (89199623222617340350899945472000 : Int) = (254080508594447554153884373792883 : Int) * 202816461802779805000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G014082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G014082F02LogValue.hi) - (1 : Rat))) = N3.frac (254080508594447554153884373792883) (89199623222617340350899945472000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (40563292360555961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (348436028213348985745702912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (10870071698000000 : Int) * (1666678841735 : Int) * (348436028213348985745702912 : Int) = (141538425837492536843984375 : Int) * 40563292360555961 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G014082Y * q11EdgeS003G014082F02AtanValue.hi) = N3.frac (141538425837492536843984375) (348436028213348985745702912) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (89199623222617340350899945472000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (348436028213348985745702912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (89199623222617340350899945472000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((254080508594447554153884373792883 : Int) * 348436028213348985745702912 + (141538425837492536843984375 : Int) * 89199623222617340350899945472000) * (89199623222617340350899945472000 : Int) = (290314345608845643585944373792883 : Int) * 89199623222617340350899945472000 * 348436028213348985745702912 := rfl
  have hBridge77 : ((q11EdgeS003G014082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G014082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G014082Y * q11EdgeS003G014082F02AtanValue.hi)) = N3.frac (290314345608845643585944373792883) (89199623222617340350899945472000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (89199623222617340350899945472000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (3578535280302 : Int) * 89199623222617340350899945472000 ≤ (290314345594971589591933965991837 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 69695074008063139988090505920512 rfl
  have hInt80 : (290314345594971589591933965991837 : Int) * 1099511627776 < ((3578535280302 : Int)+1) * 89199623222617340350899945472000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19504549214554200362809439551487 rfl
  have hBridge81 : (rdn ((q11EdgeS003G014082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G014082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G014082Y * q11EdgeS003G014082F02AtanValue.lo))) = N3.frac (3578535280302) 1099511627776 := root129_rdn_cert (3578535280302 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (89199623222617340350899945472000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((3578535280474 : Int)-1) * 89199623222617340350899945472000 < (290314345608845643585944373792883 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 71243193746995575597856045662207 rfl
  have hInt84 : (290314345608845643585944373792883 : Int) * 1099511627776 ≤ (3578535280474 : Int) * 89199623222617340350899945472000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17956429475621764753043899809792 rfl
  have hBridge85 : (rup ((q11EdgeS003G014082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G014082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G014082Y * q11EdgeS003G014082F02AtanValue.hi))) = N3.frac (3578535280474) 1099511627776 := root129_rup_cert (3578535280474 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G014082F02.g.lo = N3.frac (1789267640151) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3578535280302 : Int) * 549755813888 = (1789267640151 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G014082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G014082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G014082Y * q11EdgeS003G014082F02AtanValue.lo))) = q11EdgeS003G014082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G014082F02.g.hi = N3.frac (1789267640237) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3578535280474 : Int) * 549755813888 = (1789267640237 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G014082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G014082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G014082Y * q11EdgeS003G014082F02AtanValue.hi))) = q11EdgeS003G014082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G014082F02.l.lo = N3.frac (3484988391717) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3484988391717 : Int) * 2199023255552 = (3484988391717 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G014082F02LogValue.lo) = q11EdgeS003G014082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G014082F02.l.hi = N3.frac (3484988391787) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (3484988391787 : Int) * 2199023255552 = (3484988391787 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G014082F02LogValue.hi) = q11EdgeS003G014082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G014082F02.a.lo = N3.frac (1666678841733) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1666678841733 : Int) * 1099511627776 = (1666678841733 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G014082F02AtanValue.lo = q11EdgeS003G014082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G014082F02.a.hi = N3.frac (1666678841735) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1666678841735 : Int) * 1099511627776 = (1666678841735 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G014082F02AtanValue.hi = q11EdgeS003G014082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G014082F02_exact : edge (q11EdgeS003G014082X + frequencyEdge 2) q11EdgeS003G014082Y = q11EdgeS003G014082F02 := by
  rw [q11EdgeS003G014082F02U_exact]
  exact q11EdgeS003G014082F02AtU_exact

end Li2Lean.P0.Q11Data
end
