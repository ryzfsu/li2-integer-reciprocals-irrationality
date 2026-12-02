/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G007.Coordinates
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
def q11EdgeS003G007082P00U : Rat := ((10762741506272823316791 : Rat) / 5048122173231326045000)
def q11EdgeS003G007082P00LogArgument : Rat := ((117098392174059786269859097416676842342537681 : Rat) / 25483537475869766202967303309095342025000000)
def q11EdgeS003G007082P00AtanArgument : Rat := ((1195860167363647035199 : Rat) / 124810347150000000000)
theorem q11EdgeS003G007082P00U_exact : q11EdgeS003G007082X - pinnedEdge 0 = q11EdgeS003G007082P00U := by
  have hBridge1 : q11EdgeS003G007082X = N3.frac (12024772049580654828041) (5048122173231326045000) := rfl
  have hBridge2 : pinnedEdge 0 = N3.frac (8) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5048122173231326045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5048122173231326045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12024772049580654828041 : Int) * 32 - (8 : Int) * 5048122173231326045000) * (5048122173231326045000 : Int) = (10762741506272823316791 : Int) * 5048122173231326045000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G007082X - pinnedEdge 0) = N3.frac (10762741506272823316791) (5048122173231326045000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G007082P00U = N3.frac (10762741506272823316791) (5048122173231326045000) := rfl
  have hInt9 : (5048122173231326045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5048122173231326045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (10762741506272823316791 : Int) * 5048122173231326045000 = (10762741506272823316791 : Int) * 5048122173231326045000 := rfl
  have hBridge12 : (q11EdgeS003G007082X - pinnedEdge 0) = q11EdgeS003G007082P00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G007082P00LogArgument_exact : q11EdgeS003G007082P00U ^ 2 + q11EdgeS003G007082Y ^ 2 = q11EdgeS003G007082P00LogArgument := by
  have hBridge1 : q11EdgeS003G007082P00U = N3.frac (10762741506272823316791) (5048122173231326045000) := rfl
  have hInt2 : (5048122173231326045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5048122173231326045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25483537475869766202967303309095342025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (10762741506272823316791 : Int) * (10762741506272823316791 : Int) * (25483537475869766202967303309095342025000000 : Int) = (115836604730847801706936597416676842342537681 : Int) * 5048122173231326045000 * 5048122173231326045000 := rfl
  have hBridge6 : (q11EdgeS003G007082P00U * q11EdgeS003G007082P00U) = N3.frac (115836604730847801706936597416676842342537681) (25483537475869766202967303309095342025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082P00U ^ 2) = (q11EdgeS003G007082P00U * q11EdgeS003G007082P00U) := pow_two q11EdgeS003G007082P00U
  have hBridge8 : (q11EdgeS003G007082P00U ^ 2) = N3.frac (115836604730847801706936597416676842342537681) (25483537475869766202967303309095342025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G007082Y = N3.frac (224658624870000000) (1009624434646265209) := rfl
  have hInt10 : (1009624434646265209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1009624434646265209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1019341499034790648118692132363813681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (224658624870000000 : Int) * (224658624870000000 : Int) * (1019341499034790648118692132363813681 : Int) = (50471497728479382516900000000000000 : Int) * 1009624434646265209 * 1009624434646265209 := rfl
  have hBridge14 : (q11EdgeS003G007082Y * q11EdgeS003G007082Y) = N3.frac (50471497728479382516900000000000000) (1019341499034790648118692132363813681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G007082Y ^ 2) = (q11EdgeS003G007082Y * q11EdgeS003G007082Y) := pow_two q11EdgeS003G007082Y
  have hBridge16 : (q11EdgeS003G007082Y ^ 2) = N3.frac (50471497728479382516900000000000000) (1019341499034790648118692132363813681) := hBridge15.trans hBridge14
  have hInt17 : (25483537475869766202967303309095342025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1019341499034790648118692132363813681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25483537475869766202967303309095342025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((115836604730847801706936597416676842342537681 : Int) * 1019341499034790648118692132363813681 + (50471497728479382516900000000000000 : Int) * 25483537475869766202967303309095342025000000) * (25483537475869766202967303309095342025000000 : Int) = (117098392174059786269859097416676842342537681 : Int) * 25483537475869766202967303309095342025000000 * 1019341499034790648118692132363813681 := rfl
  have hBridge21 : ((q11EdgeS003G007082P00U ^ 2) + (q11EdgeS003G007082Y ^ 2)) = N3.frac (117098392174059786269859097416676842342537681) (25483537475869766202967303309095342025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G007082P00LogArgument = N3.frac (117098392174059786269859097416676842342537681) (25483537475869766202967303309095342025000000) := rfl
  have hInt23 : (25483537475869766202967303309095342025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25483537475869766202967303309095342025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (117098392174059786269859097416676842342537681 : Int) * 25483537475869766202967303309095342025000000 = (117098392174059786269859097416676842342537681 : Int) * 25483537475869766202967303309095342025000000 := rfl
  have hBridge26 : ((q11EdgeS003G007082P00U ^ 2) + (q11EdgeS003G007082Y ^ 2)) = q11EdgeS003G007082P00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G007082P00AtanArgument_exact : q11EdgeS003G007082P00U / q11EdgeS003G007082Y = q11EdgeS003G007082P00AtanArgument := by
  have hBridge1 : q11EdgeS003G007082P00U = N3.frac (10762741506272823316791) (5048122173231326045000) := rfl
  have hBridge2 : q11EdgeS003G007082Y = N3.frac (224658624870000000) (1009624434646265209) := rfl
  have hInt3 : (5048122173231326045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1009624434646265209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (124810347150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (224658624870000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (10762741506272823316791 : Int) * 1009624434646265209 * (124810347150000000000 : Int) = (1195860167363647035199 : Int) * 5048122173231326045000 * (224658624870000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G007082P00U / q11EdgeS003G007082Y) = N3.frac (1195860167363647035199) (124810347150000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G007082P00AtanArgument = N3.frac (1195860167363647035199) (124810347150000000000) := rfl
  have hInt10 : (124810347150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (124810347150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1195860167363647035199 : Int) * 124810347150000000000 = (1195860167363647035199 : Int) * 124810347150000000000 := rfl
  have hBridge13 : (q11EdgeS003G007082P00U / q11EdgeS003G007082Y) = q11EdgeS003G007082P00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G007082P00LogK : Int := 2
def q11EdgeS003G007082P00LogDown : Rat := ((1263080566337 : Rat) / 1099511627776)
def q11EdgeS003G007082P00LogUp : Rat := ((631540283169 : Rat) / 549755813888)
def q11EdgeS003G007082P00LogY : Rat := ((163568938561 : Rat) / 2362592194113)
theorem q11EdgeS003G007082P00LogK_exact : logRed q11EdgeS003G007082P00LogArgument = q11EdgeS003G007082P00LogK := by
  have hBridge1 : q11EdgeS003G007082P00LogArgument = N3.frac (117098392174059786269859097416676842342537681) (25483537475869766202967303309095342025000000) := rfl
  have hInt2 : (25483537475869766202967303309095342025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-8907476852347099678957130975456028901627279 : Int) * 117098392174059786269859097416676842342537681 + (40930393542307863693307718990385513094482451 : Int) * 25483537475869766202967303309095342025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G007082P00LogArgument.num = (117098392174059786269859097416676842342537681 : Int) ∧ q11EdgeS003G007082P00LogArgument.den = (25483537475869766202967303309095342025000000 : Nat) := N3.canonical hInt2 (-8907476852347099678957130975456028901627279) (40930393542307863693307718990385513094482451) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 117098392174059786269859097416676842342537681 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (117098392174059786269859097416676842342537681 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 117098392174059786269859097416676842342537681 = 146 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25483537475869766202967303309095342025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25483537475869766202967303309095342025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25483537475869766202967303309095342025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (25483537475869766202967303309095342025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (101934149903479064811869213236381368100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (117098392174059786269859097416676842342537681 : Int) * 1 * (101934149903479064811869213236381368100000000 : Int) = (117098392174059786269859097416676842342537681 : Int) * 25483537475869766202967303309095342025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS003G007082P00LogArgument / pow2z (2 : Int)) = N3.frac (117098392174059786269859097416676842342537681) (101934149903479064811869213236381368100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (101934149903479064811869213236381368100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 101934149903479064811869213236381368099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (117098392174059786269859097416676842342537681 : Int) * 3 ≤ (4 : Int) * 101934149903479064811869213236381368100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 56441423091736900437899560695494945372386957 rfl
  have hBridge42 : (q11EdgeS003G007082P00LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (101934149903479064811869213236381368100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 101934149903479064811869213236381368099999999 rfl
  have hInt45 : (2 : Int) * 101934149903479064811869213236381368100000000 ≤ (117098392174059786269859097416676842342537681 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 147426876715221229185838865777267790827613043 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G007082P00LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (146 : Int) - 144 = 2 := rfl
  have he : (Nat.log2 q11EdgeS003G007082P00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G007082P00LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 117098392174059786269859097416676842342537681 : Int) - (Nat.log2 25483537475869766202967303309095342025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G007082P00LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS003G007082P00LogDown_exact : rdn (q11EdgeS003G007082P00LogArgument / pow2z q11EdgeS003G007082P00LogK) = q11EdgeS003G007082P00LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G007082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G007082P00LogK]
  have hBridge8 : pow2z q11EdgeS003G007082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G007082P00LogArgument = N3.frac (117098392174059786269859097416676842342537681) (25483537475869766202967303309095342025000000) := rfl
  have hInt10 : (25483537475869766202967303309095342025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (101934149903479064811869213236381368100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (117098392174059786269859097416676842342537681 : Int) * 1 * (101934149903479064811869213236381368100000000 : Int) = (117098392174059786269859097416676842342537681 : Int) * 25483537475869766202967303309095342025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G007082P00LogArgument / pow2z q11EdgeS003G007082P00LogK) = N3.frac (117098392174059786269859097416676842342537681) (101934149903479064811869213236381368100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (101934149903479064811869213236381368100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1263080566337 : Int) * 101934149903479064811869213236381368100000000 ≤ (117098392174059786269859097416676842342537681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 85904054716537192589316380344460953226227456 rfl
  have hInt18 : (117098392174059786269859097416676842342537681 : Int) * 1099511627776 < ((1263080566337 : Int)+1) * 101934149903479064811869213236381368100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16030095186941872222552832891920414873772543 rfl
  have hBridge19 : (rdn (q11EdgeS003G007082P00LogArgument / pow2z q11EdgeS003G007082P00LogK)) = N3.frac (1263080566337) 1099511627776 := root129_rdn_cert (1263080566337 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G007082P00LogDown = N3.frac (1263080566337) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1263080566337 : Int) * 1099511627776 = (1263080566337 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G007082P00LogArgument / pow2z q11EdgeS003G007082P00LogK)) = q11EdgeS003G007082P00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G007082P00LogUp_exact : rup (q11EdgeS003G007082P00LogArgument / pow2z q11EdgeS003G007082P00LogK) = q11EdgeS003G007082P00LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G007082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G007082P00LogK]
  have hBridge8 : pow2z q11EdgeS003G007082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G007082P00LogArgument = N3.frac (117098392174059786269859097416676842342537681) (25483537475869766202967303309095342025000000) := rfl
  have hInt10 : (25483537475869766202967303309095342025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (101934149903479064811869213236381368100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (117098392174059786269859097416676842342537681 : Int) * 1 * (101934149903479064811869213236381368100000000 : Int) = (117098392174059786269859097416676842342537681 : Int) * 25483537475869766202967303309095342025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G007082P00LogArgument / pow2z q11EdgeS003G007082P00LogK) = N3.frac (117098392174059786269859097416676842342537681) (101934149903479064811869213236381368100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (101934149903479064811869213236381368100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1263080566338 : Int)-1) * 101934149903479064811869213236381368100000000 < (117098392174059786269859097416676842342537681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 85904054716537192589316380344460953226227455 rfl
  have hInt18 : (117098392174059786269859097416676842342537681 : Int) * 1099511627776 ≤ (1263080566338 : Int) * 101934149903479064811869213236381368100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16030095186941872222552832891920414873772544 rfl
  have hBridge19 : (rup (q11EdgeS003G007082P00LogArgument / pow2z q11EdgeS003G007082P00LogK)) = N3.frac (1263080566338) 1099511627776 := root129_rup_cert (1263080566338 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G007082P00LogUp = N3.frac (631540283169) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1263080566338 : Int) * 549755813888 = (631540283169 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G007082P00LogArgument / pow2z q11EdgeS003G007082P00LogK)) = q11EdgeS003G007082P00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G007082P00LogY_exact : logCoordinate q11EdgeS003G007082P00LogDown = q11EdgeS003G007082P00LogY := by
  have hBridge1 : q11EdgeS003G007082P00LogDown = N3.frac (1263080566337) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1263080566337 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (163568938561 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G007082P00LogDown - (1 : Rat)) = N3.frac (163568938561) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1263080566337 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2362592194113 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G007082P00LogDown + (1 : Rat)) = N3.frac (2362592194113) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2362592194113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2362592194113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (163568938561 : Int) * 1099511627776 * (2362592194113 : Int) = (163568938561 : Int) * 1099511627776 * (2362592194113 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G007082P00LogDown - (1 : Rat)) / (q11EdgeS003G007082P00LogDown + (1 : Rat))) = N3.frac (163568938561) (2362592194113) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G007082P00LogDown = ((q11EdgeS003G007082P00LogDown - (1 : Rat)) / (q11EdgeS003G007082P00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G007082P00LogDown = N3.frac (163568938561) (2362592194113) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G007082P00LogY = N3.frac (163568938561) (2362592194113) := rfl
  have hInt23 : (2362592194113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2362592194113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (163568938561 : Int) * 2362592194113 = (163568938561 : Int) * 2362592194113 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G007082P00LogDown = q11EdgeS003G007082P00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G007082P00LogH0 : Rat := ((99500305045625242997830124046800094378123106441546034504438588842216525960765415174602547401266329998479653637966178809280988 : Rat) / 99341126897320298168677283799763381323058329682007446969340872732388459922398463815244333934211225040191704705349215618805565)
def q11EdgeS003G007082P00LogH1 : Rat := ((5949517926319134533431153345479249863034863113264193002954891464814546075990647381575917158349580063 : Rat) / 17797194744996734875239698806239677920414901340365297343405447272977055257889937347386984934265885885)
def q11EdgeS003G007082P00LogH2 : Rat := ((639873199684950326479916281716227207170349897087418672759026140351842999008 : Rat) / 3188408977066711534126958471392687226825421352747330382046528076137104751165)
def q11EdgeS003G007082P00LogH3 : Rat := ((114669750786860432758196855737340747782550708817085 : Rat) / 799695273945154690581514242181413915274552912063599)
def q11EdgeS003G007082P00LogH4 : Rat := ((2283001993017711997228924 : Rat) / 20466753544173491396808153)
def q11EdgeS003G007082P00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G007082P00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G007082P00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G007082P00LogP1 : Rat := ((26754797661972192750721 : Rat) / 5581841875683679471856769)
def q11EdgeS003G007082P00LogP2 : Rat := ((715819197933072711588007892471716464446019841 : Rat) / 31156958725135897035643412033042100595112451119361)
def q11EdgeS003G007082P00LogP3 : Rat := ((19151597803254584053595215074290266856674297320008552727641933055361 : Rat) / 173913216930911538225106825712328394190477528331672566293446985971114804609)
def q11EdgeS003G007082P00LogP4 : Rat := ((512397124129547528173705493947730607564573171078370718387028473822623444739658146565665281 : Rat) / 970756076999821902285801753067618795658994618565379855094842578526021195884905673493835541869048321)
def q11EdgeS003G007082P00LogP5 : Rat := ((13709081378662493637339221845343893505191145420794632705813118054745591532455335362256689434234578449788757417601 : Rat) / 5418606921672016263746033661805275344894090709927678925600411239948461450312643480831509123684248638555911165746320851934849)
def q11EdgeS003G007082P00LogP6 : Rat := ((366783698417625809612090723576524884374527682335198966038377969038121548691206437436861900389567586736880784950801635086459108690840321 : Rat) / 30245807023258295715066812006999570490559552031920574888030320155931360024496502152504121693934691368843776394373084930042962333814271460776247642881)
theorem q11EdgeS003G007082P00LogH6_exact : hsum (q11EdgeS003G007082P00LogY ^ 2) 6 0 = q11EdgeS003G007082P00LogH6 := by
  have hBridge1 : q11EdgeS003G007082P00LogY = N3.frac (163568938561) (2362592194113) := rfl
  have hInt2 : (2362592194113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2362592194113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5581841875683679471856769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (163568938561 : Int) * (163568938561 : Int) * (5581841875683679471856769 : Int) = (26754797661972192750721 : Int) * 2362592194113 * 2362592194113 := rfl
  have hBridge6 : (q11EdgeS003G007082P00LogY * q11EdgeS003G007082P00LogY) = N3.frac (26754797661972192750721) (5581841875683679471856769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082P00LogY ^ 2) = (q11EdgeS003G007082P00LogY * q11EdgeS003G007082P00LogY) := pow_two q11EdgeS003G007082P00LogY
  have hBridge8 : (q11EdgeS003G007082P00LogY ^ 2) = N3.frac (26754797661972192750721) (5581841875683679471856769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G007082P00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G007082P00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G007082P00LogH5_exact : hsum (q11EdgeS003G007082P00LogY ^ 2) 5 1 = q11EdgeS003G007082P00LogH5 := by
  have hBridge1 : q11EdgeS003G007082P00LogY = N3.frac (163568938561) (2362592194113) := rfl
  have hInt2 : (2362592194113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2362592194113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5581841875683679471856769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (163568938561 : Int) * (163568938561 : Int) * (5581841875683679471856769 : Int) = (26754797661972192750721 : Int) * 2362592194113 * 2362592194113 := rfl
  have hBridge6 : (q11EdgeS003G007082P00LogY * q11EdgeS003G007082P00LogY) = N3.frac (26754797661972192750721) (5581841875683679471856769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082P00LogY ^ 2) = (q11EdgeS003G007082P00LogY * q11EdgeS003G007082P00LogY) := pow_two q11EdgeS003G007082P00LogY
  have hBridge8 : (q11EdgeS003G007082P00LogY ^ 2) = N3.frac (26754797661972192750721) (5581841875683679471856769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G007082P00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G007082P00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5581841875683679471856769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (26754797661972192750721 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5581841875683679471856769 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G007082P00LogY ^ 2) * q11EdgeS003G007082P00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G007082P00LogY ^ 2) * q11EdgeS003G007082P00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G007082P00LogY ^ 2) * q11EdgeS003G007082P00LogH6)) = q11EdgeS003G007082P00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G007082P00LogY ^ 2) 5 0 q11EdgeS003G007082P00LogH6 q11EdgeS003G007082P00LogH5 q11EdgeS003G007082P00LogH6_exact hBridge32
theorem q11EdgeS003G007082P00LogH4_exact : hsum (q11EdgeS003G007082P00LogY ^ 2) 4 2 = q11EdgeS003G007082P00LogH4 := by
  have hBridge1 : q11EdgeS003G007082P00LogY = N3.frac (163568938561) (2362592194113) := rfl
  have hInt2 : (2362592194113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2362592194113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5581841875683679471856769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (163568938561 : Int) * (163568938561 : Int) * (5581841875683679471856769 : Int) = (26754797661972192750721 : Int) * 2362592194113 * 2362592194113 := rfl
  have hBridge6 : (q11EdgeS003G007082P00LogY * q11EdgeS003G007082P00LogY) = N3.frac (26754797661972192750721) (5581841875683679471856769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082P00LogY ^ 2) = (q11EdgeS003G007082P00LogY * q11EdgeS003G007082P00LogY) := pow_two q11EdgeS003G007082P00LogY
  have hBridge8 : (q11EdgeS003G007082P00LogY ^ 2) = N3.frac (26754797661972192750721) (5581841875683679471856769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G007082P00LogH4 = N3.frac (2283001993017711997228924) (20466753544173491396808153) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G007082P00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5581841875683679471856769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (61400260632520474190424459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (26754797661972192750721 : Int) * (1 : Int) * (61400260632520474190424459 : Int) = (26754797661972192750721 : Int) * 5581841875683679471856769 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G007082P00LogY ^ 2) * q11EdgeS003G007082P00LogH5) = N3.frac (26754797661972192750721) (61400260632520474190424459) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (61400260632520474190424459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (20466753544173491396808153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 61400260632520474190424459 + (26754797661972192750721 : Int) * 9) * (20466753544173491396808153 : Int) = (2283001993017711997228924 : Int) * 9 * 61400260632520474190424459 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G007082P00LogY ^ 2) * q11EdgeS003G007082P00LogH5)) = N3.frac (2283001993017711997228924) (20466753544173491396808153) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (20466753544173491396808153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (20466753544173491396808153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2283001993017711997228924 : Int) * 20466753544173491396808153 = (2283001993017711997228924 : Int) * 20466753544173491396808153 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G007082P00LogY ^ 2) * q11EdgeS003G007082P00LogH5)) = q11EdgeS003G007082P00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G007082P00LogY ^ 2) 4 1 q11EdgeS003G007082P00LogH5 q11EdgeS003G007082P00LogH4 q11EdgeS003G007082P00LogH5_exact hBridge32
theorem q11EdgeS003G007082P00LogH3_exact : hsum (q11EdgeS003G007082P00LogY ^ 2) 3 3 = q11EdgeS003G007082P00LogH3 := by
  have hBridge1 : q11EdgeS003G007082P00LogY = N3.frac (163568938561) (2362592194113) := rfl
  have hInt2 : (2362592194113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2362592194113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5581841875683679471856769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (163568938561 : Int) * (163568938561 : Int) * (5581841875683679471856769 : Int) = (26754797661972192750721 : Int) * 2362592194113 * 2362592194113 := rfl
  have hBridge6 : (q11EdgeS003G007082P00LogY * q11EdgeS003G007082P00LogY) = N3.frac (26754797661972192750721) (5581841875683679471856769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082P00LogY ^ 2) = (q11EdgeS003G007082P00LogY * q11EdgeS003G007082P00LogY) := pow_two q11EdgeS003G007082P00LogY
  have hBridge8 : (q11EdgeS003G007082P00LogY ^ 2) = N3.frac (26754797661972192750721) (5581841875683679471856769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G007082P00LogH3 = N3.frac (114669750786860432758196855737340747782550708817085) (799695273945154690581514242181413915274552912063599) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G007082P00LogH4 = N3.frac (2283001993017711997228924) (20466753544173491396808153) := rfl
  have hInt19 : (5581841875683679471856769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (20466753544173491396808153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (114242181992164955797359177454487702182078987437657 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (26754797661972192750721 : Int) * (2283001993017711997228924 : Int) * (114242181992164955797359177454487702182078987437657 : Int) = (61081256385068137262525468979006514353103054204 : Int) * 5581841875683679471856769 * 20466753544173491396808153 := rfl
  have hBridge23 : ((q11EdgeS003G007082P00LogY ^ 2) * q11EdgeS003G007082P00LogH4) = N3.frac (61081256385068137262525468979006514353103054204) (114242181992164955797359177454487702182078987437657) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (114242181992164955797359177454487702182078987437657 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (799695273945154690581514242181413915274552912063599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 114242181992164955797359177454487702182078987437657 + (61081256385068137262525468979006514353103054204 : Int) * 7) * (799695273945154690581514242181413915274552912063599 : Int) = (114669750786860432758196855737340747782550708817085 : Int) * 7 * 114242181992164955797359177454487702182078987437657 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G007082P00LogY ^ 2) * q11EdgeS003G007082P00LogH4)) = N3.frac (114669750786860432758196855737340747782550708817085) (799695273945154690581514242181413915274552912063599) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (799695273945154690581514242181413915274552912063599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (799695273945154690581514242181413915274552912063599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (114669750786860432758196855737340747782550708817085 : Int) * 799695273945154690581514242181413915274552912063599 = (114669750786860432758196855737340747782550708817085 : Int) * 799695273945154690581514242181413915274552912063599 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G007082P00LogY ^ 2) * q11EdgeS003G007082P00LogH4)) = q11EdgeS003G007082P00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G007082P00LogY ^ 2) 3 2 q11EdgeS003G007082P00LogH4 q11EdgeS003G007082P00LogH3 q11EdgeS003G007082P00LogH4_exact hBridge32
theorem q11EdgeS003G007082P00LogH2_exact : hsum (q11EdgeS003G007082P00LogY ^ 2) 2 4 = q11EdgeS003G007082P00LogH2 := by
  have hBridge1 : q11EdgeS003G007082P00LogY = N3.frac (163568938561) (2362592194113) := rfl
  have hInt2 : (2362592194113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2362592194113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5581841875683679471856769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (163568938561 : Int) * (163568938561 : Int) * (5581841875683679471856769 : Int) = (26754797661972192750721 : Int) * 2362592194113 * 2362592194113 := rfl
  have hBridge6 : (q11EdgeS003G007082P00LogY * q11EdgeS003G007082P00LogY) = N3.frac (26754797661972192750721) (5581841875683679471856769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082P00LogY ^ 2) = (q11EdgeS003G007082P00LogY * q11EdgeS003G007082P00LogY) := pow_two q11EdgeS003G007082P00LogY
  have hBridge8 : (q11EdgeS003G007082P00LogY ^ 2) = N3.frac (26754797661972192750721) (5581841875683679471856769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G007082P00LogH2 = N3.frac (639873199684950326479916281716227207170349897087418672759026140351842999008) (3188408977066711534126958471392687226825421352747330382046528076137104751165) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G007082P00LogH3 = N3.frac (114669750786860432758196855737340747782550708817085) (799695273945154690581514242181413915274552912063599) := rfl
  have hInt19 : (5581841875683679471856769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (799695273945154690581514242181413915274552912063599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (637681795413342306825391694278537445365084270549466076409305615227420950233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (26754797661972192750721 : Int) * (114669750786860432758196855737340747782550708817085 : Int) * (637681795413342306825391694278537445365084270549466076409305615227420950233 : Int) = (438280854321603930904917487537952361053125307590519269944105024884409755 : Int) * 5581841875683679471856769 * 799695273945154690581514242181413915274552912063599 := rfl
  have hBridge23 : ((q11EdgeS003G007082P00LogY ^ 2) * q11EdgeS003G007082P00LogH3) = N3.frac (438280854321603930904917487537952361053125307590519269944105024884409755) (637681795413342306825391694278537445365084270549466076409305615227420950233) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (637681795413342306825391694278537445365084270549466076409305615227420950233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3188408977066711534126958471392687226825421352747330382046528076137104751165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 637681795413342306825391694278537445365084270549466076409305615227420950233 + (438280854321603930904917487537952361053125307590519269944105024884409755 : Int) * 5) * (3188408977066711534126958471392687226825421352747330382046528076137104751165 : Int) = (639873199684950326479916281716227207170349897087418672759026140351842999008 : Int) * 5 * 637681795413342306825391694278537445365084270549466076409305615227420950233 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G007082P00LogY ^ 2) * q11EdgeS003G007082P00LogH3)) = N3.frac (639873199684950326479916281716227207170349897087418672759026140351842999008) (3188408977066711534126958471392687226825421352747330382046528076137104751165) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3188408977066711534126958471392687226825421352747330382046528076137104751165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3188408977066711534126958471392687226825421352747330382046528076137104751165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (639873199684950326479916281716227207170349897087418672759026140351842999008 : Int) * 3188408977066711534126958471392687226825421352747330382046528076137104751165 = (639873199684950326479916281716227207170349897087418672759026140351842999008 : Int) * 3188408977066711534126958471392687226825421352747330382046528076137104751165 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G007082P00LogY ^ 2) * q11EdgeS003G007082P00LogH3)) = q11EdgeS003G007082P00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G007082P00LogY ^ 2) 2 3 q11EdgeS003G007082P00LogH3 q11EdgeS003G007082P00LogH2 q11EdgeS003G007082P00LogH3_exact hBridge32
theorem q11EdgeS003G007082P00LogH1_exact : hsum (q11EdgeS003G007082P00LogY ^ 2) 1 5 = q11EdgeS003G007082P00LogH1 := by
  have hBridge1 : q11EdgeS003G007082P00LogY = N3.frac (163568938561) (2362592194113) := rfl
  have hInt2 : (2362592194113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2362592194113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5581841875683679471856769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (163568938561 : Int) * (163568938561 : Int) * (5581841875683679471856769 : Int) = (26754797661972192750721 : Int) * 2362592194113 * 2362592194113 := rfl
  have hBridge6 : (q11EdgeS003G007082P00LogY * q11EdgeS003G007082P00LogY) = N3.frac (26754797661972192750721) (5581841875683679471856769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082P00LogY ^ 2) = (q11EdgeS003G007082P00LogY * q11EdgeS003G007082P00LogY) := pow_two q11EdgeS003G007082P00LogY
  have hBridge8 : (q11EdgeS003G007082P00LogY ^ 2) = N3.frac (26754797661972192750721) (5581841875683679471856769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G007082P00LogH1 = N3.frac (5949517926319134533431153345479249863034863113264193002954891464814546075990647381575917158349580063) (17797194744996734875239698806239677920414901340365297343405447272977055257889937347386984934265885885) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G007082P00LogH2 = N3.frac (639873199684950326479916281716227207170349897087418672759026140351842999008) (3188408977066711534126958471392687226825421352747330382046528076137104751165) := rfl
  have hInt19 : (5581841875683679471856769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3188408977066711534126958471392687226825421352747330382046528076137104751165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (17797194744996734875239698806239677920414901340365297343405447272977055257889937347386984934265885885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (26754797661972192750721 : Int) * (639873199684950326479916281716227207170349897087418672759026140351842999008 : Int) * (17797194744996734875239698806239677920414901340365297343405447272977055257889937347386984934265885885 : Int) = (17119677986889575017920410066023889563229333142427221819742373822194323360668265780255513594284768 : Int) * 5581841875683679471856769 * 3188408977066711534126958471392687226825421352747330382046528076137104751165 := rfl
  have hBridge23 : ((q11EdgeS003G007082P00LogY ^ 2) * q11EdgeS003G007082P00LogH2) = N3.frac (17119677986889575017920410066023889563229333142427221819742373822194323360668265780255513594284768) (17797194744996734875239698806239677920414901340365297343405447272977055257889937347386984934265885885) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (17797194744996734875239698806239677920414901340365297343405447272977055257889937347386984934265885885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (17797194744996734875239698806239677920414901340365297343405447272977055257889937347386984934265885885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 17797194744996734875239698806239677920414901340365297343405447272977055257889937347386984934265885885 + (17119677986889575017920410066023889563229333142427221819742373822194323360668265780255513594284768 : Int) * 3) * (17797194744996734875239698806239677920414901340365297343405447272977055257889937347386984934265885885 : Int) = (5949517926319134533431153345479249863034863113264193002954891464814546075990647381575917158349580063 : Int) * 3 * 17797194744996734875239698806239677920414901340365297343405447272977055257889937347386984934265885885 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G007082P00LogY ^ 2) * q11EdgeS003G007082P00LogH2)) = N3.frac (5949517926319134533431153345479249863034863113264193002954891464814546075990647381575917158349580063) (17797194744996734875239698806239677920414901340365297343405447272977055257889937347386984934265885885) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (17797194744996734875239698806239677920414901340365297343405447272977055257889937347386984934265885885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (17797194744996734875239698806239677920414901340365297343405447272977055257889937347386984934265885885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5949517926319134533431153345479249863034863113264193002954891464814546075990647381575917158349580063 : Int) * 17797194744996734875239698806239677920414901340365297343405447272977055257889937347386984934265885885 = (5949517926319134533431153345479249863034863113264193002954891464814546075990647381575917158349580063 : Int) * 17797194744996734875239698806239677920414901340365297343405447272977055257889937347386984934265885885 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G007082P00LogY ^ 2) * q11EdgeS003G007082P00LogH2)) = q11EdgeS003G007082P00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G007082P00LogY ^ 2) 1 4 q11EdgeS003G007082P00LogH2 q11EdgeS003G007082P00LogH1 q11EdgeS003G007082P00LogH2_exact hBridge32
theorem q11EdgeS003G007082P00LogH0_exact : hsum (q11EdgeS003G007082P00LogY ^ 2) 0 6 = q11EdgeS003G007082P00LogH0 := by
  have hBridge1 : q11EdgeS003G007082P00LogY = N3.frac (163568938561) (2362592194113) := rfl
  have hInt2 : (2362592194113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2362592194113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5581841875683679471856769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (163568938561 : Int) * (163568938561 : Int) * (5581841875683679471856769 : Int) = (26754797661972192750721 : Int) * 2362592194113 * 2362592194113 := rfl
  have hBridge6 : (q11EdgeS003G007082P00LogY * q11EdgeS003G007082P00LogY) = N3.frac (26754797661972192750721) (5581841875683679471856769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082P00LogY ^ 2) = (q11EdgeS003G007082P00LogY * q11EdgeS003G007082P00LogY) := pow_two q11EdgeS003G007082P00LogY
  have hBridge8 : (q11EdgeS003G007082P00LogY ^ 2) = N3.frac (26754797661972192750721) (5581841875683679471856769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G007082P00LogH0 = N3.frac (99500305045625242997830124046800094378123106441546034504438588842216525960765415174602547401266329998479653637966178809280988) (99341126897320298168677283799763381323058329682007446969340872732388459922398463815244333934211225040191704705349215618805565) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G007082P00LogH1 = N3.frac (5949517926319134533431153345479249863034863113264193002954891464814546075990647381575917158349580063) (17797194744996734875239698806239677920414901340365297343405447272977055257889937347386984934265885885) := rfl
  have hInt19 : (5581841875683679471856769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (17797194744996734875239698806239677920414901340365297343405447272977055257889937347386984934265885885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (99341126897320298168677283799763381323058329682007446969340872732388459922398463815244333934211225040191704705349215618805565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (26754797661972192750721 : Int) * (5949517926319134533431153345479249863034863113264193002954891464814546075990647381575917158349580063 : Int) * (99341126897320298168677283799763381323058329682007446969340872732388459922398463815244333934211225040191704705349215618805565 : Int) = (159178148304944829152840247036713055064776759538587535097716109828066038366951359358213467055104958287948932616963190475423 : Int) * 5581841875683679471856769 * 17797194744996734875239698806239677920414901340365297343405447272977055257889937347386984934265885885 := rfl
  have hBridge23 : ((q11EdgeS003G007082P00LogY ^ 2) * q11EdgeS003G007082P00LogH1) = N3.frac (159178148304944829152840247036713055064776759538587535097716109828066038366951359358213467055104958287948932616963190475423) (99341126897320298168677283799763381323058329682007446969340872732388459922398463815244333934211225040191704705349215618805565) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (99341126897320298168677283799763381323058329682007446969340872732388459922398463815244333934211225040191704705349215618805565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (99341126897320298168677283799763381323058329682007446969340872732388459922398463815244333934211225040191704705349215618805565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 99341126897320298168677283799763381323058329682007446969340872732388459922398463815244333934211225040191704705349215618805565 + (159178148304944829152840247036713055064776759538587535097716109828066038366951359358213467055104958287948932616963190475423 : Int) * 1) * (99341126897320298168677283799763381323058329682007446969340872732388459922398463815244333934211225040191704705349215618805565 : Int) = (99500305045625242997830124046800094378123106441546034504438588842216525960765415174602547401266329998479653637966178809280988 : Int) * 1 * 99341126897320298168677283799763381323058329682007446969340872732388459922398463815244333934211225040191704705349215618805565 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G007082P00LogY ^ 2) * q11EdgeS003G007082P00LogH1)) = N3.frac (99500305045625242997830124046800094378123106441546034504438588842216525960765415174602547401266329998479653637966178809280988) (99341126897320298168677283799763381323058329682007446969340872732388459922398463815244333934211225040191704705349215618805565) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (99341126897320298168677283799763381323058329682007446969340872732388459922398463815244333934211225040191704705349215618805565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (99341126897320298168677283799763381323058329682007446969340872732388459922398463815244333934211225040191704705349215618805565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (99500305045625242997830124046800094378123106441546034504438588842216525960765415174602547401266329998479653637966178809280988 : Int) * 99341126897320298168677283799763381323058329682007446969340872732388459922398463815244333934211225040191704705349215618805565 = (99500305045625242997830124046800094378123106441546034504438588842216525960765415174602547401266329998479653637966178809280988 : Int) * 99341126897320298168677283799763381323058329682007446969340872732388459922398463815244333934211225040191704705349215618805565 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G007082P00LogY ^ 2) * q11EdgeS003G007082P00LogH1)) = q11EdgeS003G007082P00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G007082P00LogY ^ 2) 0 5 q11EdgeS003G007082P00LogH1 q11EdgeS003G007082P00LogH0 q11EdgeS003G007082P00LogH1_exact hBridge32
theorem q11EdgeS003G007082P00LogP0_exact : (q11EdgeS003G007082P00LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G007082P00LogP0 := by
  have hBridge1 : q11EdgeS003G007082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G007082P00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G007082P00LogP1_exact : (q11EdgeS003G007082P00LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G007082P00LogP1 := by
  have hBridge1 : q11EdgeS003G007082P00LogP1 = N3.frac (26754797661972192750721) (5581841875683679471856769) := rfl
  have hBridge2 : q11EdgeS003G007082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G007082P00LogY = N3.frac (163568938561) (2362592194113) := rfl
  have hInt4 : (2362592194113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2362592194113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5581841875683679471856769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (163568938561 : Int) * (163568938561 : Int) * (5581841875683679471856769 : Int) = (26754797661972192750721 : Int) * 2362592194113 * 2362592194113 := rfl
  have hBridge8 : (q11EdgeS003G007082P00LogY * q11EdgeS003G007082P00LogY) = N3.frac (26754797661972192750721) (5581841875683679471856769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G007082P00LogY ^ 2) = (q11EdgeS003G007082P00LogY * q11EdgeS003G007082P00LogY) := pow_two q11EdgeS003G007082P00LogY
  have hBridge10 : (q11EdgeS003G007082P00LogY ^ 2) = N3.frac (26754797661972192750721) (5581841875683679471856769) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5581841875683679471856769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5581841875683679471856769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (26754797661972192750721 : Int) * (5581841875683679471856769 : Int) = (26754797661972192750721 : Int) * 1 * 5581841875683679471856769 := rfl
  have hBridge15 : (q11EdgeS003G007082P00LogP0 * (q11EdgeS003G007082P00LogY ^ 2)) = N3.frac (26754797661972192750721) (5581841875683679471856769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5581841875683679471856769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5581841875683679471856769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (26754797661972192750721 : Int) * 5581841875683679471856769 = (26754797661972192750721 : Int) * 5581841875683679471856769 := rfl
  have hBridge19 : (q11EdgeS003G007082P00LogP0 * (q11EdgeS003G007082P00LogY ^ 2)) = q11EdgeS003G007082P00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G007082P00LogY ^ 2) 0 q11EdgeS003G007082P00LogP0 q11EdgeS003G007082P00LogP1 q11EdgeS003G007082P00LogP0_exact hBridge19
theorem q11EdgeS003G007082P00LogP2_exact : (q11EdgeS003G007082P00LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G007082P00LogP2 := by
  have hBridge1 : q11EdgeS003G007082P00LogP2 = N3.frac (715819197933072711588007892471716464446019841) (31156958725135897035643412033042100595112451119361) := rfl
  have hBridge2 : q11EdgeS003G007082P00LogP1 = N3.frac (26754797661972192750721) (5581841875683679471856769) := rfl
  have hBridge3 : q11EdgeS003G007082P00LogY = N3.frac (163568938561) (2362592194113) := rfl
  have hInt4 : (2362592194113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2362592194113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5581841875683679471856769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (163568938561 : Int) * (163568938561 : Int) * (5581841875683679471856769 : Int) = (26754797661972192750721 : Int) * 2362592194113 * 2362592194113 := rfl
  have hBridge8 : (q11EdgeS003G007082P00LogY * q11EdgeS003G007082P00LogY) = N3.frac (26754797661972192750721) (5581841875683679471856769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G007082P00LogY ^ 2) = (q11EdgeS003G007082P00LogY * q11EdgeS003G007082P00LogY) := pow_two q11EdgeS003G007082P00LogY
  have hBridge10 : (q11EdgeS003G007082P00LogY ^ 2) = N3.frac (26754797661972192750721) (5581841875683679471856769) := hBridge9.trans hBridge8
  have hInt11 : (5581841875683679471856769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5581841875683679471856769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (31156958725135897035643412033042100595112451119361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (26754797661972192750721 : Int) * (26754797661972192750721 : Int) * (31156958725135897035643412033042100595112451119361 : Int) = (715819197933072711588007892471716464446019841 : Int) * 5581841875683679471856769 * 5581841875683679471856769 := rfl
  have hBridge15 : (q11EdgeS003G007082P00LogP1 * (q11EdgeS003G007082P00LogY ^ 2)) = N3.frac (715819197933072711588007892471716464446019841) (31156958725135897035643412033042100595112451119361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (31156958725135897035643412033042100595112451119361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (31156958725135897035643412033042100595112451119361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (715819197933072711588007892471716464446019841 : Int) * 31156958725135897035643412033042100595112451119361 = (715819197933072711588007892471716464446019841 : Int) * 31156958725135897035643412033042100595112451119361 := rfl
  have hBridge19 : (q11EdgeS003G007082P00LogP1 * (q11EdgeS003G007082P00LogY ^ 2)) = q11EdgeS003G007082P00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G007082P00LogY ^ 2) 1 q11EdgeS003G007082P00LogP1 q11EdgeS003G007082P00LogP2 q11EdgeS003G007082P00LogP1_exact hBridge19
theorem q11EdgeS003G007082P00LogP3_exact : (q11EdgeS003G007082P00LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G007082P00LogP3 := by
  have hBridge1 : q11EdgeS003G007082P00LogP3 = N3.frac (19151597803254584053595215074290266856674297320008552727641933055361) (173913216930911538225106825712328394190477528331672566293446985971114804609) := rfl
  have hBridge2 : q11EdgeS003G007082P00LogP2 = N3.frac (715819197933072711588007892471716464446019841) (31156958725135897035643412033042100595112451119361) := rfl
  have hBridge3 : q11EdgeS003G007082P00LogY = N3.frac (163568938561) (2362592194113) := rfl
  have hInt4 : (2362592194113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2362592194113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5581841875683679471856769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (163568938561 : Int) * (163568938561 : Int) * (5581841875683679471856769 : Int) = (26754797661972192750721 : Int) * 2362592194113 * 2362592194113 := rfl
  have hBridge8 : (q11EdgeS003G007082P00LogY * q11EdgeS003G007082P00LogY) = N3.frac (26754797661972192750721) (5581841875683679471856769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G007082P00LogY ^ 2) = (q11EdgeS003G007082P00LogY * q11EdgeS003G007082P00LogY) := pow_two q11EdgeS003G007082P00LogY
  have hBridge10 : (q11EdgeS003G007082P00LogY ^ 2) = N3.frac (26754797661972192750721) (5581841875683679471856769) := hBridge9.trans hBridge8
  have hInt11 : (31156958725135897035643412033042100595112451119361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5581841875683679471856769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (173913216930911538225106825712328394190477528331672566293446985971114804609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (715819197933072711588007892471716464446019841 : Int) * (26754797661972192750721 : Int) * (173913216930911538225106825712328394190477528331672566293446985971114804609 : Int) = (19151597803254584053595215074290266856674297320008552727641933055361 : Int) * 31156958725135897035643412033042100595112451119361 * 5581841875683679471856769 := rfl
  have hBridge15 : (q11EdgeS003G007082P00LogP2 * (q11EdgeS003G007082P00LogY ^ 2)) = N3.frac (19151597803254584053595215074290266856674297320008552727641933055361) (173913216930911538225106825712328394190477528331672566293446985971114804609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (173913216930911538225106825712328394190477528331672566293446985971114804609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (173913216930911538225106825712328394190477528331672566293446985971114804609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (19151597803254584053595215074290266856674297320008552727641933055361 : Int) * 173913216930911538225106825712328394190477528331672566293446985971114804609 = (19151597803254584053595215074290266856674297320008552727641933055361 : Int) * 173913216930911538225106825712328394190477528331672566293446985971114804609 := rfl
  have hBridge19 : (q11EdgeS003G007082P00LogP2 * (q11EdgeS003G007082P00LogY ^ 2)) = q11EdgeS003G007082P00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G007082P00LogY ^ 2) 2 q11EdgeS003G007082P00LogP2 q11EdgeS003G007082P00LogP3 q11EdgeS003G007082P00LogP2_exact hBridge19
theorem q11EdgeS003G007082P00LogP4_exact : (q11EdgeS003G007082P00LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G007082P00LogP4 := by
  have hBridge1 : q11EdgeS003G007082P00LogP4 = N3.frac (512397124129547528173705493947730607564573171078370718387028473822623444739658146565665281) (970756076999821902285801753067618795658994618565379855094842578526021195884905673493835541869048321) := rfl
  have hBridge2 : q11EdgeS003G007082P00LogP3 = N3.frac (19151597803254584053595215074290266856674297320008552727641933055361) (173913216930911538225106825712328394190477528331672566293446985971114804609) := rfl
  have hBridge3 : q11EdgeS003G007082P00LogY = N3.frac (163568938561) (2362592194113) := rfl
  have hInt4 : (2362592194113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2362592194113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5581841875683679471856769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (163568938561 : Int) * (163568938561 : Int) * (5581841875683679471856769 : Int) = (26754797661972192750721 : Int) * 2362592194113 * 2362592194113 := rfl
  have hBridge8 : (q11EdgeS003G007082P00LogY * q11EdgeS003G007082P00LogY) = N3.frac (26754797661972192750721) (5581841875683679471856769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G007082P00LogY ^ 2) = (q11EdgeS003G007082P00LogY * q11EdgeS003G007082P00LogY) := pow_two q11EdgeS003G007082P00LogY
  have hBridge10 : (q11EdgeS003G007082P00LogY ^ 2) = N3.frac (26754797661972192750721) (5581841875683679471856769) := hBridge9.trans hBridge8
  have hInt11 : (173913216930911538225106825712328394190477528331672566293446985971114804609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5581841875683679471856769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (970756076999821902285801753067618795658994618565379855094842578526021195884905673493835541869048321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19151597803254584053595215074290266856674297320008552727641933055361 : Int) * (26754797661972192750721 : Int) * (970756076999821902285801753067618795658994618565379855094842578526021195884905673493835541869048321 : Int) = (512397124129547528173705493947730607564573171078370718387028473822623444739658146565665281 : Int) * 173913216930911538225106825712328394190477528331672566293446985971114804609 * 5581841875683679471856769 := rfl
  have hBridge15 : (q11EdgeS003G007082P00LogP3 * (q11EdgeS003G007082P00LogY ^ 2)) = N3.frac (512397124129547528173705493947730607564573171078370718387028473822623444739658146565665281) (970756076999821902285801753067618795658994618565379855094842578526021195884905673493835541869048321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (970756076999821902285801753067618795658994618565379855094842578526021195884905673493835541869048321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (970756076999821902285801753067618795658994618565379855094842578526021195884905673493835541869048321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (512397124129547528173705493947730607564573171078370718387028473822623444739658146565665281 : Int) * 970756076999821902285801753067618795658994618565379855094842578526021195884905673493835541869048321 = (512397124129547528173705493947730607564573171078370718387028473822623444739658146565665281 : Int) * 970756076999821902285801753067618795658994618565379855094842578526021195884905673493835541869048321 := rfl
  have hBridge19 : (q11EdgeS003G007082P00LogP3 * (q11EdgeS003G007082P00LogY ^ 2)) = q11EdgeS003G007082P00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G007082P00LogY ^ 2) 3 q11EdgeS003G007082P00LogP3 q11EdgeS003G007082P00LogP4 q11EdgeS003G007082P00LogP3_exact hBridge19
theorem q11EdgeS003G007082P00LogP5_exact : (q11EdgeS003G007082P00LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G007082P00LogP5 := by
  have hBridge1 : q11EdgeS003G007082P00LogP5 = N3.frac (13709081378662493637339221845343893505191145420794632705813118054745591532455335362256689434234578449788757417601) (5418606921672016263746033661805275344894090709927678925600411239948461450312643480831509123684248638555911165746320851934849) := rfl
  have hBridge2 : q11EdgeS003G007082P00LogP4 = N3.frac (512397124129547528173705493947730607564573171078370718387028473822623444739658146565665281) (970756076999821902285801753067618795658994618565379855094842578526021195884905673493835541869048321) := rfl
  have hBridge3 : q11EdgeS003G007082P00LogY = N3.frac (163568938561) (2362592194113) := rfl
  have hInt4 : (2362592194113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2362592194113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5581841875683679471856769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (163568938561 : Int) * (163568938561 : Int) * (5581841875683679471856769 : Int) = (26754797661972192750721 : Int) * 2362592194113 * 2362592194113 := rfl
  have hBridge8 : (q11EdgeS003G007082P00LogY * q11EdgeS003G007082P00LogY) = N3.frac (26754797661972192750721) (5581841875683679471856769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G007082P00LogY ^ 2) = (q11EdgeS003G007082P00LogY * q11EdgeS003G007082P00LogY) := pow_two q11EdgeS003G007082P00LogY
  have hBridge10 : (q11EdgeS003G007082P00LogY ^ 2) = N3.frac (26754797661972192750721) (5581841875683679471856769) := hBridge9.trans hBridge8
  have hInt11 : (970756076999821902285801753067618795658994618565379855094842578526021195884905673493835541869048321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5581841875683679471856769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5418606921672016263746033661805275344894090709927678925600411239948461450312643480831509123684248638555911165746320851934849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (512397124129547528173705493947730607564573171078370718387028473822623444739658146565665281 : Int) * (26754797661972192750721 : Int) * (5418606921672016263746033661805275344894090709927678925600411239948461450312643480831509123684248638555911165746320851934849 : Int) = (13709081378662493637339221845343893505191145420794632705813118054745591532455335362256689434234578449788757417601 : Int) * 970756076999821902285801753067618795658994618565379855094842578526021195884905673493835541869048321 * 5581841875683679471856769 := rfl
  have hBridge15 : (q11EdgeS003G007082P00LogP4 * (q11EdgeS003G007082P00LogY ^ 2)) = N3.frac (13709081378662493637339221845343893505191145420794632705813118054745591532455335362256689434234578449788757417601) (5418606921672016263746033661805275344894090709927678925600411239948461450312643480831509123684248638555911165746320851934849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5418606921672016263746033661805275344894090709927678925600411239948461450312643480831509123684248638555911165746320851934849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5418606921672016263746033661805275344894090709927678925600411239948461450312643480831509123684248638555911165746320851934849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (13709081378662493637339221845343893505191145420794632705813118054745591532455335362256689434234578449788757417601 : Int) * 5418606921672016263746033661805275344894090709927678925600411239948461450312643480831509123684248638555911165746320851934849 = (13709081378662493637339221845343893505191145420794632705813118054745591532455335362256689434234578449788757417601 : Int) * 5418606921672016263746033661805275344894090709927678925600411239948461450312643480831509123684248638555911165746320851934849 := rfl
  have hBridge19 : (q11EdgeS003G007082P00LogP4 * (q11EdgeS003G007082P00LogY ^ 2)) = q11EdgeS003G007082P00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G007082P00LogY ^ 2) 4 q11EdgeS003G007082P00LogP4 q11EdgeS003G007082P00LogP5 q11EdgeS003G007082P00LogP4_exact hBridge19
theorem q11EdgeS003G007082P00LogP6_exact : (q11EdgeS003G007082P00LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G007082P00LogP6 := by
  have hBridge1 : q11EdgeS003G007082P00LogP6 = N3.frac (366783698417625809612090723576524884374527682335198966038377969038121548691206437436861900389567586736880784950801635086459108690840321) (30245807023258295715066812006999570490559552031920574888030320155931360024496502152504121693934691368843776394373084930042962333814271460776247642881) := rfl
  have hBridge2 : q11EdgeS003G007082P00LogP5 = N3.frac (13709081378662493637339221845343893505191145420794632705813118054745591532455335362256689434234578449788757417601) (5418606921672016263746033661805275344894090709927678925600411239948461450312643480831509123684248638555911165746320851934849) := rfl
  have hBridge3 : q11EdgeS003G007082P00LogY = N3.frac (163568938561) (2362592194113) := rfl
  have hInt4 : (2362592194113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2362592194113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5581841875683679471856769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (163568938561 : Int) * (163568938561 : Int) * (5581841875683679471856769 : Int) = (26754797661972192750721 : Int) * 2362592194113 * 2362592194113 := rfl
  have hBridge8 : (q11EdgeS003G007082P00LogY * q11EdgeS003G007082P00LogY) = N3.frac (26754797661972192750721) (5581841875683679471856769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G007082P00LogY ^ 2) = (q11EdgeS003G007082P00LogY * q11EdgeS003G007082P00LogY) := pow_two q11EdgeS003G007082P00LogY
  have hBridge10 : (q11EdgeS003G007082P00LogY ^ 2) = N3.frac (26754797661972192750721) (5581841875683679471856769) := hBridge9.trans hBridge8
  have hInt11 : (5418606921672016263746033661805275344894090709927678925600411239948461450312643480831509123684248638555911165746320851934849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5581841875683679471856769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (30245807023258295715066812006999570490559552031920574888030320155931360024496502152504121693934691368843776394373084930042962333814271460776247642881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13709081378662493637339221845343893505191145420794632705813118054745591532455335362256689434234578449788757417601 : Int) * (26754797661972192750721 : Int) * (30245807023258295715066812006999570490559552031920574888030320155931360024496502152504121693934691368843776394373084930042962333814271460776247642881 : Int) = (366783698417625809612090723576524884374527682335198966038377969038121548691206437436861900389567586736880784950801635086459108690840321 : Int) * 5418606921672016263746033661805275344894090709927678925600411239948461450312643480831509123684248638555911165746320851934849 * 5581841875683679471856769 := rfl
  have hBridge15 : (q11EdgeS003G007082P00LogP5 * (q11EdgeS003G007082P00LogY ^ 2)) = N3.frac (366783698417625809612090723576524884374527682335198966038377969038121548691206437436861900389567586736880784950801635086459108690840321) (30245807023258295715066812006999570490559552031920574888030320155931360024496502152504121693934691368843776394373084930042962333814271460776247642881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (30245807023258295715066812006999570490559552031920574888030320155931360024496502152504121693934691368843776394373084930042962333814271460776247642881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (30245807023258295715066812006999570490559552031920574888030320155931360024496502152504121693934691368843776394373084930042962333814271460776247642881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (366783698417625809612090723576524884374527682335198966038377969038121548691206437436861900389567586736880784950801635086459108690840321 : Int) * 30245807023258295715066812006999570490559552031920574888030320155931360024496502152504121693934691368843776394373084930042962333814271460776247642881 = (366783698417625809612090723576524884374527682335198966038377969038121548691206437436861900389567586736880784950801635086459108690840321 : Int) * 30245807023258295715066812006999570490559552031920574888030320155931360024496502152504121693934691368843776394373084930042962333814271460776247642881 := rfl
  have hBridge19 : (q11EdgeS003G007082P00LogP5 * (q11EdgeS003G007082P00LogY ^ 2)) = q11EdgeS003G007082P00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G007082P00LogY ^ 2) 5 q11EdgeS003G007082P00LogP5 q11EdgeS003G007082P00LogP6 q11EdgeS003G007082P00LogP5_exact hBridge19
def q11EdgeS003G007082P00LogPositive : QI := ⟨((838367657705 : Rat) / 549755813888), ((419183828853 : Rat) / 274877906944)⟩
theorem q11EdgeS003G007082P00LogPositive_exact : logPos q11EdgeS003G007082P00LogArgument q11EdgeS003G007082P00LogK = q11EdgeS003G007082P00LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G007082P00LogArgument q11EdgeS003G007082P00LogK q11EdgeS003G007082P00LogDown q11EdgeS003G007082P00LogUp q11EdgeS003G007082P00LogY q11EdgeS003G007082P00LogH0 q11EdgeS003G007082P00LogP6 q11EdgeS003G007082P00LogPositive
    q11EdgeS003G007082P00LogDown_exact q11EdgeS003G007082P00LogUp_exact q11EdgeS003G007082P00LogY_exact q11EdgeS003G007082P00LogH0_exact q11EdgeS003G007082P00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G007082P00LogDown = N3.frac (1263080566337) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G007082P00LogUp = N3.frac (631540283169) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G007082P00LogY = N3.frac (163568938561) (2362592194113) := rfl
  have hBridge7 : q11EdgeS003G007082P00LogH0 = N3.frac (99500305045625242997830124046800094378123106441546034504438588842216525960765415174602547401266329998479653637966178809280988) (99341126897320298168677283799763381323058329682007446969340872732388459922398463815244333934211225040191704705349215618805565) := rfl
  have hBridge8 : q11EdgeS003G007082P00LogP6 = N3.frac (366783698417625809612090723576524884374527682335198966038377969038121548691206437436861900389567586736880784950801635086459108690840321) (30245807023258295715066812006999570490559552031920574888030320155931360024496502152504121693934691368843776394373084930042962333814271460776247642881) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1263080566337 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1263080566336 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G007082P00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2362592194113 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2362592194112 rfl
  have hInt15 : (0 : Int) * 2362592194113 ≤ (163568938561 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 163568938561 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G007082P00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2362592194113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (99341126897320298168677283799763381323058329682007446969340872732388459922398463815244333934211225040191704705349215618805565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (234702570961997923310466639703504156830276264002894887713700544750223945007100352338718747966819359561700126229952789496717368837684638845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (163568938561 : Int) * (99500305045625242997830124046800094378123106441546034504438588842216525960765415174602547401266329998479653637966178809280988 : Int) * (234702570961997923310466639703504156830276264002894887713700544750223945007100352338718747966819359561700126229952789496717368837684638845 : Int) = (16275159282808633673742771016526053325984219900031706655709701620130055057935299691228221163471822545119269689317050038651222062757378268 : Int) * 2362592194113 * 99341126897320298168677283799763381323058329682007446969340872732388459922398463815244333934211225040191704705349215618805565 := rfl
  have hBridge21 : (q11EdgeS003G007082P00LogY * q11EdgeS003G007082P00LogH0) = N3.frac (16275159282808633673742771016526053325984219900031706655709701620130055057935299691228221163471822545119269689317050038651222062757378268) (234702570961997923310466639703504156830276264002894887713700544750223945007100352338718747966819359561700126229952789496717368837684638845) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (234702570961997923310466639703504156830276264002894887713700544750223945007100352338718747966819359561700126229952789496717368837684638845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (234702570961997923310466639703504156830276264002894887713700544750223945007100352338718747966819359561700126229952789496717368837684638845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (16275159282808633673742771016526053325984219900031706655709701620130055057935299691228221163471822545119269689317050038651222062757378268 : Int) * (234702570961997923310466639703504156830276264002894887713700544750223945007100352338718747966819359561700126229952789496717368837684638845 : Int) = (32550318565617267347485542033052106651968439800063413311419403240260110115870599382456442326943645090238539378634100077302444125514756536 : Int) * 1 * 234702570961997923310466639703504156830276264002894887713700544750223945007100352338718747966819359561700126229952789496717368837684638845 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G007082P00LogY * q11EdgeS003G007082P00LogH0)) = N3.frac (32550318565617267347485542033052106651968439800063413311419403240260110115870599382456442326943645090238539378634100077302444125514756536) (234702570961997923310466639703504156830276264002894887713700544750223945007100352338718747966819359561700126229952789496717368837684638845) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2362592194113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (30245807023258295715066812006999570490559552031920574888030320155931360024496502152504121693934691368843776394373084930042962333814271460776247642881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (71458507577798202095788685652005208359139699788185618438059883398071720171299328448578540210149124725244101039506662711982697491600474742747952536749266254559553 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (163568938561 : Int) * (366783698417625809612090723576524884374527682335198966038377969038121548691206437436861900389567586736880784950801635086459108690840321 : Int) * (71458507577798202095788685652005208359139699788185618438059883398071720171299328448578540210149124725244101039506662711982697491600474742747952536749266254559553 : Int) = (59994420231648988971927950807446632994144747385279884683642171585692463864722115726077754501462882560321891586399126057155371872490881609110518081 : Int) * 2362592194113 * 30245807023258295715066812006999570490559552031920574888030320155931360024496502152504121693934691368843776394373084930042962333814271460776247642881 := rfl
  have hBridge31 : (q11EdgeS003G007082P00LogY * q11EdgeS003G007082P00LogP6) = N3.frac (59994420231648988971927950807446632994144747385279884683642171585692463864722115726077754501462882560321891586399126057155371872490881609110518081) (71458507577798202095788685652005208359139699788185618438059883398071720171299328448578540210149124725244101039506662711982697491600474742747952536749266254559553) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2362592194113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2362592194113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5581841875683679471856769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (163568938561 : Int) * (163568938561 : Int) * (5581841875683679471856769 : Int) = (26754797661972192750721 : Int) * 2362592194113 * 2362592194113 := rfl
  have hBridge36 : (q11EdgeS003G007082P00LogY * q11EdgeS003G007082P00LogY) = N3.frac (26754797661972192750721) (5581841875683679471856769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G007082P00LogY ^ 2) = (q11EdgeS003G007082P00LogY * q11EdgeS003G007082P00LogY) := pow_two q11EdgeS003G007082P00LogY
  have hBridge38 : (q11EdgeS003G007082P00LogY ^ 2) = N3.frac (26754797661972192750721) (5581841875683679471856769) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5581841875683679471856769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5581841875683679471856769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5581841875683679471856769 - (26754797661972192750721 : Int) * 1) * (5581841875683679471856769 : Int) = (5555087078021707279106048 : Int) * 1 * 5581841875683679471856769 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G007082P00LogY ^ 2)) = N3.frac (5555087078021707279106048) (5581841875683679471856769) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (71458507577798202095788685652005208359139699788185618438059883398071720171299328448578540210149124725244101039506662711982697491600474742747952536749266254559553 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5581841875683679471856769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (71115993770698224385068400250788175545451886629991802727125335986388204077167276220862825226698809759503581343416654506207823130540874379109622978722987272830976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5555087078021707279106048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (59994420231648988971927950807446632994144747385279884683642171585692463864722115726077754501462882560321891586399126057155371872490881609110518081 : Int) * 5581841875683679471856769 * (71115993770698224385068400250788175545451886629991802727125335986388204077167276220862825226698809759503581343416654506207823130540874379109622978722987272830976 : Int) = (59994420231648988971927950807446632994144747385279884683642171585692463864722115726077754501462882560321891586399126057155371872490881609110518081 : Int) * 71458507577798202095788685652005208359139699788185618438059883398071720171299328448578540210149124725244101039506662711982697491600474742747952536749266254559553 * (5555087078021707279106048 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G007082P00LogY * q11EdgeS003G007082P00LogP6) / ((1 : Rat) - (q11EdgeS003G007082P00LogY ^ 2))) = N3.frac (59994420231648988971927950807446632994144747385279884683642171585692463864722115726077754501462882560321891586399126057155371872490881609110518081) (71115993770698224385068400250788175545451886629991802727125335986388204077167276220862825226698809759503581343416654506207823130540874379109622978722987272830976) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (71115993770698224385068400250788175545451886629991802727125335986388204077167276220862825226698809759503581343416654506207823130540874379109622978722987272830976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (35557996885349112192534200125394087772725943314995901363562667993194102038583638110431412613349404879751790671708327253103911565270437189554811489361493636415488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (59994420231648988971927950807446632994144747385279884683642171585692463864722115726077754501462882560321891586399126057155371872490881609110518081 : Int) * (35557996885349112192534200125394087772725943314995901363562667993194102038583638110431412613349404879751790671708327253103911565270437189554811489361493636415488 : Int) = (59994420231648988971927950807446632994144747385279884683642171585692463864722115726077754501462882560321891586399126057155371872490881609110518081 : Int) * 1 * 71115993770698224385068400250788175545451886629991802727125335986388204077167276220862825226698809759503581343416654506207823130540874379109622978722987272830976 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G007082P00LogY * q11EdgeS003G007082P00LogP6) / ((1 : Rat) - (q11EdgeS003G007082P00LogY ^ 2)))) = N3.frac (59994420231648988971927950807446632994144747385279884683642171585692463864722115726077754501462882560321891586399126057155371872490881609110518081) (35557996885349112192534200125394087772725943314995901363562667993194102038583638110431412613349404879751790671708327253103911565270437189554811489361493636415488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS003G007082P00LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS003G007082P00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS003G007082P00LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS003G007082P00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((631540283169 : Int) * 1099511627776 - (1263080566337 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS003G007082P00LogUp - q11EdgeS003G007082P00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1263080566337 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1263080566337 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1263080566337 : Int) = (1 : Int) * 1099511627776 * (1263080566337 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G007082P00LogUp - q11EdgeS003G007082P00LogDown) / q11EdgeS003G007082P00LogDown) = N3.frac (1) (1263080566337) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (234702570961997923310466639703504156830276264002894887713700544750223945007100352338718747966819359561700126229952789496717368837684638845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (35557996885349112192534200125394087772725943314995901363562667993194102038583638110431412613349404879751790671708327253103911565270437189554811489361493636415488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1955689828694201170589381006896674827499926882324774574995946739625675612122100096073727693734217268386348486943957998920715136089874045425514631914882150002851840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((32550318565617267347485542033052106651968439800063413311419403240260110115870599382456442326943645090238539378634100077302444125514756536 : Int) * 35557996885349112192534200125394087772725943314995901363562667993194102038583638110431412613349404879751790671708327253103911565270437189554811489361493636415488 - (59994420231648988971927950807446632994144747385279884683642171585692463864722115726077754501462882560321891586399126057155371872490881609110518081 : Int) * 234702570961997923310466639703504156830276264002894887713700544750223945007100352338718747966819359561700126229952789496717368837684638845) * (1955689828694201170589381006896674827499926882324774574995946739625675612122100096073727693734217268386348486943957998920715136089874045425514631914882150002851840 : Int) = (271229781074022533985561609834221011672812929324144795281396429525543429866356413615403828665410489369379474176933601978396331247238879802239819863561420589200137 : Int) * 234702570961997923310466639703504156830276264002894887713700544750223945007100352338718747966819359561700126229952789496717368837684638845 * 35557996885349112192534200125394087772725943314995901363562667993194102038583638110431412613349404879751790671708327253103911565270437189554811489361493636415488 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G007082P00LogY * q11EdgeS003G007082P00LogH0)) - ((2 : Rat) * ((q11EdgeS003G007082P00LogY * q11EdgeS003G007082P00LogP6) / ((1 : Rat) - (q11EdgeS003G007082P00LogY ^ 2))))) = N3.frac (271229781074022533985561609834221011672812929324144795281396429525543429866356413615403828665410489369379474176933601978396331247238879802239819863561420589200137) (1955689828694201170589381006896674827499926882324774574995946739625675612122100096073727693734217268386348486943957998920715136089874045425514631914882150002851840) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G007082P00LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (1955689828694201170589381006896674827499926882324774574995946739625675612122100096073727693734217268386348486943957998920715136089874045425514631914882150002851840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (186509116048259846743524647416751368284218490822293717860788988077704964840135583503124970792218901480326508230586814777442468270289806883384192649353232384000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((271229781074022533985561609834221011672812929324144795281396429525543429866356413615403828665410489369379474176933601978396331247238879802239819863561420589200137 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 1955689828694201170589381006896674827499926882324774574995946739625675612122100096073727693734217268386348486943957998920715136089874045425514631914882150002851840) * (186509116048259846743524647416751368284218490822293717860788988077704964840135583503124970792218901480326508230586814777442468270289806883384192649353232384000000000000000000000 : Int) = (284423023480636451147339513269885208522077337376511268063175059594227426473796266453993902513948534791297615397994335517913675733937044138291752429707827872362778099870353885881 : Int) * 1955689828694201170589381006896674827499926882324774574995946739625675612122100096073727693734217268386348486943957998920715136089874045425514631914882150002851840 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G007082P00LogY * q11EdgeS003G007082P00LogH0)) - ((2 : Rat) * ((q11EdgeS003G007082P00LogY * q11EdgeS003G007082P00LogP6) / ((1 : Rat) - (q11EdgeS003G007082P00LogY ^ 2))))) + ((q11EdgeS003G007082P00LogK : Rat) * L2.lo)) = N3.frac (284423023480636451147339513269885208522077337376511268063175059594227426473796266453993902513948534791297615397994335517913675733937044138291752429707827872362778099870353885881) (186509116048259846743524647416751368284218490822293717860788988077704964840135583503124970792218901480326508230586814777442468270289806883384192649353232384000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (234702570961997923310466639703504156830276264002894887713700544750223945007100352338718747966819359561700126229952789496717368837684638845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (35557996885349112192534200125394087772725943314995901363562667993194102038583638110431412613349404879751790671708327253103911565270437189554811489361493636415488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1955689828694201170589381006896674827499926882324774574995946739625675612122100096073727693734217268386348486943957998920715136089874045425514631914882150002851840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((32550318565617267347485542033052106651968439800063413311419403240260110115870599382456442326943645090238539378634100077302444125514756536 : Int) * 35557996885349112192534200125394087772725943314995901363562667993194102038583638110431412613349404879751790671708327253103911565270437189554811489361493636415488 + (59994420231648988971927950807446632994144747385279884683642171585692463864722115726077754501462882560321891586399126057155371872490881609110518081 : Int) * 234702570961997923310466639703504156830276264002894887713700544750223945007100352338718747966819359561700126229952789496717368837684638845) * (1955689828694201170589381006896674827499926882324774574995946739625675612122100096073727693734217268386348486943957998920715136089874045425514631914882150002851840 : Int) = (271229781074029133371787091223007923747401748453774151203608810312858630505230839786428948098140357922374635094015237386470835151105166893145793860538422746189047 : Int) * 234702570961997923310466639703504156830276264002894887713700544750223945007100352338718747966819359561700126229952789496717368837684638845 * 35557996885349112192534200125394087772725943314995901363562667993194102038583638110431412613349404879751790671708327253103911565270437189554811489361493636415488 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G007082P00LogY * q11EdgeS003G007082P00LogH0)) + ((2 : Rat) * ((q11EdgeS003G007082P00LogY * q11EdgeS003G007082P00LogP6) / ((1 : Rat) - (q11EdgeS003G007082P00LogY ^ 2))))) = N3.frac (271229781074029133371787091223007923747401748453774151203608810312858630505230839786428948098140357922374635094015237386470835151105166893145793860538422746189047) (1955689828694201170589381006896674827499926882324774574995946739625675612122100096073727693734217268386348486943957998920715136089874045425514631914882150002851840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (1955689828694201170589381006896674827499926882324774574995946739625675612122100096073727693734217268386348486943957998920715136089874045425514631914882150002851840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1263080566337 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1955689828694201170589381006896674827499926882324774574995946739625675612122100096073727693734217268386348486943957998920715136089874045425514631914882150002851840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((271229781074029133371787091223007923747401748453774151203608810312858630505230839786428948098140357922374635094015237386470835151105166893145793860538422746189047 : Int) * 1263080566337 + (1 : Int) * 1955689828694201170589381006896674827499926882324774574995946739625675612122100096073727693734217268386348486943957998920715136089874045425514631914882150002851840) * (1955689828694201170589381006896674827499926882324774574995946739625675612122100096073727693734217268386348486943957998920715136089874045425514631914882150002851840 : Int) = (271229781075577482606836922144385260485233017046699987865170403542256548279320459753120683395806724596898112560829445800653315545108172433261800346862922529541367 : Int) * 1955689828694201170589381006896674827499926882324774574995946739625675612122100096073727693734217268386348486943957998920715136089874045425514631914882150002851840 * 1263080566337 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G007082P00LogY * q11EdgeS003G007082P00LogH0)) + ((2 : Rat) * ((q11EdgeS003G007082P00LogY * q11EdgeS003G007082P00LogP6) / ((1 : Rat) - (q11EdgeS003G007082P00LogY ^ 2))))) + ((q11EdgeS003G007082P00LogUp - q11EdgeS003G007082P00LogDown) / q11EdgeS003G007082P00LogDown)) = N3.frac (271229781075577482606836922144385260485233017046699987865170403542256548279320459753120683395806724596898112560829445800653315545108172433261800346862922529541367) (1955689828694201170589381006896674827499926882324774574995946739625675612122100096073727693734217268386348486943957998920715136089874045425514631914882150002851840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G007082P00LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (1955689828694201170589381006896674827499926882324774574995946739625675612122100096073727693734217268386348486943957998920715136089874045425514631914882150002851840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (186509116048259846743524647416751368284218490822293717860788988077704964840135583503124970792218901480326508230586814777442468270289806883384192649353232384000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((271229781075577482606836922144385260485233017046699987865170403542256548279320459753120683395806724596898112560829445800653315545108172433261800346862922529541367 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 1955689828694201170589381006896674827499926882324774574995946739625675612122100096073727693734217268386348486943957998920715136089874045425514631914882150002851840) * (186509116048259846743524647416751368284218490822293717860788988077704964840135583503124970792218901480326508230586814777442468270289806883384192649353232384000000000000000000000 : Int) = (284423023480784742604056688941229264761548663225696118969430193011486897181017864088973933141641752585684106579498039432463472913326731545676950141221466371736429534180290819399 : Int) * 1955689828694201170589381006896674827499926882324774574995946739625675612122100096073727693734217268386348486943957998920715136089874045425514631914882150002851840 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G007082P00LogY * q11EdgeS003G007082P00LogH0)) + ((2 : Rat) * ((q11EdgeS003G007082P00LogY * q11EdgeS003G007082P00LogP6) / ((1 : Rat) - (q11EdgeS003G007082P00LogY ^ 2))))) + ((q11EdgeS003G007082P00LogUp - q11EdgeS003G007082P00LogDown) / q11EdgeS003G007082P00LogDown)) + ((q11EdgeS003G007082P00LogK : Rat) * L2.hi)) = N3.frac (284423023480784742604056688941229264761548663225696118969430193011486897181017864088973933141641752585684106579498039432463472913326731545676950141221466371736429534180290819399) (186509116048259846743524647416751368284218490822293717860788988077704964840135583503124970792218901480326508230586814777442468270289806883384192649353232384000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (186509116048259846743524647416751368284218490822293717860788988077704964840135583503124970792218901480326508230586814777442468270289806883384192649353232384000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1676735315410 : Int) * 186509116048259846743524647416751368284218490822293717860788988077704964840135583503124970792218901480326508230586814777442468270289806883384192649353232384000000000000000000000 ≤ (284423023480636451147339513269885208522077337376511268063175059594227426473796266453993902513948534791297615397994335517913675733937044138291752429707827872362778099870353885881 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 146786706349109985659390805186278717534982459175918181369439925199390906745618547552014686090825857719010045686511625359254408879940615862161210141554674341937095630185253830656 rfl
  have hInt114 : (284423023480636451147339513269885208522077337376511268063175059594227426473796266453993902513948534791297615397994335517913675733937044138291752429707827872362778099870353885881 : Int) * 1099511627776 < ((1676735315410 : Int)+1) * 186509116048259846743524647416751368284218490822293717860788988077704964840135583503124970792218901480326508230586814777442468270289806883384192649353232384000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 39722409699149861084133842230472650749236031646375536491349062878314058094517035951110284701393043761316462544075189418188059390349191021222982507798558042062904369814746169343 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G007082P00LogY * q11EdgeS003G007082P00LogH0)) - ((2 : Rat) * ((q11EdgeS003G007082P00LogY * q11EdgeS003G007082P00LogP6) / ((1 : Rat) - (q11EdgeS003G007082P00LogY ^ 2))))) + ((q11EdgeS003G007082P00LogK : Rat) * L2.lo))) = N3.frac (1676735315410) 1099511627776 := root129_rdn_cert (1676735315410 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (186509116048259846743524647416751368284218490822293717860788988077704964840135583503124970792218901480326508230586814777442468270289806883384192649353232384000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1676735315412 : Int)-1) * 186509116048259846743524647416751368284218490822293717860788988077704964840135583503124970792218901480326508230586814777442468270289806883384192649353232384000000000000000000000 < (284423023480784742604056688941229264761548663225696118969430193011486897181017864088973933141641752585684106579498039432463472913326731545676950141221466371736429534180290819399 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 123325771261226210572715031373134095364904871010074987475664987371094675885688316758194636359786350478890491915715517503220620131558788612727740762946886940892988694463328026623 rfl
  have hInt118 : (284423023480784742604056688941229264761548663225696118969430193011486897181017864088973933141641752585684106579498039432463472913326731545676950141221466371736429534180290819399 : Int) * 1099511627776 ≤ (1676735315412 : Int) * 186509116048259846743524647416751368284218490822293717860788988077704964840135583503124970792218901480326508230586814777442468270289806883384192649353232384000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 63183344787033636170809616043617272919313619812218730385124000706610288954447266744930334432432551001436016314871297274221848138731018270656451886406345443107011305536671973376 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G007082P00LogY * q11EdgeS003G007082P00LogH0)) + ((2 : Rat) * ((q11EdgeS003G007082P00LogY * q11EdgeS003G007082P00LogP6) / ((1 : Rat) - (q11EdgeS003G007082P00LogY ^ 2))))) + ((q11EdgeS003G007082P00LogUp - q11EdgeS003G007082P00LogDown) / q11EdgeS003G007082P00LogDown)) + ((q11EdgeS003G007082P00LogK : Rat) * L2.hi))) = N3.frac (1676735315412) 1099511627776 := root129_rup_cert (1676735315412 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G007082P00LogPositive.lo = N3.frac (838367657705) (549755813888) := rfl
  have hBridge121 : q11EdgeS003G007082P00LogPositive.hi = N3.frac (419183828853) (274877906944) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1676735315410 : Int) * 549755813888 = (838367657705 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G007082P00LogY * q11EdgeS003G007082P00LogH0)) - ((2 : Rat) * ((q11EdgeS003G007082P00LogY * q11EdgeS003G007082P00LogP6) / ((1 : Rat) - (q11EdgeS003G007082P00LogY ^ 2))))) + ((q11EdgeS003G007082P00LogK : Rat) * L2.lo))) = q11EdgeS003G007082P00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1676735315412 : Int) * 274877906944 = (419183828853 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G007082P00LogY * q11EdgeS003G007082P00LogH0)) + ((2 : Rat) * ((q11EdgeS003G007082P00LogY * q11EdgeS003G007082P00LogP6) / ((1 : Rat) - (q11EdgeS003G007082P00LogY ^ 2))))) + ((q11EdgeS003G007082P00LogUp - q11EdgeS003G007082P00LogDown) / q11EdgeS003G007082P00LogDown)) + ((q11EdgeS003G007082P00LogK : Rat) * L2.hi))) = q11EdgeS003G007082P00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G007082P00LogValue : QI := ⟨((838367657705 : Rat) / 549755813888), ((419183828853 : Rat) / 274877906944)⟩
theorem q11EdgeS003G007082P00LogValue_exact : logI q11EdgeS003G007082P00LogArgument = q11EdgeS003G007082P00LogValue := by
  refine q11LogI082_exact q11EdgeS003G007082P00LogArgument q11EdgeS003G007082P00LogK q11EdgeS003G007082P00LogPositive q11EdgeS003G007082P00LogValue q11EdgeS003G007082P00LogK_exact q11EdgeS003G007082P00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G007082P00LogArgument = N3.frac (117098392174059786269859097416676842342537681) (25483537475869766202967303309095342025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25483537475869766202967303309095342025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25483537475869766202967303309095342024999999 rfl
  have hInt7 : (0 : Int) * 25483537475869766202967303309095342025000000 < (117098392174059786269859097416676842342537681 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 117098392174059786269859097416676842342537680 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G007082P00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G007082P00LogPositive.lo = N3.frac (838367657705) (549755813888) := rfl
  have hBridge10 : q11EdgeS003G007082P00LogPositive.hi = N3.frac (419183828853) (274877906944) := rfl
  have hBridge11 : q11EdgeS003G007082P00LogValue.lo = N3.frac (838367657705) (549755813888) := rfl
  have hBridge12 : q11EdgeS003G007082P00LogValue.hi = N3.frac (419183828853) (274877906944) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (838367657705 : Int) * 549755813888 = (838367657705 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS003G007082P00LogPositive.lo = q11EdgeS003G007082P00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (419183828853 : Int) * 274877906944 = (419183828853 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS003G007082P00LogPositive.hi = q11EdgeS003G007082P00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G007082P00AtanMagnitude : Rat := ((1195860167363647035199 : Rat) / 124810347150000000000)
def q11EdgeS003G007082P00AtanReduced : Rat := ((124810347150000000000 : Rat) / 1195860167363647035199)
def q11EdgeS003G007082P00AtanRatio : Rat := ((124810347150000000000 : Rat) / 1195860167363647035199)
def q11EdgeS003G007082P00AtanDown : Rat := ((114754577251 : Rat) / 1099511627776)
def q11EdgeS003G007082P00AtanUp : Rat := ((28688644313 : Rat) / 274877906944)
def q11EdgeS003G007082P00AtanIndex : Nat := 0
theorem q11EdgeS003G007082P00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G007082P00AtanArgument = q11EdgeS003G007082P00AtanMagnitude := by
  have hBridge1 : q11EdgeS003G007082P00AtanArgument = N3.frac (1195860167363647035199) (124810347150000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (124810347150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 124810347149999999999 rfl
  have hInt5 : (0 : Int) * 124810347150000000000 ≤ (1195860167363647035199 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1195860167363647035199 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G007082P00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G007082P00AtanMagnitude = N3.frac (1195860167363647035199) (124810347150000000000) := rfl
  have hInt8 : (124810347150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (124810347150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1195860167363647035199 : Int) * 124810347150000000000 = (1195860167363647035199 : Int) * 124810347150000000000 := rfl
  have hBridge11 : q11EdgeS003G007082P00AtanArgument = q11EdgeS003G007082P00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G007082P00AtanReduced_exact : q11AtanPArg082 q11EdgeS003G007082P00AtanMagnitude = q11EdgeS003G007082P00AtanReduced := by
  have hBridge1 : q11EdgeS003G007082P00AtanMagnitude = N3.frac (1195860167363647035199) (124810347150000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (124810347150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 124810347149999999999 rfl
  have hInt5 : (1 : Int) * 124810347150000000000 < (1195860167363647035199 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1071049820213647035198 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G007082P00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (124810347150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1195860167363647035199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1195860167363647035199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 124810347150000000000 * (1195860167363647035199 : Int) = (124810347150000000000 : Int) * 1 * (1195860167363647035199 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G007082P00AtanMagnitude) = N3.frac (124810347150000000000) (1195860167363647035199) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G007082P00AtanReduced = N3.frac (124810347150000000000) (1195860167363647035199) := rfl
  have hInt14 : (1195860167363647035199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1195860167363647035199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (124810347150000000000 : Int) * 1195860167363647035199 = (124810347150000000000 : Int) * 1195860167363647035199 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G007082P00AtanMagnitude) = q11EdgeS003G007082P00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G007082P00AtanIndex_exact : atIdx q11EdgeS003G007082P00AtanReduced = q11EdgeS003G007082P00AtanIndex := by
  have hBridge1 : q11EdgeS003G007082P00AtanReduced = N3.frac (124810347150000000000) (1195860167363647035199) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (1195860167363647035199 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1195860167363647035198 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (124810347150000000000 : Int) * 8 < (1 : Int) * 1195860167363647035199 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 197377390163647035198 rfl
  have hBridge13 : q11EdgeS003G007082P00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS003G007082P00AtanIndex]
theorem q11EdgeS003G007082P00AtanRatio_exact : (q11EdgeS003G007082P00AtanReduced - (q11EdgeS003G007082P00AtanIndex : Rat) / 4) / (1 + q11EdgeS003G007082P00AtanReduced * ((q11EdgeS003G007082P00AtanIndex : Rat) / 4)) = q11EdgeS003G007082P00AtanRatio := by
  have hBridge1 : q11EdgeS003G007082P00AtanReduced = N3.frac (124810347150000000000) (1195860167363647035199) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS003G007082P00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS003G007082P00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS003G007082P00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G007082P00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1195860167363647035199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1195860167363647035199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((124810347150000000000 : Int) * 1 - (0 : Int) * 1195860167363647035199) * (1195860167363647035199 : Int) = (124810347150000000000 : Int) * 1195860167363647035199 * 1 := rfl
  have hBridge16 : (q11EdgeS003G007082P00AtanReduced - ((q11EdgeS003G007082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (124810347150000000000) (1195860167363647035199) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1195860167363647035199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (124810347150000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1195860167363647035199 * 1 := rfl
  have hBridge22 : (q11EdgeS003G007082P00AtanReduced * ((q11EdgeS003G007082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G007082P00AtanReduced * ((q11EdgeS003G007082P00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1195860167363647035199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1195860167363647035199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (124810347150000000000 : Int) * 1 * (1195860167363647035199 : Int) = (124810347150000000000 : Int) * 1195860167363647035199 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G007082P00AtanReduced - ((q11EdgeS003G007082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G007082P00AtanReduced * ((q11EdgeS003G007082P00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (124810347150000000000) (1195860167363647035199) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G007082P00AtanRatio = N3.frac (124810347150000000000) (1195860167363647035199) := rfl
  have hInt35 : (1195860167363647035199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1195860167363647035199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (124810347150000000000 : Int) * 1195860167363647035199 = (124810347150000000000 : Int) * 1195860167363647035199 := rfl
  have hBridge38 : ((q11EdgeS003G007082P00AtanReduced - ((q11EdgeS003G007082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G007082P00AtanReduced * ((q11EdgeS003G007082P00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G007082P00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G007082P00AtanDown_exact : rdn q11EdgeS003G007082P00AtanRatio = q11EdgeS003G007082P00AtanDown := by
  have hBridge1 : q11EdgeS003G007082P00AtanRatio = N3.frac (124810347150000000000) (1195860167363647035199) := rfl
  have hInt2 : 0 < (1195860167363647035199 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (114754577251 : Int) * 1195860167363647035199 ≤ (124810347150000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1058719728559238342051 rfl
  have hInt4 : (124810347150000000000 : Int) * 1099511627776 < ((114754577251 : Int)+1) * 1195860167363647035199 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137140438804408693147 rfl
  have hBridge5 : (rdn q11EdgeS003G007082P00AtanRatio) = N3.frac (114754577251) 1099511627776 := root129_rdn_cert (114754577251 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G007082P00AtanDown = N3.frac (114754577251) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (114754577251 : Int) * 1099511627776 = (114754577251 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G007082P00AtanRatio) = q11EdgeS003G007082P00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G007082P00AtanUp_exact : rup q11EdgeS003G007082P00AtanRatio = q11EdgeS003G007082P00AtanUp := by
  have hBridge1 : q11EdgeS003G007082P00AtanRatio = N3.frac (124810347150000000000) (1195860167363647035199) := rfl
  have hInt2 : 0 < (1195860167363647035199 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((114754577252 : Int)-1) * 1195860167363647035199 < (124810347150000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1058719728559238342050 rfl
  have hInt4 : (124810347150000000000 : Int) * 1099511627776 ≤ (114754577252 : Int) * 1195860167363647035199 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 137140438804408693148 rfl
  have hBridge5 : (rup q11EdgeS003G007082P00AtanRatio) = N3.frac (114754577252) 1099511627776 := root129_rup_cert (114754577252 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G007082P00AtanUp = N3.frac (28688644313) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (114754577252 : Int) * 274877906944 = (28688644313 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G007082P00AtanRatio) = q11EdgeS003G007082P00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G007082P00AtanH0 : Rat := ((8915218695249586874911225116870009566244183446420725202557536097339774371232853050895143796179608698059532024719026756248653 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS003G007082P00AtanH1 : Rat := ((2451065447926429185516142717455274393355956967794628031980038274808700497530018975919402420672220187 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS003G007082P00AtanH2 : Rat := ((1214978264009600168235373301534177090072779069555617881935786267956006844093 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS003G007082P00AtanH3 : Rat := ((143473756602615561087497140628551123658828019937135 : Rat) / (693 * 2 ^ 160))
def q11EdgeS003G007082P00AtanH4 : Rat := ((13179666498760419381314927 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G007082P00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G007082P00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G007082P00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G007082P00AtanP1 : Rat := ((13168613000055726717001 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G007082P00AtanP2 : Rat := ((173412368345236687139896484692987709542434001 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G007082P00AtanP3 : Rat := ((2283600368161536028322621842512986748219641291669455406774447151001 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G007082P00AtanP4 : Rat := ((30071849495104046993997563518304270229576957572000481363420870660773840567622063440868001 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G007082P00AtanP5 : Rat := ((396004548196946395044277564877351657868588171933587439303167256761160116451285251399214857185505919389523585001 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G007082P00AtanP6 : Rat := ((5214830641467502891471689213021236052102256085683275677749158236756086870942407501941897935733645847269803664979603912505565695302001 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G007082P00AtanH6_exact : hsum (-q11EdgeS003G007082P00AtanDown ^ 2) 6 0 = q11EdgeS003G007082P00AtanH6 := by
  have hBridge1 : q11EdgeS003G007082P00AtanDown = N3.frac (114754577251) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (114754577251 : Int) * (114754577251 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13168613000055726717001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G007082P00AtanDown * q11EdgeS003G007082P00AtanDown) = N3.frac (13168613000055726717001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082P00AtanDown ^ 2) = (q11EdgeS003G007082P00AtanDown * q11EdgeS003G007082P00AtanDown) := pow_two q11EdgeS003G007082P00AtanDown
  have hBridge8 : (q11EdgeS003G007082P00AtanDown ^ 2) = N3.frac (13168613000055726717001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G007082P00AtanDown ^ 2)) = N3.frac (-13168613000055726717001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13168613000055726717001) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G007082P00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G007082P00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G007082P00AtanH5_exact : hsum (-q11EdgeS003G007082P00AtanDown ^ 2) 5 1 = q11EdgeS003G007082P00AtanH5 := by
  have hBridge1 : q11EdgeS003G007082P00AtanDown = N3.frac (114754577251) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (114754577251 : Int) * (114754577251 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13168613000055726717001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G007082P00AtanDown * q11EdgeS003G007082P00AtanDown) = N3.frac (13168613000055726717001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082P00AtanDown ^ 2) = (q11EdgeS003G007082P00AtanDown * q11EdgeS003G007082P00AtanDown) := pow_two q11EdgeS003G007082P00AtanDown
  have hBridge8 : (q11EdgeS003G007082P00AtanDown ^ 2) = N3.frac (13168613000055726717001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G007082P00AtanDown ^ 2)) = N3.frac (-13168613000055726717001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13168613000055726717001) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G007082P00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G007082P00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-13168613000055726717001 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G007082P00AtanDown ^ 2)) * q11EdgeS003G007082P00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G007082P00AtanDown ^ 2)) * q11EdgeS003G007082P00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G007082P00AtanDown ^ 2)) * q11EdgeS003G007082P00AtanH6)) = q11EdgeS003G007082P00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G007082P00AtanDown ^ 2) 5 0 q11EdgeS003G007082P00AtanH6 q11EdgeS003G007082P00AtanH5 q11EdgeS003G007082P00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_f07ab3749f7145e2 : q11EdgeS003G007082P00AtanH4 = N3.frac (13179666498760419381314927) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G007082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G007082P00AtanH4_exact : hsum (-q11EdgeS003G007082P00AtanDown ^ 2) 4 2 = q11EdgeS003G007082P00AtanH4 := by
  have hBridge1 : q11EdgeS003G007082P00AtanDown = N3.frac (114754577251) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (114754577251 : Int) * (114754577251 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13168613000055726717001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G007082P00AtanDown * q11EdgeS003G007082P00AtanDown) = N3.frac (13168613000055726717001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082P00AtanDown ^ 2) = (q11EdgeS003G007082P00AtanDown * q11EdgeS003G007082P00AtanDown) := pow_two q11EdgeS003G007082P00AtanDown
  have hBridge8 : (q11EdgeS003G007082P00AtanDown ^ 2) = N3.frac (13168613000055726717001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G007082P00AtanDown ^ 2)) = N3.frac (-13168613000055726717001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13168613000055726717001) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G007082P00AtanH4 = N3.frac (13179666498760419381314927) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f07ab3749f7145e2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G007082P00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-13168613000055726717001 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-13168613000055726717001 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G007082P00AtanDown ^ 2)) * q11EdgeS003G007082P00AtanH5) = N3.frac (-13168613000055726717001) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-13168613000055726717001 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13179666498760419381314927 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G007082P00AtanDown ^ 2)) * q11EdgeS003G007082P00AtanH5)) = N3.frac (13179666498760419381314927) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13179666498760419381314927 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13179666498760419381314927 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G007082P00AtanDown ^ 2)) * q11EdgeS003G007082P00AtanH5)) = q11EdgeS003G007082P00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G007082P00AtanDown ^ 2) 4 1 q11EdgeS003G007082P00AtanH5 q11EdgeS003G007082P00AtanH4 q11EdgeS003G007082P00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_5172ec5f83dcd83e : q11EdgeS003G007082P00AtanH3 = N3.frac (143473756602615561087497140628551123658828019937135) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G007082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G007082P00AtanH3_exact : hsum (-q11EdgeS003G007082P00AtanDown ^ 2) 3 3 = q11EdgeS003G007082P00AtanH3 := by
  have hBridge1 : q11EdgeS003G007082P00AtanDown = N3.frac (114754577251) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (114754577251 : Int) * (114754577251 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13168613000055726717001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G007082P00AtanDown * q11EdgeS003G007082P00AtanDown) = N3.frac (13168613000055726717001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082P00AtanDown ^ 2) = (q11EdgeS003G007082P00AtanDown * q11EdgeS003G007082P00AtanDown) := pow_two q11EdgeS003G007082P00AtanDown
  have hBridge8 : (q11EdgeS003G007082P00AtanDown ^ 2) = N3.frac (13168613000055726717001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G007082P00AtanDown ^ 2)) = N3.frac (-13168613000055726717001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13168613000055726717001) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G007082P00AtanH3 = N3.frac (143473756602615561087497140628551123658828019937135) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_5172ec5f83dcd83e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G007082P00AtanH4 = N3.frac (13179666498760419381314927) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f07ab3749f7145e2
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-13168613000055726717001 : Int) * (13179666498760419381314927 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-173557927591975402095379687194413612444185973927 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G007082P00AtanDown ^ 2)) * q11EdgeS003G007082P00AtanH4) = N3.frac (-173557927591975402095379687194413612444185973927) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-173557927591975402095379687194413612444185973927 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143473756602615561087497140628551123658828019937135 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G007082P00AtanDown ^ 2)) * q11EdgeS003G007082P00AtanH4)) = N3.frac (143473756602615561087497140628551123658828019937135) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143473756602615561087497140628551123658828019937135 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143473756602615561087497140628551123658828019937135 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G007082P00AtanDown ^ 2)) * q11EdgeS003G007082P00AtanH4)) = q11EdgeS003G007082P00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G007082P00AtanDown ^ 2) 3 2 q11EdgeS003G007082P00AtanH4 q11EdgeS003G007082P00AtanH3 q11EdgeS003G007082P00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_f15d601d57caf4b1 : q11EdgeS003G007082P00AtanH2 = N3.frac (1214978264009600168235373301534177090072779069555617881935786267956006844093) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G007082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G007082P00AtanH2_exact : hsum (-q11EdgeS003G007082P00AtanDown ^ 2) 2 4 = q11EdgeS003G007082P00AtanH2 := by
  have hBridge1 : q11EdgeS003G007082P00AtanDown = N3.frac (114754577251) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (114754577251 : Int) * (114754577251 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13168613000055726717001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G007082P00AtanDown * q11EdgeS003G007082P00AtanDown) = N3.frac (13168613000055726717001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082P00AtanDown ^ 2) = (q11EdgeS003G007082P00AtanDown * q11EdgeS003G007082P00AtanDown) := pow_two q11EdgeS003G007082P00AtanDown
  have hBridge8 : (q11EdgeS003G007082P00AtanDown ^ 2) = N3.frac (13168613000055726717001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G007082P00AtanDown ^ 2)) = N3.frac (-13168613000055726717001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13168613000055726717001) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G007082P00AtanH2 = N3.frac (1214978264009600168235373301534177090072779069555617881935786267956006844093) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f15d601d57caf4b1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G007082P00AtanH3 = N3.frac (143473756602615561087497140628551123658828019937135) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_5172ec5f83dcd83e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-13168613000055726717001 : Int) * (143473756602615561087497140628551123658828019937135 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-1889350376364034433170373296133088279133454195837211208497365907955732135 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G007082P00AtanDown ^ 2)) * q11EdgeS003G007082P00AtanH3) = N3.frac (-1889350376364034433170373296133088279133454195837211208497365907955732135) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-1889350376364034433170373296133088279133454195837211208497365907955732135 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1214978264009600168235373301534177090072779069555617881935786267956006844093 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G007082P00AtanDown ^ 2)) * q11EdgeS003G007082P00AtanH3)) = N3.frac (1214978264009600168235373301534177090072779069555617881935786267956006844093) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1214978264009600168235373301534177090072779069555617881935786267956006844093 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1214978264009600168235373301534177090072779069555617881935786267956006844093 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G007082P00AtanDown ^ 2)) * q11EdgeS003G007082P00AtanH3)) = q11EdgeS003G007082P00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G007082P00AtanDown ^ 2) 2 3 q11EdgeS003G007082P00AtanH3 q11EdgeS003G007082P00AtanH2 q11EdgeS003G007082P00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_03e5235c146837cb : q11EdgeS003G007082P00AtanH1 = N3.frac (2451065447926429185516142717455274393355956967794628031980038274808700497530018975919402420672220187) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G007082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G007082P00AtanH1_exact : hsum (-q11EdgeS003G007082P00AtanDown ^ 2) 1 5 = q11EdgeS003G007082P00AtanH1 := by
  have hBridge1 : q11EdgeS003G007082P00AtanDown = N3.frac (114754577251) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (114754577251 : Int) * (114754577251 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13168613000055726717001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G007082P00AtanDown * q11EdgeS003G007082P00AtanDown) = N3.frac (13168613000055726717001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082P00AtanDown ^ 2) = (q11EdgeS003G007082P00AtanDown * q11EdgeS003G007082P00AtanDown) := pow_two q11EdgeS003G007082P00AtanDown
  have hBridge8 : (q11EdgeS003G007082P00AtanDown ^ 2) = N3.frac (13168613000055726717001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G007082P00AtanDown ^ 2)) = N3.frac (-13168613000055726717001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13168613000055726717001) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G007082P00AtanH1 = N3.frac (2451065447926429185516142717455274393355956967794628031980038274808700497530018975919402420672220187) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_03e5235c146837cb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G007082P00AtanH2 = N3.frac (1214978264009600168235373301534177090072779069555617881935786267956006844093) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f15d601d57caf4b1
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-13168613000055726717001 : Int) * (1214978264009600168235373301534177090072779069555617881935786267956006844093 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-15999578562221959650107353170558299010166755527305917308794782225963285746620859357118789739525093 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G007082P00AtanDown ^ 2)) * q11EdgeS003G007082P00AtanH2) = N3.frac (-15999578562221959650107353170558299010166755527305917308794782225963285746620859357118789739525093) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-15999578562221959650107353170558299010166755527305917308794782225963285746620859357118789739525093 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2451065447926429185516142717455274393355956967794628031980038274808700497530018975919402420672220187 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G007082P00AtanDown ^ 2)) * q11EdgeS003G007082P00AtanH2)) = N3.frac (2451065447926429185516142717455274393355956967794628031980038274808700497530018975919402420672220187) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2451065447926429185516142717455274393355956967794628031980038274808700497530018975919402420672220187 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2451065447926429185516142717455274393355956967794628031980038274808700497530018975919402420672220187 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G007082P00AtanDown ^ 2)) * q11EdgeS003G007082P00AtanH2)) = q11EdgeS003G007082P00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G007082P00AtanDown ^ 2) 1 4 q11EdgeS003G007082P00AtanH2 q11EdgeS003G007082P00AtanH1 q11EdgeS003G007082P00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_37bcf7b03141dd42 : q11EdgeS003G007082P00AtanH0 = N3.frac (8915218695249586874911225116870009566244183446420725202557536097339774371232853050895143796179608698059532024719026756248653) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G007082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G007082P00AtanH0_exact : hsum (-q11EdgeS003G007082P00AtanDown ^ 2) 0 6 = q11EdgeS003G007082P00AtanH0 := by
  have hBridge1 : q11EdgeS003G007082P00AtanDown = N3.frac (114754577251) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (114754577251 : Int) * (114754577251 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13168613000055726717001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G007082P00AtanDown * q11EdgeS003G007082P00AtanDown) = N3.frac (13168613000055726717001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082P00AtanDown ^ 2) = (q11EdgeS003G007082P00AtanDown * q11EdgeS003G007082P00AtanDown) := pow_two q11EdgeS003G007082P00AtanDown
  have hBridge8 : (q11EdgeS003G007082P00AtanDown ^ 2) = N3.frac (13168613000055726717001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G007082P00AtanDown ^ 2)) = N3.frac (-13168613000055726717001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13168613000055726717001) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G007082P00AtanH0 = N3.frac (8915218695249586874911225116870009566244183446420725202557536097339774371232853050895143796179608698059532024719026756248653) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_37bcf7b03141dd42
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G007082P00AtanH1 = N3.frac (2451065447926429185516142717455274393355956967794628031980038274808700497530018975919402420672220187) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_03e5235c146837cb
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-13168613000055726717001 : Int) * (2451065447926429185516142717455274393355956967794628031980038274808700497530018975919402420672220187 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-32277132321551388246534814120426578308247125732534269400698573073569639055501688496577352936068887865872466166543308299187 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G007082P00AtanDown ^ 2)) * q11EdgeS003G007082P00AtanH1) = N3.frac (-32277132321551388246534814120426578308247125732534269400698573073569639055501688496577352936068887865872466166543308299187) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-32277132321551388246534814120426578308247125732534269400698573073569639055501688496577352936068887865872466166543308299187 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8915218695249586874911225116870009566244183446420725202557536097339774371232853050895143796179608698059532024719026756248653 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G007082P00AtanDown ^ 2)) * q11EdgeS003G007082P00AtanH1)) = N3.frac (8915218695249586874911225116870009566244183446420725202557536097339774371232853050895143796179608698059532024719026756248653) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8915218695249586874911225116870009566244183446420725202557536097339774371232853050895143796179608698059532024719026756248653 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8915218695249586874911225116870009566244183446420725202557536097339774371232853050895143796179608698059532024719026756248653 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G007082P00AtanDown ^ 2)) * q11EdgeS003G007082P00AtanH1)) = q11EdgeS003G007082P00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G007082P00AtanDown ^ 2) 0 5 q11EdgeS003G007082P00AtanH1 q11EdgeS003G007082P00AtanH0 q11EdgeS003G007082P00AtanH1_exact hBridge33
theorem q11EdgeS003G007082P00AtanP0_exact : (q11EdgeS003G007082P00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G007082P00AtanP0 := by
  have hBridge1 : q11EdgeS003G007082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G007082P00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_8cb816f1af15a85f : q11EdgeS003G007082P00AtanP1 = N3.frac (13168613000055726717001) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G007082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G007082P00AtanP1_exact : (q11EdgeS003G007082P00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G007082P00AtanP1 := by
  have hBridge1 : q11EdgeS003G007082P00AtanP1 = N3.frac (13168613000055726717001) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_8cb816f1af15a85f
  have hBridge2 : q11EdgeS003G007082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G007082P00AtanDown = N3.frac (114754577251) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (114754577251 : Int) * (114754577251 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13168613000055726717001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G007082P00AtanDown * q11EdgeS003G007082P00AtanDown) = N3.frac (13168613000055726717001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G007082P00AtanDown ^ 2) = (q11EdgeS003G007082P00AtanDown * q11EdgeS003G007082P00AtanDown) := pow_two q11EdgeS003G007082P00AtanDown
  have hBridge10 : (q11EdgeS003G007082P00AtanDown ^ 2) = N3.frac (13168613000055726717001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (13168613000055726717001 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13168613000055726717001 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G007082P00AtanP0 * (q11EdgeS003G007082P00AtanDown ^ 2)) = N3.frac (13168613000055726717001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13168613000055726717001 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (13168613000055726717001 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G007082P00AtanP0 * (q11EdgeS003G007082P00AtanDown ^ 2)) = q11EdgeS003G007082P00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G007082P00AtanDown ^ 2) 0 q11EdgeS003G007082P00AtanP0 q11EdgeS003G007082P00AtanP1 q11EdgeS003G007082P00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_fb21171924c34bc0 : q11EdgeS003G007082P00AtanP2 = N3.frac (173412368345236687139896484692987709542434001) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G007082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G007082P00AtanP2_exact : (q11EdgeS003G007082P00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G007082P00AtanP2 := by
  have hBridge1 : q11EdgeS003G007082P00AtanP2 = N3.frac (173412368345236687139896484692987709542434001) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_fb21171924c34bc0
  have hBridge2 : q11EdgeS003G007082P00AtanP1 = N3.frac (13168613000055726717001) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_8cb816f1af15a85f
  have hBridge3 : q11EdgeS003G007082P00AtanDown = N3.frac (114754577251) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (114754577251 : Int) * (114754577251 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13168613000055726717001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G007082P00AtanDown * q11EdgeS003G007082P00AtanDown) = N3.frac (13168613000055726717001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G007082P00AtanDown ^ 2) = (q11EdgeS003G007082P00AtanDown * q11EdgeS003G007082P00AtanDown) := pow_two q11EdgeS003G007082P00AtanDown
  have hBridge10 : (q11EdgeS003G007082P00AtanDown ^ 2) = N3.frac (13168613000055726717001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (13168613000055726717001 : Int) * (13168613000055726717001 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (173412368345236687139896484692987709542434001 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G007082P00AtanP1 * (q11EdgeS003G007082P00AtanDown ^ 2)) = N3.frac (173412368345236687139896484692987709542434001) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (173412368345236687139896484692987709542434001 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (173412368345236687139896484692987709542434001 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G007082P00AtanP1 * (q11EdgeS003G007082P00AtanDown ^ 2)) = q11EdgeS003G007082P00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G007082P00AtanDown ^ 2) 1 q11EdgeS003G007082P00AtanP1 q11EdgeS003G007082P00AtanP2 q11EdgeS003G007082P00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_cf7c606ce5341f78 : q11EdgeS003G007082P00AtanP3 = N3.frac (2283600368161536028322621842512986748219641291669455406774447151001) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G007082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G007082P00AtanP3_exact : (q11EdgeS003G007082P00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G007082P00AtanP3 := by
  have hBridge1 : q11EdgeS003G007082P00AtanP3 = N3.frac (2283600368161536028322621842512986748219641291669455406774447151001) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_cf7c606ce5341f78
  have hBridge2 : q11EdgeS003G007082P00AtanP2 = N3.frac (173412368345236687139896484692987709542434001) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_fb21171924c34bc0
  have hBridge3 : q11EdgeS003G007082P00AtanDown = N3.frac (114754577251) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (114754577251 : Int) * (114754577251 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13168613000055726717001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G007082P00AtanDown * q11EdgeS003G007082P00AtanDown) = N3.frac (13168613000055726717001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G007082P00AtanDown ^ 2) = (q11EdgeS003G007082P00AtanDown * q11EdgeS003G007082P00AtanDown) := pow_two q11EdgeS003G007082P00AtanDown
  have hBridge10 : (q11EdgeS003G007082P00AtanDown ^ 2) = N3.frac (13168613000055726717001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (173412368345236687139896484692987709542434001 : Int) * (13168613000055726717001 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (2283600368161536028322621842512986748219641291669455406774447151001 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G007082P00AtanP2 * (q11EdgeS003G007082P00AtanDown ^ 2)) = N3.frac (2283600368161536028322621842512986748219641291669455406774447151001) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2283600368161536028322621842512986748219641291669455406774447151001 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (2283600368161536028322621842512986748219641291669455406774447151001 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G007082P00AtanP2 * (q11EdgeS003G007082P00AtanDown ^ 2)) = q11EdgeS003G007082P00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G007082P00AtanDown ^ 2) 2 q11EdgeS003G007082P00AtanP2 q11EdgeS003G007082P00AtanP3 q11EdgeS003G007082P00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_ea7c198706a96a6c : q11EdgeS003G007082P00AtanP4 = N3.frac (30071849495104046993997563518304270229576957572000481363420870660773840567622063440868001) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G007082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G007082P00AtanP4_exact : (q11EdgeS003G007082P00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G007082P00AtanP4 := by
  have hBridge1 : q11EdgeS003G007082P00AtanP4 = N3.frac (30071849495104046993997563518304270229576957572000481363420870660773840567622063440868001) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ea7c198706a96a6c
  have hBridge2 : q11EdgeS003G007082P00AtanP3 = N3.frac (2283600368161536028322621842512986748219641291669455406774447151001) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_cf7c606ce5341f78
  have hBridge3 : q11EdgeS003G007082P00AtanDown = N3.frac (114754577251) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (114754577251 : Int) * (114754577251 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13168613000055726717001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G007082P00AtanDown * q11EdgeS003G007082P00AtanDown) = N3.frac (13168613000055726717001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G007082P00AtanDown ^ 2) = (q11EdgeS003G007082P00AtanDown * q11EdgeS003G007082P00AtanDown) := pow_two q11EdgeS003G007082P00AtanDown
  have hBridge10 : (q11EdgeS003G007082P00AtanDown ^ 2) = N3.frac (13168613000055726717001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2283600368161536028322621842512986748219641291669455406774447151001 : Int) * (13168613000055726717001 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (30071849495104046993997563518304270229576957572000481363420870660773840567622063440868001 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G007082P00AtanP3 * (q11EdgeS003G007082P00AtanDown ^ 2)) = N3.frac (30071849495104046993997563518304270229576957572000481363420870660773840567622063440868001) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (30071849495104046993997563518304270229576957572000481363420870660773840567622063440868001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (30071849495104046993997563518304270229576957572000481363420870660773840567622063440868001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G007082P00AtanP3 * (q11EdgeS003G007082P00AtanDown ^ 2)) = q11EdgeS003G007082P00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G007082P00AtanDown ^ 2) 3 q11EdgeS003G007082P00AtanP3 q11EdgeS003G007082P00AtanP4 q11EdgeS003G007082P00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_483f712931ac9520 : q11EdgeS003G007082P00AtanP5 = N3.frac (396004548196946395044277564877351657868588171933587439303167256761160116451285251399214857185505919389523585001) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G007082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G007082P00AtanP5_exact : (q11EdgeS003G007082P00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G007082P00AtanP5 := by
  have hBridge1 : q11EdgeS003G007082P00AtanP5 = N3.frac (396004548196946395044277564877351657868588171933587439303167256761160116451285251399214857185505919389523585001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_483f712931ac9520
  have hBridge2 : q11EdgeS003G007082P00AtanP4 = N3.frac (30071849495104046993997563518304270229576957572000481363420870660773840567622063440868001) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ea7c198706a96a6c
  have hBridge3 : q11EdgeS003G007082P00AtanDown = N3.frac (114754577251) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (114754577251 : Int) * (114754577251 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13168613000055726717001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G007082P00AtanDown * q11EdgeS003G007082P00AtanDown) = N3.frac (13168613000055726717001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G007082P00AtanDown ^ 2) = (q11EdgeS003G007082P00AtanDown * q11EdgeS003G007082P00AtanDown) := pow_two q11EdgeS003G007082P00AtanDown
  have hBridge10 : (q11EdgeS003G007082P00AtanDown ^ 2) = N3.frac (13168613000055726717001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (30071849495104046993997563518304270229576957572000481363420870660773840567622063440868001 : Int) * (13168613000055726717001 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (396004548196946395044277564877351657868588171933587439303167256761160116451285251399214857185505919389523585001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G007082P00AtanP4 * (q11EdgeS003G007082P00AtanDown ^ 2)) = N3.frac (396004548196946395044277564877351657868588171933587439303167256761160116451285251399214857185505919389523585001) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (396004548196946395044277564877351657868588171933587439303167256761160116451285251399214857185505919389523585001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (396004548196946395044277564877351657868588171933587439303167256761160116451285251399214857185505919389523585001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G007082P00AtanP4 * (q11EdgeS003G007082P00AtanDown ^ 2)) = q11EdgeS003G007082P00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G007082P00AtanDown ^ 2) 4 q11EdgeS003G007082P00AtanP4 q11EdgeS003G007082P00AtanP5 q11EdgeS003G007082P00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_5d0f9556a3f46c01 : q11EdgeS003G007082P00AtanP6 = N3.frac (5214830641467502891471689213021236052102256085683275677749158236756086870942407501941897935733645847269803664979603912505565695302001) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G007082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G007082P00AtanP6_exact : (q11EdgeS003G007082P00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G007082P00AtanP6 := by
  have hBridge1 : q11EdgeS003G007082P00AtanP6 = N3.frac (5214830641467502891471689213021236052102256085683275677749158236756086870942407501941897935733645847269803664979603912505565695302001) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_5d0f9556a3f46c01
  have hBridge2 : q11EdgeS003G007082P00AtanP5 = N3.frac (396004548196946395044277564877351657868588171933587439303167256761160116451285251399214857185505919389523585001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_483f712931ac9520
  have hBridge3 : q11EdgeS003G007082P00AtanDown = N3.frac (114754577251) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (114754577251 : Int) * (114754577251 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13168613000055726717001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G007082P00AtanDown * q11EdgeS003G007082P00AtanDown) = N3.frac (13168613000055726717001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G007082P00AtanDown ^ 2) = (q11EdgeS003G007082P00AtanDown * q11EdgeS003G007082P00AtanDown) := pow_two q11EdgeS003G007082P00AtanDown
  have hBridge10 : (q11EdgeS003G007082P00AtanDown ^ 2) = N3.frac (13168613000055726717001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (396004548196946395044277564877351657868588171933587439303167256761160116451285251399214857185505919389523585001 : Int) * (13168613000055726717001 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (5214830641467502891471689213021236052102256085683275677749158236756086870942407501941897935733645847269803664979603912505565695302001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G007082P00AtanP5 * (q11EdgeS003G007082P00AtanDown ^ 2)) = N3.frac (5214830641467502891471689213021236052102256085683275677749158236756086870942407501941897935733645847269803664979603912505565695302001) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5214830641467502891471689213021236052102256085683275677749158236756086870942407501941897935733645847269803664979603912505565695302001 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (5214830641467502891471689213021236052102256085683275677749158236756086870942407501941897935733645847269803664979603912505565695302001 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G007082P00AtanP5 * (q11EdgeS003G007082P00AtanDown ^ 2)) = q11EdgeS003G007082P00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G007082P00AtanDown ^ 2) 5 q11EdgeS003G007082P00AtanP5 q11EdgeS003G007082P00AtanP6 q11EdgeS003G007082P00AtanP5_exact hBridge19
def q11EdgeS003G007082P00AtanSeries : QI := ⟨((16078481265543679791839349647672338237274297771667314521298874475073271014068931672492434336733081654878771921077627789763611437643799174306694742137513255991349 : Rat) / (45045 * 2 ^ 520)), ((16078481265688446045290214867335760879524435452085336333661284070057517035778769284244609548757555691563382266302003152238514857794107450731162776729733695178699 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS003G007082P00AtanShifted : QI := ⟨((16078481265543679791839349647672338237274297771667314521298874475073271014068931672492434336733081654878771921077627789763611437643799174306694742137513255991349 : Rat) / (45045 * 2 ^ 520)), ((16078481265688446045290214867335760879524435452085336333661284070057517035778769284244609548757555691563382266302003152238514857794107450731162776729733695178699 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS003G007082P00AtanPositive : QI := ⟨((4325601903093976864683974087753107445606383017939176595496675650399649524972629698116542937343521406234007914136376283855523876962755832023712724138884501295533932341204593057 : Rat) / (859165191650390625 * 2 ^ 520)), ((4325601903096738061854688032115077983340958994962388555450787968013663845386701193707700987761704591408077549389488378993068207579075133906459867588016248154868753904180155999 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS003G007082P00AtanValue : QI := ⟨((806384106883 : Rat) / 549755813888), ((201596026721 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_86c54c1cbd60fcc9 : q11EdgeS003G007082P00AtanSeries.lo = N3.frac (16078481265543679791839349647672338237274297771667314521298874475073271014068931672492434336733081654878771921077627789763611437643799174306694742137513255991349) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G007082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6229206fc42332d5 : q11EdgeS003G007082P00AtanSeries.hi = N3.frac (16078481265688446045290214867335760879524435452085336333661284070057517035778769284244609548757555691563382266302003152238514857794107450731162776729733695178699) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G007082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G007082P00AtanSeries_exact : atser q11EdgeS003G007082P00AtanRatio = q11EdgeS003G007082P00AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G007082P00AtanRatio q11EdgeS003G007082P00AtanDown q11EdgeS003G007082P00AtanUp q11EdgeS003G007082P00AtanH0 q11EdgeS003G007082P00AtanP6 q11EdgeS003G007082P00AtanSeries
    q11EdgeS003G007082P00AtanDown_exact q11EdgeS003G007082P00AtanUp_exact q11EdgeS003G007082P00AtanH0_exact q11EdgeS003G007082P00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G007082P00AtanDown = N3.frac (114754577251) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G007082P00AtanUp = N3.frac (28688644313) (274877906944) := rfl
  have hBridge6 : q11EdgeS003G007082P00AtanH0 = N3.frac (8915218695249586874911225116870009566244183446420725202557536097339774371232853050895143796179608698059532024719026756248653) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_37bcf7b03141dd42
  have hBridge7 : q11EdgeS003G007082P00AtanP6 = N3.frac (5214830641467502891471689213021236052102256085683275677749158236756086870942407501941897935733645847269803664979603912505565695302001) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_5d0f9556a3f46c01
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (114754577251 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 114754577251 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G007082P00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (114754577251 : Int) * (8915218695249586874911225116870009566244183446420725202557536097339774371232853050895143796179608698059532024719026756248653 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (1023062152473578143762835856440911016094677151231702529704331398854398193678550387538077813459446305012424101527527997469471997653192903 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G007082P00AtanDown * q11EdgeS003G007082P00AtanH0) = N3.frac (1023062152473578143762835856440911016094677151231702529704331398854398193678550387538077813459446305012424101527527997469471997653192903) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (114754577251 : Int) * (5214830641467502891471689213021236052102256085683275677749158236756086870942407501941897935733645847269803664979603912505565695302001 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (598425685697164444565453828875108827644474606935926333880995160680049318476027368853513459179704095740398032112504880517001783548989001529379251 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G007082P00AtanDown * q11EdgeS003G007082P00AtanP6) = N3.frac (598425685697164444565453828875108827644474606935926333880995160680049318476027368853513459179704095740398032112504880517001783548989001529379251) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (598425685697164444565453828875108827644474606935926333880995160680049318476027368853513459179704095740398032112504880517001783548989001529379251 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (598425685697164444565453828875108827644474606935926333880995160680049318476027368853513459179704095740398032112504880517001783548989001529379251 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G007082P00AtanDown * q11EdgeS003G007082P00AtanP6) / (13 : Rat)) = N3.frac (598425685697164444565453828875108827644474606935926333880995160680049318476027368853513459179704095740398032112504880517001783548989001529379251) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((1023062152473578143762835856440911016094677151231702529704331398854398193678550387538077813459446305012424101527527997469471997653192903 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (598425685697164444565453828875108827644474606935926333880995160680049318476027368853513459179704095740398032112504880517001783548989001529379251 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (16078481265543679791839349647672338237274297771667314521298874475073271014068931672492434336733081654878771921077627789763611437643799174306694742137513255991349 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G007082P00AtanDown * q11EdgeS003G007082P00AtanH0) - ((q11EdgeS003G007082P00AtanDown * q11EdgeS003G007082P00AtanP6) / (13 : Rat))) = N3.frac (16078481265543679791839349647672338237274297771667314521298874475073271014068931672492434336733081654878771921077627789763611437643799174306694742137513255991349) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((1023062152473578143762835856440911016094677151231702529704331398854398193678550387538077813459446305012424101527527997469471997653192903 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (598425685697164444565453828875108827644474606935926333880995160680049318476027368853513459179704095740398032112504880517001783548989001529379251 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (16078481265547826881841230997273176832308402275842890730324940444567066310532444414269473206399236503150887270461108748126151096465781996666689235918111854200779 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G007082P00AtanDown * q11EdgeS003G007082P00AtanH0) + ((q11EdgeS003G007082P00AtanDown * q11EdgeS003G007082P00AtanP6) / (13 : Rat))) = N3.frac (16078481265547826881841230997273176832308402275842890730324940444567066310532444414269473206399236503150887270461108748126151096465781996666689235918111854200779) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((28688644313 : Int) * 1099511627776 - (114754577251 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS003G007082P00AtanUp - q11EdgeS003G007082P00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((16078481265547826881841230997273176832308402275842890730324940444567066310532444414269473206399236503150887270461108748126151096465781996666689235918111854200779 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (16078481265688446045290214867335760879524435452085336333661284070057517035778769284244609548757555691563382266302003152238514857794107450731162776729733695178699 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G007082P00AtanDown * q11EdgeS003G007082P00AtanH0) + ((q11EdgeS003G007082P00AtanDown * q11EdgeS003G007082P00AtanP6) / (13 : Rat))) + (q11EdgeS003G007082P00AtanUp - q11EdgeS003G007082P00AtanDown)) = N3.frac (16078481265688446045290214867335760879524435452085336333661284070057517035778769284244609548757555691563382266302003152238514857794107450731162776729733695178699) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G007082P00AtanSeries.lo = N3.frac (16078481265543679791839349647672338237274297771667314521298874475073271014068931672492434336733081654878771921077627789763611437643799174306694742137513255991349) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_86c54c1cbd60fcc9
  have hBridge52 : q11EdgeS003G007082P00AtanSeries.hi = N3.frac (16078481265688446045290214867335760879524435452085336333661284070057517035778769284244609548757555691563382266302003152238514857794107450731162776729733695178699) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6229206fc42332d5
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (16078481265543679791839349647672338237274297771667314521298874475073271014068931672492434336733081654878771921077627789763611437643799174306694742137513255991349 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (16078481265543679791839349647672338237274297771667314521298874475073271014068931672492434336733081654878771921077627789763611437643799174306694742137513255991349 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G007082P00AtanDown * q11EdgeS003G007082P00AtanH0) - ((q11EdgeS003G007082P00AtanDown * q11EdgeS003G007082P00AtanP6) / (13 : Rat))) = q11EdgeS003G007082P00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (16078481265688446045290214867335760879524435452085336333661284070057517035778769284244609548757555691563382266302003152238514857794107450731162776729733695178699 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (16078481265688446045290214867335760879524435452085336333661284070057517035778769284244609548757555691563382266302003152238514857794107450731162776729733695178699 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G007082P00AtanDown * q11EdgeS003G007082P00AtanH0) + ((q11EdgeS003G007082P00AtanDown * q11EdgeS003G007082P00AtanP6) / (13 : Rat))) + (q11EdgeS003G007082P00AtanUp - q11EdgeS003G007082P00AtanDown)) = q11EdgeS003G007082P00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_c639783b0799dc87 : q11EdgeS003G007082P00AtanShifted.lo = N3.frac (16078481265543679791839349647672338237274297771667314521298874475073271014068931672492434336733081654878771921077627789763611437643799174306694742137513255991349) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G007082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_df23b55c84d32518 : q11EdgeS003G007082P00AtanShifted.hi = N3.frac (16078481265688446045290214867335760879524435452085336333661284070057517035778769284244609548757555691563382266302003152238514857794107450731162776729733695178699) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G007082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G007082P00AtanShifted_exact : atanS q11EdgeS003G007082P00AtanReduced = q11EdgeS003G007082P00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G007082P00AtanReduced q11EdgeS003G007082P00AtanRatio q11EdgeS003G007082P00AtanIndex q11EdgeS003G007082P00AtanSeries q11EdgeS003G007082P00AtanShifted
    q11EdgeS003G007082P00AtanIndex_exact q11EdgeS003G007082P00AtanRatio_exact q11EdgeS003G007082P00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G007082P00AtanSeries.lo = N3.frac (16078481265543679791839349647672338237274297771667314521298874475073271014068931672492434336733081654878771921077627789763611437643799174306694742137513255991349) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_86c54c1cbd60fcc9
  have hBridge5 : q11EdgeS003G007082P00AtanSeries.hi = N3.frac (16078481265688446045290214867335760879524435452085336333661284070057517035778769284244609548757555691563382266302003152238514857794107450731162776729733695178699) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6229206fc42332d5
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (16078481265543679791839349647672338237274297771667314521298874475073271014068931672492434336733081654878771921077627789763611437643799174306694742137513255991349 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (16078481265543679791839349647672338237274297771667314521298874475073271014068931672492434336733081654878771921077627789763611437643799174306694742137513255991349 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS003G007082P00AtanSeries.lo) = N3.frac (16078481265543679791839349647672338237274297771667314521298874475073271014068931672492434336733081654878771921077627789763611437643799174306694742137513255991349) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (16078481265688446045290214867335760879524435452085336333661284070057517035778769284244609548757555691563382266302003152238514857794107450731162776729733695178699 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (16078481265688446045290214867335760879524435452085336333661284070057517035778769284244609548757555691563382266302003152238514857794107450731162776729733695178699 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS003G007082P00AtanSeries.hi) = N3.frac (16078481265688446045290214867335760879524435452085336333661284070057517035778769284244609548757555691563382266302003152238514857794107450731162776729733695178699) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS003G007082P00AtanShifted.lo = N3.frac (16078481265543679791839349647672338237274297771667314521298874475073271014068931672492434336733081654878771921077627789763611437643799174306694742137513255991349) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c639783b0799dc87
  have hBridge17 : q11EdgeS003G007082P00AtanShifted.hi = N3.frac (16078481265688446045290214867335760879524435452085336333661284070057517035778769284244609548757555691563382266302003152238514857794107450731162776729733695178699) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_df23b55c84d32518
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (16078481265543679791839349647672338237274297771667314521298874475073271014068931672492434336733081654878771921077627789763611437643799174306694742137513255991349 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (16078481265543679791839349647672338237274297771667314521298874475073271014068931672492434336733081654878771921077627789763611437643799174306694742137513255991349 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS003G007082P00AtanSeries.lo) = q11EdgeS003G007082P00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (16078481265688446045290214867335760879524435452085336333661284070057517035778769284244609548757555691563382266302003152238514857794107450731162776729733695178699 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (16078481265688446045290214867335760879524435452085336333661284070057517035778769284244609548757555691563382266302003152238514857794107450731162776729733695178699 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS003G007082P00AtanSeries.hi) = q11EdgeS003G007082P00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS003G007082P00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_21c30c5456e78e76 : q11EdgeS003G007082P00AtanPositive.lo = N3.frac (4325601903093976864683974087753107445606383017939176595496675650399649524972629698116542937343521406234007914136376283855523876962755832023712724138884501295533932341204593057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G007082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2f374c824f91b31b : q11EdgeS003G007082P00AtanPositive.hi = N3.frac (4325601903096738061854688032115077983340958994962388555450787968013663845386701193707700987761704591408077549389488378993068207579075133906459867588016248154868753904180155999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G007082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G007082P00AtanPositive_exact : atanP q11EdgeS003G007082P00AtanMagnitude = q11EdgeS003G007082P00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G007082P00AtanMagnitude q11EdgeS003G007082P00AtanReduced q11EdgeS003G007082P00AtanShifted q11EdgeS003G007082P00AtanPositive
    q11EdgeS003G007082P00AtanReduced_exact q11EdgeS003G007082P00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G007082P00AtanMagnitude = N3.frac (1195860167363647035199) (124810347150000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (124810347150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 124810347149999999999 rfl
  have hInt7 : (1 : Int) * 124810347150000000000 < (1195860167363647035199 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1071049820213647035198 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G007082P00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G007082P00AtanShifted.lo = N3.frac (16078481265543679791839349647672338237274297771667314521298874475073271014068931672492434336733081654878771921077627789763611437643799174306694742137513255991349) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c639783b0799dc87
  have hBridge24 : q11EdgeS003G007082P00AtanShifted.hi = N3.frac (16078481265688446045290214867335760879524435452085336333661284070057517035778769284244609548757555691563382266302003152238514857794107450731162776729733695178699) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_df23b55c84d32518
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (16078481265688446045290214867335760879524435452085336333661284070057517035778769284244609548757555691563382266302003152238514857794107450731162776729733695178699 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4325601903093976864683974087753107445606383017939176595496675650399649524972629698116542937343521406234007914136376283855523876962755832023712724138884501295533932341204593057 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G007082P00AtanShifted.hi) = N3.frac (4325601903093976864683974087753107445606383017939176595496675650399649524972629698116542937343521406234007914136376283855523876962755832023712724138884501295533932341204593057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (16078481265543679791839349647672338237274297771667314521298874475073271014068931672492434336733081654878771921077627789763611437643799174306694742137513255991349 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4325601903096738061854688032115077983340958994962388555450787968013663845386701193707700987761704591408077549389488378993068207579075133906459867588016248154868753904180155999 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G007082P00AtanShifted.lo) = N3.frac (4325601903096738061854688032115077983340958994962388555450787968013663845386701193707700987761704591408077549389488378993068207579075133906459867588016248154868753904180155999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G007082P00AtanPositive.lo = N3.frac (4325601903093976864683974087753107445606383017939176595496675650399649524972629698116542937343521406234007914136376283855523876962755832023712724138884501295533932341204593057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_21c30c5456e78e76
  have hBridge46 : q11EdgeS003G007082P00AtanPositive.hi = N3.frac (4325601903096738061854688032115077983340958994962388555450787968013663845386701193707700987761704591408077549389488378993068207579075133906459867588016248154868753904180155999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2f374c824f91b31b
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4325601903093976864683974087753107445606383017939176595496675650399649524972629698116542937343521406234007914136376283855523876962755832023712724138884501295533932341204593057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4325601903093976864683974087753107445606383017939176595496675650399649524972629698116542937343521406234007914136376283855523876962755832023712724138884501295533932341204593057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G007082P00AtanShifted.hi) = q11EdgeS003G007082P00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4325601903096738061854688032115077983340958994962388555450787968013663845386701193707700987761704591408077549389488378993068207579075133906459867588016248154868753904180155999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4325601903096738061854688032115077983340958994962388555450787968013663845386701193707700987761704591408077549389488378993068207579075133906459867588016248154868753904180155999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G007082P00AtanShifted.lo) = q11EdgeS003G007082P00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G007082P00AtanValue_exact : atanI q11EdgeS003G007082P00AtanArgument = q11EdgeS003G007082P00AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G007082P00AtanArgument q11EdgeS003G007082P00AtanMagnitude q11EdgeS003G007082P00AtanPositive q11EdgeS003G007082P00AtanValue
    q11EdgeS003G007082P00AtanMagnitude_exact q11EdgeS003G007082P00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G007082P00AtanArgument = N3.frac (1195860167363647035199) (124810347150000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (124810347150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 124810347149999999999 rfl
  have hInt7 : (0 : Int) * 124810347150000000000 ≤ (1195860167363647035199 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1195860167363647035199 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G007082P00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G007082P00AtanPositive.lo = N3.frac (4325601903093976864683974087753107445606383017939176595496675650399649524972629698116542937343521406234007914136376283855523876962755832023712724138884501295533932341204593057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_21c30c5456e78e76
  have hBridge10 : q11EdgeS003G007082P00AtanPositive.hi = N3.frac (4325601903096738061854688032115077983340958994962388555450787968013663845386701193707700987761704591408077549389488378993068207579075133906459867588016248154868753904180155999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2f374c824f91b31b
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1612768213766 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4325601903093976864683974087753107445606383017939176595496675650399649524972629698116542937343521406234007914136376283855523876962755832023712724138884501295533932341204593057 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 976900683226136038946402561865191821240914897250318945742626151562775763626752523237441466347015321448649536137335491171313560084468023169262718320785373120112748749737951232 rfl
  have hInt13 : (4325601903093976864683974087753107445606383017939176595496675650399649524972629698116542937343521406234007914136376283855523876962755832023712724138884501295533932341204593057 : Int) * 1099511627776 < ((1612768213766 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1972096915427498171748480036006792254991057922029878123102871041955031173554218783256896559829391733728584277593183376800890266337720127432480952184483465279887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS003G007082P00AtanPositive.lo) = N3.frac (1612768213766) 1099511627776 := root129_rdn_cert (1612768213766 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1612768213768 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4325601903096738061854688032115077983340958994962388555450787968013663845386701193707700987761704591408077549389488378993068207579075133906459867588016248154868753904180155999 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1063871480354676549743243659490871678946299102987482481813930866295145279522776624926374879464342829795289216881958190508658656529533056936541091001121892025878453218101428223 rfl
  have hInt17 : (4325601903096738061854688032115077983340958994962388555450787968013663845386701193707700987761704591408077549389488378993068207579075133906459867588016248154868753904180155999 : Int) * 1099511627776 ≤ (1612768213768 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1885126118298957660951638938381112397285673716292714587031566327222661657658194681567963146712064225381944596848560677463545169892655093665202579504146946374121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS003G007082P00AtanPositive.hi) = N3.frac (1612768213768) 1099511627776 := root129_rup_cert (1612768213768 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G007082P00AtanValue.lo = N3.frac (806384106883) (549755813888) := rfl
  have hBridge20 : q11EdgeS003G007082P00AtanValue.hi = N3.frac (201596026721) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1612768213766 : Int) * 549755813888 = (806384106883 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G007082P00AtanPositive.lo) = q11EdgeS003G007082P00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1612768213768 : Int) * 137438953472 = (201596026721 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G007082P00AtanPositive.hi) = q11EdgeS003G007082P00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G007082P00 : EV := ⟨⟨((-197898063047 : Rat) / 1099511627776), ((-197898063043 : Rat) / 1099511627776)⟩, ⟨((838367657705 : Rat) / 1099511627776), ((419183828853 : Rat) / 549755813888)⟩, ⟨((806384106883 : Rat) / 549755813888), ((201596026721 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS003G007082P00AtU_exact : edge q11EdgeS003G007082P00U q11EdgeS003G007082Y = q11EdgeS003G007082P00 := by
  refine q11Edge082_exact q11EdgeS003G007082P00U q11EdgeS003G007082Y q11EdgeS003G007082P00LogArgument q11EdgeS003G007082P00AtanArgument q11EdgeS003G007082P00LogValue q11EdgeS003G007082P00AtanValue q11EdgeS003G007082P00
    q11EdgeS003G007082P00LogArgument_exact q11EdgeS003G007082P00AtanArgument_exact q11EdgeS003G007082P00LogValue_exact q11EdgeS003G007082P00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G007082P00U = N3.frac (10762741506272823316791) (5048122173231326045000) := rfl
  have hBridge5 : q11EdgeS003G007082Y = N3.frac (224658624870000000) (1009624434646265209) := rfl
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
  have hInt17 : 0 < (5048122173231326045000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5048122173231326044999 rfl
  have hInt18 : (0 : Int) * 5048122173231326045000 ≤ (10762741506272823316791 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10762741506272823316791 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G007082P00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1009624434646265209 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1009624434646265208 rfl
  have hInt22 : (0 : Int) * 1009624434646265209 ≤ (224658624870000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 224658624870000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G007082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G007082P00LogValue.lo = N3.frac (838367657705) (549755813888) := rfl
  have hBridge25 : q11EdgeS003G007082P00LogValue.hi = N3.frac (419183828853) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (838367657705 : Int) * (1099511627776 : Int) = (838367657705 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G007082P00LogValue.lo) = N3.frac (838367657705) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (419183828853 : Int) * (549755813888 : Int) = (419183828853 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G007082P00LogValue.hi) = N3.frac (419183828853) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G007082P00AtanValue.lo = N3.frac (806384106883) (549755813888) := rfl
  have hBridge37 : q11EdgeS003G007082P00AtanValue.hi = N3.frac (201596026721) (137438953472) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((838367657705 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-261143970071 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G007082P00LogValue.lo) - (1 : Rat)) = N3.frac (-261143970071) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5048122173231326045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5550469027901693953532934225920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (10762741506272823316791 : Int) * (-261143970071 : Int) * (5550469027901693953532934225920000 : Int) = (-2810625045796019631000739855762161 : Int) * 5048122173231326045000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS003G007082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G007082P00LogValue.lo) - (1 : Rat))) = N3.frac (-2810625045796019631000739855762161) (5550469027901693953532934225920000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1009624434646265209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4336303928048198401197604864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (224658624870000000 : Int) * (806384106883 : Int) * (4336303928048198401197604864 : Int) = (1415321441948108452970390625 : Int) * 1009624434646265209 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS003G007082Y * q11EdgeS003G007082P00AtanValue.lo) = N3.frac (1415321441948108452970390625) (4336303928048198401197604864) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5550469027901693953532934225920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4336303928048198401197604864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5550469027901693953532934225920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-2810625045796019631000739855762161 : Int) * 4336303928048198401197604864 + (1415321441948108452970390625 : Int) * 5550469027901693953532934225920000) * (5550469027901693953532934225920000 : Int) = (-999013600102440811198639855762161 : Int) * 5550469027901693953532934225920000 * 4336303928048198401197604864 := rfl
  have hBridge57 : ((q11EdgeS003G007082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G007082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS003G007082Y * q11EdgeS003G007082P00AtanValue.lo)) = N3.frac (-999013600102440811198639855762161) (5550469027901693953532934225920000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((419183828853 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-130571985035 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G007082P00LogValue.hi) - (1 : Rat)) = N3.frac (-130571985035) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5048122173231326045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (555046902790169395353293422592000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (10762741506272823316791 : Int) * (-130571985035 : Int) * (555046902790169395353293422592000 : Int) = (-281062504578525688949446703244537 : Int) * 5048122173231326045000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS003G007082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G007082P00LogValue.hi) - (1 : Rat))) = N3.frac (-281062504578525688949446703244537) (555046902790169395353293422592000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1009624434646265209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1084075982012049600299401216 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (224658624870000000 : Int) * (201596026721 : Int) * (1084075982012049600299401216 : Int) = (353830360487465899619296875 : Int) * 1009624434646265209 * 137438953472 := rfl
  have hBridge72 : (q11EdgeS003G007082Y * q11EdgeS003G007082P00AtanValue.hi) = N3.frac (353830360487465899619296875) (1084075982012049600299401216) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (555046902790169395353293422592000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1084075982012049600299401216 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (19139548372074806736320462848000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-281062504578525688949446703244537 : Int) * 1084075982012049600299401216 + (353830360487465899619296875 : Int) * 555046902790169395353293422592000) * (19139548372074806736320462848000 : Int) = (-3444874483067005115322989767053 : Int) * 555046902790169395353293422592000 * 1084075982012049600299401216 := rfl
  have hBridge77 : ((q11EdgeS003G007082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G007082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS003G007082Y * q11EdgeS003G007082P00AtanValue.hi)) = N3.frac (-3444874483067005115322989767053) (19139548372074806736320462848000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5550469027901693953532934225920000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-197898063047 : Int) * 5550469027901693953532934225920000 ≤ (-999013600102440811198639855762161 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5113615462648908345776807360856064 rfl
  have hInt80 : (-999013600102440811198639855762161 : Int) * 1099511627776 < ((-197898063047 : Int)+1) * 5550469027901693953532934225920000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 436853565252785607756126865063935 rfl
  have hBridge81 : (rdn ((q11EdgeS003G007082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G007082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS003G007082Y * q11EdgeS003G007082P00AtanValue.lo))) = N3.frac (-197898063047) 1099511627776 := root129_rdn_cert (-197898063047 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (19139548372074806736320462848000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-197898063043 : Int)-1) * 19139548372074806736320462848000 < (-3444874483067005115322989767053 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9538329362363762513328704847871 rfl
  have hInt84 : (-3444874483067005115322989767053 : Int) * 1099511627776 ≤ (-197898063043 : Int) * 19139548372074806736320462848000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9601219009711044222991758000128 rfl
  have hBridge85 : (rup ((q11EdgeS003G007082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G007082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS003G007082Y * q11EdgeS003G007082P00AtanValue.hi))) = N3.frac (-197898063043) 1099511627776 := root129_rup_cert (-197898063043 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G007082P00.g.lo = N3.frac (-197898063047) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-197898063047 : Int) * 1099511627776 = (-197898063047 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G007082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G007082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS003G007082Y * q11EdgeS003G007082P00AtanValue.lo))) = q11EdgeS003G007082P00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G007082P00.g.hi = N3.frac (-197898063043) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-197898063043 : Int) * 1099511627776 = (-197898063043 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G007082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G007082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS003G007082Y * q11EdgeS003G007082P00AtanValue.hi))) = q11EdgeS003G007082P00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G007082P00.l.lo = N3.frac (838367657705) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (838367657705 : Int) * 1099511627776 = (838367657705 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G007082P00LogValue.lo) = q11EdgeS003G007082P00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G007082P00.l.hi = N3.frac (419183828853) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (419183828853 : Int) * 549755813888 = (419183828853 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G007082P00LogValue.hi) = q11EdgeS003G007082P00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G007082P00.a.lo = N3.frac (806384106883) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (806384106883 : Int) * 549755813888 = (806384106883 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS003G007082P00AtanValue.lo = q11EdgeS003G007082P00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G007082P00.a.hi = N3.frac (201596026721) (137438953472) := rfl
  have hInt112 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (201596026721 : Int) * 137438953472 = (201596026721 : Int) * 137438953472 := rfl
  have hBridge115 : q11EdgeS003G007082P00AtanValue.hi = q11EdgeS003G007082P00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G007082P00_exact : edge (q11EdgeS003G007082X - pinnedEdge 0) q11EdgeS003G007082Y = q11EdgeS003G007082P00 := by
  rw [q11EdgeS003G007082P00U_exact]
  exact q11EdgeS003G007082P00AtU_exact

end Li2Lean.P0.Q11Data
end
