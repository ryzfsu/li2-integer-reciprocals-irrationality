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
def q11EdgeS003G007082P02U : Rat := ((9500710962964991805541 : Rat) / 5048122173231326045000)
def q11EdgeS003G007082P02LogArgument : Rat := ((91525296245015166458140811265645279158302681 : Rat) / 25483537475869766202967303309095342025000000)
def q11EdgeS003G007082P02AtanArgument : Rat := ((9500710962964991805541 : Rat) / 1123293124350000000000)
theorem q11EdgeS003G007082P02U_exact : q11EdgeS003G007082X - pinnedEdge 2 = q11EdgeS003G007082P02U := by
  have hBridge1 : q11EdgeS003G007082X = N3.frac (12024772049580654828041) (5048122173231326045000) := rfl
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5048122173231326045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5048122173231326045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12024772049580654828041 : Int) * 32 - (16 : Int) * 5048122173231326045000) * (5048122173231326045000 : Int) = (9500710962964991805541 : Int) * 5048122173231326045000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G007082X - pinnedEdge 2) = N3.frac (9500710962964991805541) (5048122173231326045000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G007082P02U = N3.frac (9500710962964991805541) (5048122173231326045000) := rfl
  have hInt9 : (5048122173231326045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5048122173231326045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (9500710962964991805541 : Int) * 5048122173231326045000 = (9500710962964991805541 : Int) * 5048122173231326045000 := rfl
  have hBridge12 : (q11EdgeS003G007082X - pinnedEdge 2) = q11EdgeS003G007082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G007082P02LogArgument_exact : q11EdgeS003G007082P02U ^ 2 + q11EdgeS003G007082Y ^ 2 = q11EdgeS003G007082P02LogArgument := by
  have hBridge1 : q11EdgeS003G007082P02U = N3.frac (9500710962964991805541) (5048122173231326045000) := rfl
  have hInt2 : (5048122173231326045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5048122173231326045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25483537475869766202967303309095342025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (9500710962964991805541 : Int) * (9500710962964991805541 : Int) * (25483537475869766202967303309095342025000000 : Int) = (90263508801803181895218311265645279158302681 : Int) * 5048122173231326045000 * 5048122173231326045000 := rfl
  have hBridge6 : (q11EdgeS003G007082P02U * q11EdgeS003G007082P02U) = N3.frac (90263508801803181895218311265645279158302681) (25483537475869766202967303309095342025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082P02U ^ 2) = (q11EdgeS003G007082P02U * q11EdgeS003G007082P02U) := pow_two q11EdgeS003G007082P02U
  have hBridge8 : (q11EdgeS003G007082P02U ^ 2) = N3.frac (90263508801803181895218311265645279158302681) (25483537475869766202967303309095342025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((90263508801803181895218311265645279158302681 : Int) * 1019341499034790648118692132363813681 + (50471497728479382516900000000000000 : Int) * 25483537475869766202967303309095342025000000) * (25483537475869766202967303309095342025000000 : Int) = (91525296245015166458140811265645279158302681 : Int) * 25483537475869766202967303309095342025000000 * 1019341499034790648118692132363813681 := rfl
  have hBridge21 : ((q11EdgeS003G007082P02U ^ 2) + (q11EdgeS003G007082Y ^ 2)) = N3.frac (91525296245015166458140811265645279158302681) (25483537475869766202967303309095342025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G007082P02LogArgument = N3.frac (91525296245015166458140811265645279158302681) (25483537475869766202967303309095342025000000) := rfl
  have hInt23 : (25483537475869766202967303309095342025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25483537475869766202967303309095342025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (91525296245015166458140811265645279158302681 : Int) * 25483537475869766202967303309095342025000000 = (91525296245015166458140811265645279158302681 : Int) * 25483537475869766202967303309095342025000000 := rfl
  have hBridge26 : ((q11EdgeS003G007082P02U ^ 2) + (q11EdgeS003G007082Y ^ 2)) = q11EdgeS003G007082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G007082P02AtanArgument_exact : q11EdgeS003G007082P02U / q11EdgeS003G007082Y = q11EdgeS003G007082P02AtanArgument := by
  have hBridge1 : q11EdgeS003G007082P02U = N3.frac (9500710962964991805541) (5048122173231326045000) := rfl
  have hBridge2 : q11EdgeS003G007082Y = N3.frac (224658624870000000) (1009624434646265209) := rfl
  have hInt3 : (5048122173231326045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1009624434646265209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1123293124350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (224658624870000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (9500710962964991805541 : Int) * 1009624434646265209 * (1123293124350000000000 : Int) = (9500710962964991805541 : Int) * 5048122173231326045000 * (224658624870000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G007082P02U / q11EdgeS003G007082Y) = N3.frac (9500710962964991805541) (1123293124350000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G007082P02AtanArgument = N3.frac (9500710962964991805541) (1123293124350000000000) := rfl
  have hInt10 : (1123293124350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1123293124350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (9500710962964991805541 : Int) * 1123293124350000000000 = (9500710962964991805541 : Int) * 1123293124350000000000 := rfl
  have hBridge13 : (q11EdgeS003G007082P02U / q11EdgeS003G007082Y) = q11EdgeS003G007082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G007082P02LogK : Int := 2
def q11EdgeS003G007082P02LogDown : Rat := ((987236638087 : Rat) / 1099511627776)
def q11EdgeS003G007082P02LogUp : Rat := ((123404579761 : Rat) / 137438953472)
def q11EdgeS003G007082P02LogY : Rat := ((-112274989689 : Rat) / 2086748265863)
theorem q11EdgeS003G007082P02LogK_exact : logRed q11EdgeS003G007082P02LogArgument = q11EdgeS003G007082P02LogK := by
  have hBridge1 : q11EdgeS003G007082P02LogArgument = N3.frac (91525296245015166458140811265645279158302681) (25483537475869766202967303309095342025000000) := rfl
  have hInt2 : (25483537475869766202967303309095342025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-6662256223036126608913854126225480879992279 : Int) * 91525296245015166458140811265645279158302681 + (23927799468616188764001903274328485833201441 : Int) * 25483537475869766202967303309095342025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G007082P02LogArgument.num = (91525296245015166458140811265645279158302681 : Int) ∧ q11EdgeS003G007082P02LogArgument.den = (25483537475869766202967303309095342025000000 : Nat) := N3.canonical hInt2 (-6662256223036126608913854126225480879992279) (23927799468616188764001903274328485833201441) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 91525296245015166458140811265645279158302681 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (91525296245015166458140811265645279158302681 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 91525296245015166458140811265645279158302681 = 146 := N3.log2 hInt5 hInt6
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
  have hInt21 : (91525296245015166458140811265645279158302681 : Int) * 1 * (101934149903479064811869213236381368100000000 : Int) = (91525296245015166458140811265645279158302681 : Int) * 25483537475869766202967303309095342025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS003G007082P02LogArgument / pow2z (2 : Int)) = N3.frac (91525296245015166458140811265645279158302681) (101934149903479064811869213236381368100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (91525296245015166458140811265645279158302681 : Int) * 3 ≤ (4 : Int) * 101934149903479064811869213236381368100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 133160710878870759873054419148589634925091957 rfl
  have hBridge42 : (q11EdgeS003G007082P02LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (101934149903479064811869213236381368100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 101934149903479064811869213236381368099999999 rfl
  have hInt45 : (2 : Int) * 101934149903479064811869213236381368100000000 ≤ (91525296245015166458140811265645279158302681 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 70707588928087369750684007324173101274908043 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G007082P02LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (146 : Int) - 144 = 2 := rfl
  have he : (Nat.log2 q11EdgeS003G007082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G007082P02LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 91525296245015166458140811265645279158302681 : Int) - (Nat.log2 25483537475869766202967303309095342025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G007082P02LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS003G007082P02LogDown_exact : rdn (q11EdgeS003G007082P02LogArgument / pow2z q11EdgeS003G007082P02LogK) = q11EdgeS003G007082P02LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G007082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G007082P02LogK]
  have hBridge8 : pow2z q11EdgeS003G007082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G007082P02LogArgument = N3.frac (91525296245015166458140811265645279158302681) (25483537475869766202967303309095342025000000) := rfl
  have hInt10 : (25483537475869766202967303309095342025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (101934149903479064811869213236381368100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (91525296245015166458140811265645279158302681 : Int) * 1 * (101934149903479064811869213236381368100000000 : Int) = (91525296245015166458140811265645279158302681 : Int) * 25483537475869766202967303309095342025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G007082P02LogArgument / pow2z q11EdgeS003G007082P02LogK) = N3.frac (91525296245015166458140811265645279158302681) (101934149903479064811869213236381368100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (101934149903479064811869213236381368100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (987236638087 : Int) * 101934149903479064811869213236381368100000000 ≤ (91525296245015166458140811265645279158302681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 70278708341456751483976953905681146914867456 rfl
  have hInt18 : (91525296245015166458140811265645279158302681 : Int) * 1099511627776 < ((987236638087 : Int)+1) * 101934149903479064811869213236381368100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31655441562022313327892259330700221185132543 rfl
  have hBridge19 : (rdn (q11EdgeS003G007082P02LogArgument / pow2z q11EdgeS003G007082P02LogK)) = N3.frac (987236638087) 1099511627776 := root129_rdn_cert (987236638087 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G007082P02LogDown = N3.frac (987236638087) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (987236638087 : Int) * 1099511627776 = (987236638087 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G007082P02LogArgument / pow2z q11EdgeS003G007082P02LogK)) = q11EdgeS003G007082P02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G007082P02LogUp_exact : rup (q11EdgeS003G007082P02LogArgument / pow2z q11EdgeS003G007082P02LogK) = q11EdgeS003G007082P02LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G007082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G007082P02LogK]
  have hBridge8 : pow2z q11EdgeS003G007082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G007082P02LogArgument = N3.frac (91525296245015166458140811265645279158302681) (25483537475869766202967303309095342025000000) := rfl
  have hInt10 : (25483537475869766202967303309095342025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (101934149903479064811869213236381368100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (91525296245015166458140811265645279158302681 : Int) * 1 * (101934149903479064811869213236381368100000000 : Int) = (91525296245015166458140811265645279158302681 : Int) * 25483537475869766202967303309095342025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G007082P02LogArgument / pow2z q11EdgeS003G007082P02LogK) = N3.frac (91525296245015166458140811265645279158302681) (101934149903479064811869213236381368100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (101934149903479064811869213236381368100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((987236638088 : Int)-1) * 101934149903479064811869213236381368100000000 < (91525296245015166458140811265645279158302681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 70278708341456751483976953905681146914867455 rfl
  have hInt18 : (91525296245015166458140811265645279158302681 : Int) * 1099511627776 ≤ (987236638088 : Int) * 101934149903479064811869213236381368100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 31655441562022313327892259330700221185132544 rfl
  have hBridge19 : (rup (q11EdgeS003G007082P02LogArgument / pow2z q11EdgeS003G007082P02LogK)) = N3.frac (987236638088) 1099511627776 := root129_rup_cert (987236638088 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G007082P02LogUp = N3.frac (123404579761) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (987236638088 : Int) * 137438953472 = (123404579761 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G007082P02LogArgument / pow2z q11EdgeS003G007082P02LogK)) = q11EdgeS003G007082P02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G007082P02LogY_exact : logCoordinate q11EdgeS003G007082P02LogDown = q11EdgeS003G007082P02LogY := by
  have hBridge1 : q11EdgeS003G007082P02LogDown = N3.frac (987236638087) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((987236638087 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-112274989689 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G007082P02LogDown - (1 : Rat)) = N3.frac (-112274989689) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((987236638087 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2086748265863 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G007082P02LogDown + (1 : Rat)) = N3.frac (2086748265863) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2086748265863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2086748265863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-112274989689 : Int) * 1099511627776 * (2086748265863 : Int) = (-112274989689 : Int) * 1099511627776 * (2086748265863 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G007082P02LogDown - (1 : Rat)) / (q11EdgeS003G007082P02LogDown + (1 : Rat))) = N3.frac (-112274989689) (2086748265863) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G007082P02LogDown = ((q11EdgeS003G007082P02LogDown - (1 : Rat)) / (q11EdgeS003G007082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G007082P02LogDown = N3.frac (-112274989689) (2086748265863) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G007082P02LogY = N3.frac (-112274989689) (2086748265863) := rfl
  have hInt23 : (2086748265863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2086748265863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-112274989689 : Int) * 2086748265863 = (-112274989689 : Int) * 2086748265863 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G007082P02LogDown = q11EdgeS003G007082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G007082P02LogH0 : Rat := ((603366149089002665181739816865817184005053835306219051142365721940490795205896169747052618272405898690532736320175217755164748 : Rat) / 602783480979480331194872780482731102801011938296403618180141188686302362490972476283683112310969345698846582693936860153066865)
def q11EdgeS003G007082P02LogH1 : Rat := ((138668065213681787309221668166825925475627323612080302467188309646363712423301204677694976738124271969 : Rat) / 415281394619986860178981553957685687855094859168725683125028470431794489041478335696830781444906050755)
def q11EdgeS003G007082P02LogH2 : Rat := ((6371038070650245084878457308853737593460986815331541720455825565093246147168 : Rat) / 31789309679247093157496055727383964223602026523806291309821480293613548264465)
def q11EdgeS003G007082P02LogH3 : Rat := ((209050869035674774592164758809063369062182245335255 : Rat) / 1460060897947730312039368051312365430700845932618797)
def q11EdgeS003G007082P02LogH4 : Rat := ((48013152635691600549332948 : Rat) / 431097314183141535382342131)
def q11EdgeS003G007082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G007082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G007082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G007082P02LogP1 : Rat := ((12605673309665056316721 : Rat) / 4354518325082237731134769)
def q11EdgeS003G007082P02LogP2 : Rat := ((158902999590001974802785820103988503064191841 : Rat) / 18961829843477017039472312354706044554556440683361)
def q11EdgeS003G007082P02LogP3 : Rat := ((2003079300757405280652013037827980465407353710798473717002000073361 : Rat) / 82569635530511930279210534356841465515849419542354003402133715048346878609)
def q11EdgeS003G007082P02LogP4 : Rat := ((25250163278700167772272531009583643762430823214852179226121396198520675904928638450969281 : Rat) / 359550991012975636518598748015312283857224986293268989718639368339216007828119771166087256662256321)
def q11EdgeS003G007082P02LogP5 : Rat := ((318295309306995413687494016992535678764076518830768117696032249992110597485996451297389784539171953974177647601 : Rat) / 1565671379167481379726942286968132734548082956614035371896470619964421720755772665671904187820699599217783331672563273124849)
def q11EdgeS003G007082P02LogP6 : Rat := ((4012326685122775679343138397966243897508297845727663936353638750810925448161051322661132230611019677080741139641664705967449381836321 : Rat) / 6817744711641578174042631988572658114934618218664464912375391621177609074788197714226460723570691936349702209008417412877488463719825541233381774881)
theorem q11EdgeS003G007082P02LogH6_exact : hsum (q11EdgeS003G007082P02LogY ^ 2) 6 0 = q11EdgeS003G007082P02LogH6 := by
  have hBridge1 : q11EdgeS003G007082P02LogY = N3.frac (-112274989689) (2086748265863) := rfl
  have hInt2 : (2086748265863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2086748265863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4354518325082237731134769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-112274989689 : Int) * (-112274989689 : Int) * (4354518325082237731134769 : Int) = (12605673309665056316721 : Int) * 2086748265863 * 2086748265863 := rfl
  have hBridge6 : (q11EdgeS003G007082P02LogY * q11EdgeS003G007082P02LogY) = N3.frac (12605673309665056316721) (4354518325082237731134769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082P02LogY ^ 2) = (q11EdgeS003G007082P02LogY * q11EdgeS003G007082P02LogY) := pow_two q11EdgeS003G007082P02LogY
  have hBridge8 : (q11EdgeS003G007082P02LogY ^ 2) = N3.frac (12605673309665056316721) (4354518325082237731134769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G007082P02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G007082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G007082P02LogH5_exact : hsum (q11EdgeS003G007082P02LogY ^ 2) 5 1 = q11EdgeS003G007082P02LogH5 := by
  have hBridge1 : q11EdgeS003G007082P02LogY = N3.frac (-112274989689) (2086748265863) := rfl
  have hInt2 : (2086748265863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2086748265863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4354518325082237731134769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-112274989689 : Int) * (-112274989689 : Int) * (4354518325082237731134769 : Int) = (12605673309665056316721 : Int) * 2086748265863 * 2086748265863 := rfl
  have hBridge6 : (q11EdgeS003G007082P02LogY * q11EdgeS003G007082P02LogY) = N3.frac (12605673309665056316721) (4354518325082237731134769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082P02LogY ^ 2) = (q11EdgeS003G007082P02LogY * q11EdgeS003G007082P02LogY) := pow_two q11EdgeS003G007082P02LogY
  have hBridge8 : (q11EdgeS003G007082P02LogY ^ 2) = N3.frac (12605673309665056316721) (4354518325082237731134769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G007082P02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G007082P02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4354518325082237731134769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (12605673309665056316721 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4354518325082237731134769 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G007082P02LogY ^ 2) * q11EdgeS003G007082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G007082P02LogY ^ 2) * q11EdgeS003G007082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G007082P02LogY ^ 2) * q11EdgeS003G007082P02LogH6)) = q11EdgeS003G007082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G007082P02LogY ^ 2) 5 0 q11EdgeS003G007082P02LogH6 q11EdgeS003G007082P02LogH5 q11EdgeS003G007082P02LogH6_exact hBridge32
theorem q11EdgeS003G007082P02LogH4_exact : hsum (q11EdgeS003G007082P02LogY ^ 2) 4 2 = q11EdgeS003G007082P02LogH4 := by
  have hBridge1 : q11EdgeS003G007082P02LogY = N3.frac (-112274989689) (2086748265863) := rfl
  have hInt2 : (2086748265863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2086748265863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4354518325082237731134769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-112274989689 : Int) * (-112274989689 : Int) * (4354518325082237731134769 : Int) = (12605673309665056316721 : Int) * 2086748265863 * 2086748265863 := rfl
  have hBridge6 : (q11EdgeS003G007082P02LogY * q11EdgeS003G007082P02LogY) = N3.frac (12605673309665056316721) (4354518325082237731134769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082P02LogY ^ 2) = (q11EdgeS003G007082P02LogY * q11EdgeS003G007082P02LogY) := pow_two q11EdgeS003G007082P02LogY
  have hBridge8 : (q11EdgeS003G007082P02LogY ^ 2) = N3.frac (12605673309665056316721) (4354518325082237731134769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G007082P02LogH4 = N3.frac (48013152635691600549332948) (431097314183141535382342131) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G007082P02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4354518325082237731134769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (47899701575904615042482459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (12605673309665056316721 : Int) * (1 : Int) * (47899701575904615042482459 : Int) = (12605673309665056316721 : Int) * 4354518325082237731134769 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G007082P02LogY ^ 2) * q11EdgeS003G007082P02LogH5) = N3.frac (12605673309665056316721) (47899701575904615042482459) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (47899701575904615042482459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (431097314183141535382342131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 47899701575904615042482459 + (12605673309665056316721 : Int) * 9) * (431097314183141535382342131 : Int) = (48013152635691600549332948 : Int) * 9 * 47899701575904615042482459 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G007082P02LogY ^ 2) * q11EdgeS003G007082P02LogH5)) = N3.frac (48013152635691600549332948) (431097314183141535382342131) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (431097314183141535382342131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (431097314183141535382342131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (48013152635691600549332948 : Int) * 431097314183141535382342131 = (48013152635691600549332948 : Int) * 431097314183141535382342131 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G007082P02LogY ^ 2) * q11EdgeS003G007082P02LogH5)) = q11EdgeS003G007082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G007082P02LogY ^ 2) 4 1 q11EdgeS003G007082P02LogH5 q11EdgeS003G007082P02LogH4 q11EdgeS003G007082P02LogH5_exact hBridge32
theorem q11EdgeS003G007082P02LogH3_exact : hsum (q11EdgeS003G007082P02LogY ^ 2) 3 3 = q11EdgeS003G007082P02LogH3 := by
  have hBridge1 : q11EdgeS003G007082P02LogY = N3.frac (-112274989689) (2086748265863) := rfl
  have hInt2 : (2086748265863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2086748265863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4354518325082237731134769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-112274989689 : Int) * (-112274989689 : Int) * (4354518325082237731134769 : Int) = (12605673309665056316721 : Int) * 2086748265863 * 2086748265863 := rfl
  have hBridge6 : (q11EdgeS003G007082P02LogY * q11EdgeS003G007082P02LogY) = N3.frac (12605673309665056316721) (4354518325082237731134769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082P02LogY ^ 2) = (q11EdgeS003G007082P02LogY * q11EdgeS003G007082P02LogY) := pow_two q11EdgeS003G007082P02LogY
  have hBridge8 : (q11EdgeS003G007082P02LogY ^ 2) = N3.frac (12605673309665056316721) (4354518325082237731134769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G007082P02LogH3 = N3.frac (209050869035674774592164758809063369062182245335255) (1460060897947730312039368051312365430700845932618797) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G007082P02LogH4 = N3.frac (48013152635691600549332948) (431097314183141535382342131) := rfl
  have hInt19 : (4354518325082237731134769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (431097314183141535382342131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (208580128278247187434195435901766490100120847516971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (12605673309665056316721 : Int) * (48013152635691600549332948 : Int) * (208580128278247187434195435901766490100120847516971 : Int) = (67248679632512451138474701042411280294485402612 : Int) * 4354518325082237731134769 * 431097314183141535382342131 := rfl
  have hBridge23 : ((q11EdgeS003G007082P02LogY ^ 2) * q11EdgeS003G007082P02LogH4) = N3.frac (67248679632512451138474701042411280294485402612) (208580128278247187434195435901766490100120847516971) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (208580128278247187434195435901766490100120847516971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1460060897947730312039368051312365430700845932618797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 208580128278247187434195435901766490100120847516971 + (67248679632512451138474701042411280294485402612 : Int) * 7) * (1460060897947730312039368051312365430700845932618797 : Int) = (209050869035674774592164758809063369062182245335255 : Int) * 7 * 208580128278247187434195435901766490100120847516971 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G007082P02LogY ^ 2) * q11EdgeS003G007082P02LogH4)) = N3.frac (209050869035674774592164758809063369062182245335255) (1460060897947730312039368051312365430700845932618797) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1460060897947730312039368051312365430700845932618797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1460060897947730312039368051312365430700845932618797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (209050869035674774592164758809063369062182245335255 : Int) * 1460060897947730312039368051312365430700845932618797 = (209050869035674774592164758809063369062182245335255 : Int) * 1460060897947730312039368051312365430700845932618797 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G007082P02LogY ^ 2) * q11EdgeS003G007082P02LogH4)) = q11EdgeS003G007082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G007082P02LogY ^ 2) 3 2 q11EdgeS003G007082P02LogH4 q11EdgeS003G007082P02LogH3 q11EdgeS003G007082P02LogH4_exact hBridge32
theorem q11EdgeS003G007082P02LogH2_exact : hsum (q11EdgeS003G007082P02LogY ^ 2) 2 4 = q11EdgeS003G007082P02LogH2 := by
  have hBridge1 : q11EdgeS003G007082P02LogY = N3.frac (-112274989689) (2086748265863) := rfl
  have hInt2 : (2086748265863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2086748265863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4354518325082237731134769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-112274989689 : Int) * (-112274989689 : Int) * (4354518325082237731134769 : Int) = (12605673309665056316721 : Int) * 2086748265863 * 2086748265863 := rfl
  have hBridge6 : (q11EdgeS003G007082P02LogY * q11EdgeS003G007082P02LogY) = N3.frac (12605673309665056316721) (4354518325082237731134769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082P02LogY ^ 2) = (q11EdgeS003G007082P02LogY * q11EdgeS003G007082P02LogY) := pow_two q11EdgeS003G007082P02LogY
  have hBridge8 : (q11EdgeS003G007082P02LogY ^ 2) = N3.frac (12605673309665056316721) (4354518325082237731134769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G007082P02LogH2 = N3.frac (6371038070650245084878457308853737593460986815331541720455825565093246147168) (31789309679247093157496055727383964223602026523806291309821480293613548264465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G007082P02LogH3 = N3.frac (209050869035674774592164758809063369062182245335255) (1460060897947730312039368051312365430700845932618797) := rfl
  have hInt19 : (4354518325082237731134769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1460060897947730312039368051312365430700845932618797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6357861935849418631499211145476792844720405304761258261964296058722709652893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (12605673309665056316721 : Int) * (209050869035674774592164758809063369062182245335255 : Int) * (6357861935849418631499211145476792844720405304761258261964296058722709652893 : Int) = (2635226960165290675849232675388949748116302114056691698305901274107298855 : Int) * 4354518325082237731134769 * 1460060897947730312039368051312365430700845932618797 := rfl
  have hBridge23 : ((q11EdgeS003G007082P02LogY ^ 2) * q11EdgeS003G007082P02LogH3) = N3.frac (2635226960165290675849232675388949748116302114056691698305901274107298855) (6357861935849418631499211145476792844720405304761258261964296058722709652893) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6357861935849418631499211145476792844720405304761258261964296058722709652893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (31789309679247093157496055727383964223602026523806291309821480293613548264465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6357861935849418631499211145476792844720405304761258261964296058722709652893 + (2635226960165290675849232675388949748116302114056691698305901274107298855 : Int) * 5) * (31789309679247093157496055727383964223602026523806291309821480293613548264465 : Int) = (6371038070650245084878457308853737593460986815331541720455825565093246147168 : Int) * 5 * 6357861935849418631499211145476792844720405304761258261964296058722709652893 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G007082P02LogY ^ 2) * q11EdgeS003G007082P02LogH3)) = N3.frac (6371038070650245084878457308853737593460986815331541720455825565093246147168) (31789309679247093157496055727383964223602026523806291309821480293613548264465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (31789309679247093157496055727383964223602026523806291309821480293613548264465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (31789309679247093157496055727383964223602026523806291309821480293613548264465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6371038070650245084878457308853737593460986815331541720455825565093246147168 : Int) * 31789309679247093157496055727383964223602026523806291309821480293613548264465 = (6371038070650245084878457308853737593460986815331541720455825565093246147168 : Int) * 31789309679247093157496055727383964223602026523806291309821480293613548264465 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G007082P02LogY ^ 2) * q11EdgeS003G007082P02LogH3)) = q11EdgeS003G007082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G007082P02LogY ^ 2) 2 3 q11EdgeS003G007082P02LogH3 q11EdgeS003G007082P02LogH2 q11EdgeS003G007082P02LogH3_exact hBridge32
theorem q11EdgeS003G007082P02LogH1_exact : hsum (q11EdgeS003G007082P02LogY ^ 2) 1 5 = q11EdgeS003G007082P02LogH1 := by
  have hBridge1 : q11EdgeS003G007082P02LogY = N3.frac (-112274989689) (2086748265863) := rfl
  have hInt2 : (2086748265863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2086748265863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4354518325082237731134769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-112274989689 : Int) * (-112274989689 : Int) * (4354518325082237731134769 : Int) = (12605673309665056316721 : Int) * 2086748265863 * 2086748265863 := rfl
  have hBridge6 : (q11EdgeS003G007082P02LogY * q11EdgeS003G007082P02LogY) = N3.frac (12605673309665056316721) (4354518325082237731134769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082P02LogY ^ 2) = (q11EdgeS003G007082P02LogY * q11EdgeS003G007082P02LogY) := pow_two q11EdgeS003G007082P02LogY
  have hBridge8 : (q11EdgeS003G007082P02LogY ^ 2) = N3.frac (12605673309665056316721) (4354518325082237731134769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G007082P02LogH1 = N3.frac (138668065213681787309221668166825925475627323612080302467188309646363712423301204677694976738124271969) (415281394619986860178981553957685687855094859168725683125028470431794489041478335696830781444906050755) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G007082P02LogH2 = N3.frac (6371038070650245084878457308853737593460986815331541720455825565093246147168) (31789309679247093157496055727383964223602026523806291309821480293613548264465) := rfl
  have hInt19 : (4354518325082237731134769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (31789309679247093157496055727383964223602026523806291309821480293613548264465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (138427131539995620059660517985895229285031619722908561041676156810598163013826111898943593814968683585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (12605673309665056316721 : Int) * (6371038070650245084878457308853737593460986815331541720455825565093246147168 : Int) * (138427131539995620059660517985895229285031619722908561041676156810598163013826111898943593814968683585 : Int) = (80311224562055749853716726976898730198567963057247141837384278588516469825030926250460974385196128 : Int) * 4354518325082237731134769 * 31789309679247093157496055727383964223602026523806291309821480293613548264465 := rfl
  have hBridge23 : ((q11EdgeS003G007082P02LogY ^ 2) * q11EdgeS003G007082P02LogH2) = N3.frac (80311224562055749853716726976898730198567963057247141837384278588516469825030926250460974385196128) (138427131539995620059660517985895229285031619722908561041676156810598163013826111898943593814968683585) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (138427131539995620059660517985895229285031619722908561041676156810598163013826111898943593814968683585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (415281394619986860178981553957685687855094859168725683125028470431794489041478335696830781444906050755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 138427131539995620059660517985895229285031619722908561041676156810598163013826111898943593814968683585 + (80311224562055749853716726976898730198567963057247141837384278588516469825030926250460974385196128 : Int) * 3) * (415281394619986860178981553957685687855094859168725683125028470431794489041478335696830781444906050755 : Int) = (138668065213681787309221668166825925475627323612080302467188309646363712423301204677694976738124271969 : Int) * 3 * 138427131539995620059660517985895229285031619722908561041676156810598163013826111898943593814968683585 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G007082P02LogY ^ 2) * q11EdgeS003G007082P02LogH2)) = N3.frac (138668065213681787309221668166825925475627323612080302467188309646363712423301204677694976738124271969) (415281394619986860178981553957685687855094859168725683125028470431794489041478335696830781444906050755) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (415281394619986860178981553957685687855094859168725683125028470431794489041478335696830781444906050755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (415281394619986860178981553957685687855094859168725683125028470431794489041478335696830781444906050755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (138668065213681787309221668166825925475627323612080302467188309646363712423301204677694976738124271969 : Int) * 415281394619986860178981553957685687855094859168725683125028470431794489041478335696830781444906050755 = (138668065213681787309221668166825925475627323612080302467188309646363712423301204677694976738124271969 : Int) * 415281394619986860178981553957685687855094859168725683125028470431794489041478335696830781444906050755 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G007082P02LogY ^ 2) * q11EdgeS003G007082P02LogH2)) = q11EdgeS003G007082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G007082P02LogY ^ 2) 1 4 q11EdgeS003G007082P02LogH2 q11EdgeS003G007082P02LogH1 q11EdgeS003G007082P02LogH2_exact hBridge32
theorem q11EdgeS003G007082P02LogH0_exact : hsum (q11EdgeS003G007082P02LogY ^ 2) 0 6 = q11EdgeS003G007082P02LogH0 := by
  have hBridge1 : q11EdgeS003G007082P02LogY = N3.frac (-112274989689) (2086748265863) := rfl
  have hInt2 : (2086748265863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2086748265863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4354518325082237731134769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-112274989689 : Int) * (-112274989689 : Int) * (4354518325082237731134769 : Int) = (12605673309665056316721 : Int) * 2086748265863 * 2086748265863 := rfl
  have hBridge6 : (q11EdgeS003G007082P02LogY * q11EdgeS003G007082P02LogY) = N3.frac (12605673309665056316721) (4354518325082237731134769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082P02LogY ^ 2) = (q11EdgeS003G007082P02LogY * q11EdgeS003G007082P02LogY) := pow_two q11EdgeS003G007082P02LogY
  have hBridge8 : (q11EdgeS003G007082P02LogY ^ 2) = N3.frac (12605673309665056316721) (4354518325082237731134769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G007082P02LogH0 = N3.frac (603366149089002665181739816865817184005053835306219051142365721940490795205896169747052618272405898690532736320175217755164748) (602783480979480331194872780482731102801011938296403618180141188686302362490972476283683112310969345698846582693936860153066865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G007082P02LogH1 = N3.frac (138668065213681787309221668166825925475627323612080302467188309646363712423301204677694976738124271969) (415281394619986860178981553957685687855094859168725683125028470431794489041478335696830781444906050755) := rfl
  have hInt19 : (4354518325082237731134769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (415281394619986860178981553957685687855094859168725683125028470431794489041478335696830781444906050755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (602783480979480331194872780482731102801011938296403618180141188686302362490972476283683112310969345698846582693936860153066865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (12605673309665056316721 : Int) * (138668065213681787309221668166825925475627323612080302467188309646363712423301204677694976738124271969 : Int) * (602783480979480331194872780482731102801011938296403618180141188686302362490972476283683112310969345698846582693936860153066865 : Int) = (582668109522333986867036383086081204041897009815432962224533254188432714923693463369505961436552991686153626238357602097883 : Int) * 4354518325082237731134769 * 415281394619986860178981553957685687855094859168725683125028470431794489041478335696830781444906050755 := rfl
  have hBridge23 : ((q11EdgeS003G007082P02LogY ^ 2) * q11EdgeS003G007082P02LogH1) = N3.frac (582668109522333986867036383086081204041897009815432962224533254188432714923693463369505961436552991686153626238357602097883) (602783480979480331194872780482731102801011938296403618180141188686302362490972476283683112310969345698846582693936860153066865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (602783480979480331194872780482731102801011938296403618180141188686302362490972476283683112310969345698846582693936860153066865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (602783480979480331194872780482731102801011938296403618180141188686302362490972476283683112310969345698846582693936860153066865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 602783480979480331194872780482731102801011938296403618180141188686302362490972476283683112310969345698846582693936860153066865 + (582668109522333986867036383086081204041897009815432962224533254188432714923693463369505961436552991686153626238357602097883 : Int) * 1) * (602783480979480331194872780482731102801011938296403618180141188686302362490972476283683112310969345698846582693936860153066865 : Int) = (603366149089002665181739816865817184005053835306219051142365721940490795205896169747052618272405898690532736320175217755164748 : Int) * 1 * 602783480979480331194872780482731102801011938296403618180141188686302362490972476283683112310969345698846582693936860153066865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G007082P02LogY ^ 2) * q11EdgeS003G007082P02LogH1)) = N3.frac (603366149089002665181739816865817184005053835306219051142365721940490795205896169747052618272405898690532736320175217755164748) (602783480979480331194872780482731102801011938296403618180141188686302362490972476283683112310969345698846582693936860153066865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (602783480979480331194872780482731102801011938296403618180141188686302362490972476283683112310969345698846582693936860153066865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (602783480979480331194872780482731102801011938296403618180141188686302362490972476283683112310969345698846582693936860153066865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (603366149089002665181739816865817184005053835306219051142365721940490795205896169747052618272405898690532736320175217755164748 : Int) * 602783480979480331194872780482731102801011938296403618180141188686302362490972476283683112310969345698846582693936860153066865 = (603366149089002665181739816865817184005053835306219051142365721940490795205896169747052618272405898690532736320175217755164748 : Int) * 602783480979480331194872780482731102801011938296403618180141188686302362490972476283683112310969345698846582693936860153066865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G007082P02LogY ^ 2) * q11EdgeS003G007082P02LogH1)) = q11EdgeS003G007082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G007082P02LogY ^ 2) 0 5 q11EdgeS003G007082P02LogH1 q11EdgeS003G007082P02LogH0 q11EdgeS003G007082P02LogH1_exact hBridge32
theorem q11EdgeS003G007082P02LogP0_exact : (q11EdgeS003G007082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G007082P02LogP0 := by
  have hBridge1 : q11EdgeS003G007082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G007082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G007082P02LogP1_exact : (q11EdgeS003G007082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G007082P02LogP1 := by
  have hBridge1 : q11EdgeS003G007082P02LogP1 = N3.frac (12605673309665056316721) (4354518325082237731134769) := rfl
  have hBridge2 : q11EdgeS003G007082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G007082P02LogY = N3.frac (-112274989689) (2086748265863) := rfl
  have hInt4 : (2086748265863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2086748265863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4354518325082237731134769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-112274989689 : Int) * (-112274989689 : Int) * (4354518325082237731134769 : Int) = (12605673309665056316721 : Int) * 2086748265863 * 2086748265863 := rfl
  have hBridge8 : (q11EdgeS003G007082P02LogY * q11EdgeS003G007082P02LogY) = N3.frac (12605673309665056316721) (4354518325082237731134769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G007082P02LogY ^ 2) = (q11EdgeS003G007082P02LogY * q11EdgeS003G007082P02LogY) := pow_two q11EdgeS003G007082P02LogY
  have hBridge10 : (q11EdgeS003G007082P02LogY ^ 2) = N3.frac (12605673309665056316721) (4354518325082237731134769) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4354518325082237731134769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4354518325082237731134769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (12605673309665056316721 : Int) * (4354518325082237731134769 : Int) = (12605673309665056316721 : Int) * 1 * 4354518325082237731134769 := rfl
  have hBridge15 : (q11EdgeS003G007082P02LogP0 * (q11EdgeS003G007082P02LogY ^ 2)) = N3.frac (12605673309665056316721) (4354518325082237731134769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4354518325082237731134769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4354518325082237731134769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (12605673309665056316721 : Int) * 4354518325082237731134769 = (12605673309665056316721 : Int) * 4354518325082237731134769 := rfl
  have hBridge19 : (q11EdgeS003G007082P02LogP0 * (q11EdgeS003G007082P02LogY ^ 2)) = q11EdgeS003G007082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G007082P02LogY ^ 2) 0 q11EdgeS003G007082P02LogP0 q11EdgeS003G007082P02LogP1 q11EdgeS003G007082P02LogP0_exact hBridge19
theorem q11EdgeS003G007082P02LogP2_exact : (q11EdgeS003G007082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G007082P02LogP2 := by
  have hBridge1 : q11EdgeS003G007082P02LogP2 = N3.frac (158902999590001974802785820103988503064191841) (18961829843477017039472312354706044554556440683361) := rfl
  have hBridge2 : q11EdgeS003G007082P02LogP1 = N3.frac (12605673309665056316721) (4354518325082237731134769) := rfl
  have hBridge3 : q11EdgeS003G007082P02LogY = N3.frac (-112274989689) (2086748265863) := rfl
  have hInt4 : (2086748265863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2086748265863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4354518325082237731134769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-112274989689 : Int) * (-112274989689 : Int) * (4354518325082237731134769 : Int) = (12605673309665056316721 : Int) * 2086748265863 * 2086748265863 := rfl
  have hBridge8 : (q11EdgeS003G007082P02LogY * q11EdgeS003G007082P02LogY) = N3.frac (12605673309665056316721) (4354518325082237731134769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G007082P02LogY ^ 2) = (q11EdgeS003G007082P02LogY * q11EdgeS003G007082P02LogY) := pow_two q11EdgeS003G007082P02LogY
  have hBridge10 : (q11EdgeS003G007082P02LogY ^ 2) = N3.frac (12605673309665056316721) (4354518325082237731134769) := hBridge9.trans hBridge8
  have hInt11 : (4354518325082237731134769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4354518325082237731134769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (18961829843477017039472312354706044554556440683361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12605673309665056316721 : Int) * (12605673309665056316721 : Int) * (18961829843477017039472312354706044554556440683361 : Int) = (158902999590001974802785820103988503064191841 : Int) * 4354518325082237731134769 * 4354518325082237731134769 := rfl
  have hBridge15 : (q11EdgeS003G007082P02LogP1 * (q11EdgeS003G007082P02LogY ^ 2)) = N3.frac (158902999590001974802785820103988503064191841) (18961829843477017039472312354706044554556440683361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (18961829843477017039472312354706044554556440683361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (18961829843477017039472312354706044554556440683361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (158902999590001974802785820103988503064191841 : Int) * 18961829843477017039472312354706044554556440683361 = (158902999590001974802785820103988503064191841 : Int) * 18961829843477017039472312354706044554556440683361 := rfl
  have hBridge19 : (q11EdgeS003G007082P02LogP1 * (q11EdgeS003G007082P02LogY ^ 2)) = q11EdgeS003G007082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G007082P02LogY ^ 2) 1 q11EdgeS003G007082P02LogP1 q11EdgeS003G007082P02LogP2 q11EdgeS003G007082P02LogP1_exact hBridge19
theorem q11EdgeS003G007082P02LogP3_exact : (q11EdgeS003G007082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G007082P02LogP3 := by
  have hBridge1 : q11EdgeS003G007082P02LogP3 = N3.frac (2003079300757405280652013037827980465407353710798473717002000073361) (82569635530511930279210534356841465515849419542354003402133715048346878609) := rfl
  have hBridge2 : q11EdgeS003G007082P02LogP2 = N3.frac (158902999590001974802785820103988503064191841) (18961829843477017039472312354706044554556440683361) := rfl
  have hBridge3 : q11EdgeS003G007082P02LogY = N3.frac (-112274989689) (2086748265863) := rfl
  have hInt4 : (2086748265863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2086748265863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4354518325082237731134769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-112274989689 : Int) * (-112274989689 : Int) * (4354518325082237731134769 : Int) = (12605673309665056316721 : Int) * 2086748265863 * 2086748265863 := rfl
  have hBridge8 : (q11EdgeS003G007082P02LogY * q11EdgeS003G007082P02LogY) = N3.frac (12605673309665056316721) (4354518325082237731134769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G007082P02LogY ^ 2) = (q11EdgeS003G007082P02LogY * q11EdgeS003G007082P02LogY) := pow_two q11EdgeS003G007082P02LogY
  have hBridge10 : (q11EdgeS003G007082P02LogY ^ 2) = N3.frac (12605673309665056316721) (4354518325082237731134769) := hBridge9.trans hBridge8
  have hInt11 : (18961829843477017039472312354706044554556440683361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4354518325082237731134769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (82569635530511930279210534356841465515849419542354003402133715048346878609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (158902999590001974802785820103988503064191841 : Int) * (12605673309665056316721 : Int) * (82569635530511930279210534356841465515849419542354003402133715048346878609 : Int) = (2003079300757405280652013037827980465407353710798473717002000073361 : Int) * 18961829843477017039472312354706044554556440683361 * 4354518325082237731134769 := rfl
  have hBridge15 : (q11EdgeS003G007082P02LogP2 * (q11EdgeS003G007082P02LogY ^ 2)) = N3.frac (2003079300757405280652013037827980465407353710798473717002000073361) (82569635530511930279210534356841465515849419542354003402133715048346878609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (82569635530511930279210534356841465515849419542354003402133715048346878609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (82569635530511930279210534356841465515849419542354003402133715048346878609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2003079300757405280652013037827980465407353710798473717002000073361 : Int) * 82569635530511930279210534356841465515849419542354003402133715048346878609 = (2003079300757405280652013037827980465407353710798473717002000073361 : Int) * 82569635530511930279210534356841465515849419542354003402133715048346878609 := rfl
  have hBridge19 : (q11EdgeS003G007082P02LogP2 * (q11EdgeS003G007082P02LogY ^ 2)) = q11EdgeS003G007082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G007082P02LogY ^ 2) 2 q11EdgeS003G007082P02LogP2 q11EdgeS003G007082P02LogP3 q11EdgeS003G007082P02LogP2_exact hBridge19
theorem q11EdgeS003G007082P02LogP4_exact : (q11EdgeS003G007082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G007082P02LogP4 := by
  have hBridge1 : q11EdgeS003G007082P02LogP4 = N3.frac (25250163278700167772272531009583643762430823214852179226121396198520675904928638450969281) (359550991012975636518598748015312283857224986293268989718639368339216007828119771166087256662256321) := rfl
  have hBridge2 : q11EdgeS003G007082P02LogP3 = N3.frac (2003079300757405280652013037827980465407353710798473717002000073361) (82569635530511930279210534356841465515849419542354003402133715048346878609) := rfl
  have hBridge3 : q11EdgeS003G007082P02LogY = N3.frac (-112274989689) (2086748265863) := rfl
  have hInt4 : (2086748265863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2086748265863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4354518325082237731134769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-112274989689 : Int) * (-112274989689 : Int) * (4354518325082237731134769 : Int) = (12605673309665056316721 : Int) * 2086748265863 * 2086748265863 := rfl
  have hBridge8 : (q11EdgeS003G007082P02LogY * q11EdgeS003G007082P02LogY) = N3.frac (12605673309665056316721) (4354518325082237731134769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G007082P02LogY ^ 2) = (q11EdgeS003G007082P02LogY * q11EdgeS003G007082P02LogY) := pow_two q11EdgeS003G007082P02LogY
  have hBridge10 : (q11EdgeS003G007082P02LogY ^ 2) = N3.frac (12605673309665056316721) (4354518325082237731134769) := hBridge9.trans hBridge8
  have hInt11 : (82569635530511930279210534356841465515849419542354003402133715048346878609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4354518325082237731134769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (359550991012975636518598748015312283857224986293268989718639368339216007828119771166087256662256321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2003079300757405280652013037827980465407353710798473717002000073361 : Int) * (12605673309665056316721 : Int) * (359550991012975636518598748015312283857224986293268989718639368339216007828119771166087256662256321 : Int) = (25250163278700167772272531009583643762430823214852179226121396198520675904928638450969281 : Int) * 82569635530511930279210534356841465515849419542354003402133715048346878609 * 4354518325082237731134769 := rfl
  have hBridge15 : (q11EdgeS003G007082P02LogP3 * (q11EdgeS003G007082P02LogY ^ 2)) = N3.frac (25250163278700167772272531009583643762430823214852179226121396198520675904928638450969281) (359550991012975636518598748015312283857224986293268989718639368339216007828119771166087256662256321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (359550991012975636518598748015312283857224986293268989718639368339216007828119771166087256662256321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (359550991012975636518598748015312283857224986293268989718639368339216007828119771166087256662256321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (25250163278700167772272531009583643762430823214852179226121396198520675904928638450969281 : Int) * 359550991012975636518598748015312283857224986293268989718639368339216007828119771166087256662256321 = (25250163278700167772272531009583643762430823214852179226121396198520675904928638450969281 : Int) * 359550991012975636518598748015312283857224986293268989718639368339216007828119771166087256662256321 := rfl
  have hBridge19 : (q11EdgeS003G007082P02LogP3 * (q11EdgeS003G007082P02LogY ^ 2)) = q11EdgeS003G007082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G007082P02LogY ^ 2) 3 q11EdgeS003G007082P02LogP3 q11EdgeS003G007082P02LogP4 q11EdgeS003G007082P02LogP3_exact hBridge19
theorem q11EdgeS003G007082P02LogP5_exact : (q11EdgeS003G007082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G007082P02LogP5 := by
  have hBridge1 : q11EdgeS003G007082P02LogP5 = N3.frac (318295309306995413687494016992535678764076518830768117696032249992110597485996451297389784539171953974177647601) (1565671379167481379726942286968132734548082956614035371896470619964421720755772665671904187820699599217783331672563273124849) := rfl
  have hBridge2 : q11EdgeS003G007082P02LogP4 = N3.frac (25250163278700167772272531009583643762430823214852179226121396198520675904928638450969281) (359550991012975636518598748015312283857224986293268989718639368339216007828119771166087256662256321) := rfl
  have hBridge3 : q11EdgeS003G007082P02LogY = N3.frac (-112274989689) (2086748265863) := rfl
  have hInt4 : (2086748265863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2086748265863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4354518325082237731134769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-112274989689 : Int) * (-112274989689 : Int) * (4354518325082237731134769 : Int) = (12605673309665056316721 : Int) * 2086748265863 * 2086748265863 := rfl
  have hBridge8 : (q11EdgeS003G007082P02LogY * q11EdgeS003G007082P02LogY) = N3.frac (12605673309665056316721) (4354518325082237731134769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G007082P02LogY ^ 2) = (q11EdgeS003G007082P02LogY * q11EdgeS003G007082P02LogY) := pow_two q11EdgeS003G007082P02LogY
  have hBridge10 : (q11EdgeS003G007082P02LogY ^ 2) = N3.frac (12605673309665056316721) (4354518325082237731134769) := hBridge9.trans hBridge8
  have hInt11 : (359550991012975636518598748015312283857224986293268989718639368339216007828119771166087256662256321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4354518325082237731134769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1565671379167481379726942286968132734548082956614035371896470619964421720755772665671904187820699599217783331672563273124849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (25250163278700167772272531009583643762430823214852179226121396198520675904928638450969281 : Int) * (12605673309665056316721 : Int) * (1565671379167481379726942286968132734548082956614035371896470619964421720755772665671904187820699599217783331672563273124849 : Int) = (318295309306995413687494016992535678764076518830768117696032249992110597485996451297389784539171953974177647601 : Int) * 359550991012975636518598748015312283857224986293268989718639368339216007828119771166087256662256321 * 4354518325082237731134769 := rfl
  have hBridge15 : (q11EdgeS003G007082P02LogP4 * (q11EdgeS003G007082P02LogY ^ 2)) = N3.frac (318295309306995413687494016992535678764076518830768117696032249992110597485996451297389784539171953974177647601) (1565671379167481379726942286968132734548082956614035371896470619964421720755772665671904187820699599217783331672563273124849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1565671379167481379726942286968132734548082956614035371896470619964421720755772665671904187820699599217783331672563273124849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1565671379167481379726942286968132734548082956614035371896470619964421720755772665671904187820699599217783331672563273124849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (318295309306995413687494016992535678764076518830768117696032249992110597485996451297389784539171953974177647601 : Int) * 1565671379167481379726942286968132734548082956614035371896470619964421720755772665671904187820699599217783331672563273124849 = (318295309306995413687494016992535678764076518830768117696032249992110597485996451297389784539171953974177647601 : Int) * 1565671379167481379726942286968132734548082956614035371896470619964421720755772665671904187820699599217783331672563273124849 := rfl
  have hBridge19 : (q11EdgeS003G007082P02LogP4 * (q11EdgeS003G007082P02LogY ^ 2)) = q11EdgeS003G007082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G007082P02LogY ^ 2) 4 q11EdgeS003G007082P02LogP4 q11EdgeS003G007082P02LogP5 q11EdgeS003G007082P02LogP4_exact hBridge19
theorem q11EdgeS003G007082P02LogP6_exact : (q11EdgeS003G007082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G007082P02LogP6 := by
  have hBridge1 : q11EdgeS003G007082P02LogP6 = N3.frac (4012326685122775679343138397966243897508297845727663936353638750810925448161051322661132230611019677080741139641664705967449381836321) (6817744711641578174042631988572658114934618218664464912375391621177609074788197714226460723570691936349702209008417412877488463719825541233381774881) := rfl
  have hBridge2 : q11EdgeS003G007082P02LogP5 = N3.frac (318295309306995413687494016992535678764076518830768117696032249992110597485996451297389784539171953974177647601) (1565671379167481379726942286968132734548082956614035371896470619964421720755772665671904187820699599217783331672563273124849) := rfl
  have hBridge3 : q11EdgeS003G007082P02LogY = N3.frac (-112274989689) (2086748265863) := rfl
  have hInt4 : (2086748265863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2086748265863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4354518325082237731134769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-112274989689 : Int) * (-112274989689 : Int) * (4354518325082237731134769 : Int) = (12605673309665056316721 : Int) * 2086748265863 * 2086748265863 := rfl
  have hBridge8 : (q11EdgeS003G007082P02LogY * q11EdgeS003G007082P02LogY) = N3.frac (12605673309665056316721) (4354518325082237731134769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G007082P02LogY ^ 2) = (q11EdgeS003G007082P02LogY * q11EdgeS003G007082P02LogY) := pow_two q11EdgeS003G007082P02LogY
  have hBridge10 : (q11EdgeS003G007082P02LogY ^ 2) = N3.frac (12605673309665056316721) (4354518325082237731134769) := hBridge9.trans hBridge8
  have hInt11 : (1565671379167481379726942286968132734548082956614035371896470619964421720755772665671904187820699599217783331672563273124849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4354518325082237731134769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6817744711641578174042631988572658114934618218664464912375391621177609074788197714226460723570691936349702209008417412877488463719825541233381774881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (318295309306995413687494016992535678764076518830768117696032249992110597485996451297389784539171953974177647601 : Int) * (12605673309665056316721 : Int) * (6817744711641578174042631988572658114934618218664464912375391621177609074788197714226460723570691936349702209008417412877488463719825541233381774881 : Int) = (4012326685122775679343138397966243897508297845727663936353638750810925448161051322661132230611019677080741139641664705967449381836321 : Int) * 1565671379167481379726942286968132734548082956614035371896470619964421720755772665671904187820699599217783331672563273124849 * 4354518325082237731134769 := rfl
  have hBridge15 : (q11EdgeS003G007082P02LogP5 * (q11EdgeS003G007082P02LogY ^ 2)) = N3.frac (4012326685122775679343138397966243897508297845727663936353638750810925448161051322661132230611019677080741139641664705967449381836321) (6817744711641578174042631988572658114934618218664464912375391621177609074788197714226460723570691936349702209008417412877488463719825541233381774881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6817744711641578174042631988572658114934618218664464912375391621177609074788197714226460723570691936349702209008417412877488463719825541233381774881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6817744711641578174042631988572658114934618218664464912375391621177609074788197714226460723570691936349702209008417412877488463719825541233381774881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4012326685122775679343138397966243897508297845727663936353638750810925448161051322661132230611019677080741139641664705967449381836321 : Int) * 6817744711641578174042631988572658114934618218664464912375391621177609074788197714226460723570691936349702209008417412877488463719825541233381774881 = (4012326685122775679343138397966243897508297845727663936353638750810925448161051322661132230611019677080741139641664705967449381836321 : Int) * 6817744711641578174042631988572658114934618218664464912375391621177609074788197714226460723570691936349702209008417412877488463719825541233381774881 := rfl
  have hBridge19 : (q11EdgeS003G007082P02LogP5 * (q11EdgeS003G007082P02LogY ^ 2)) = q11EdgeS003G007082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G007082P02LogY ^ 2) 5 q11EdgeS003G007082P02LogP5 q11EdgeS003G007082P02LogP6 q11EdgeS003G007082P02LogP5_exact hBridge19
def q11EdgeS003G007082P02LogPositive : QI := ⟨((1405816591095 : Rat) / 1099511627776), ((1405816591097 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G007082P02LogPositive_exact : logPos q11EdgeS003G007082P02LogArgument q11EdgeS003G007082P02LogK = q11EdgeS003G007082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G007082P02LogArgument q11EdgeS003G007082P02LogK q11EdgeS003G007082P02LogDown q11EdgeS003G007082P02LogUp q11EdgeS003G007082P02LogY q11EdgeS003G007082P02LogH0 q11EdgeS003G007082P02LogP6 q11EdgeS003G007082P02LogPositive
    q11EdgeS003G007082P02LogDown_exact q11EdgeS003G007082P02LogUp_exact q11EdgeS003G007082P02LogY_exact q11EdgeS003G007082P02LogH0_exact q11EdgeS003G007082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G007082P02LogDown = N3.frac (987236638087) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G007082P02LogUp = N3.frac (123404579761) (137438953472) := rfl
  have hBridge6 : q11EdgeS003G007082P02LogY = N3.frac (-112274989689) (2086748265863) := rfl
  have hBridge7 : q11EdgeS003G007082P02LogH0 = N3.frac (603366149089002665181739816865817184005053835306219051142365721940490795205896169747052618272405898690532736320175217755164748) (602783480979480331194872780482731102801011938296403618180141188686302362490972476283683112310969345698846582693936860153066865) := rfl
  have hBridge8 : q11EdgeS003G007082P02LogP6 = N3.frac (4012326685122775679343138397966243897508297845727663936353638750810925448161051322661132230611019677080741139641664705967449381836321) (6817744711641578174042631988572658114934618218664464912375391621177609074788197714226460723570691936349702209008417412877488463719825541233381774881) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (987236638087 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 987236638086 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G007082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2086748265863 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2086748265862 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-112274989689 : Int) * 1 < (0 : Int) * 2086748265863 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 112274989688 rfl
  have hBridge16 : q11EdgeS003G007082P02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G007082P02LogY) = N3.frac (112274989689) (2086748265863) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-112274989689) (2086748265863))
  have hInt18 : (2086748265863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (602783480979480331194872780482731102801011938296403618180141188686302362490972476283683112310969345698846582693936860153066865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1257857383624793225807817677389240200788145244201580608726928405435640930029716831877438629457533948529619864275856369808827425279835929495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-112274989689 : Int) * (603366149089002665181739816865817184005053835306219051142365721940490795205896169747052618272405898690532736320175217755164748 : Int) * (1257857383624793225807817677389240200788145244201580608726928405435640930029716831877438629457533948529619864275856369808827425279835929495 : Int) = (-67742928167659410976573357249690372630726435082895648124584475101935645103341403090354926454674825268702341572264628376134451808196283372 : Int) * 2086748265863 * 602783480979480331194872780482731102801011938296403618180141188686302362490972476283683112310969345698846582693936860153066865 := rfl
  have hBridge22 : (q11EdgeS003G007082P02LogY * q11EdgeS003G007082P02LogH0) = N3.frac (-67742928167659410976573357249690372630726435082895648124584475101935645103341403090354926454674825268702341572264628376134451808196283372) (1257857383624793225807817677389240200788145244201580608726928405435640930029716831877438629457533948529619864275856369808827425279835929495) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1257857383624793225807817677389240200788145244201580608726928405435640930029716831877438629457533948529619864275856369808827425279835929495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1257857383624793225807817677389240200788145244201580608726928405435640930029716831877438629457533948529619864275856369808827425279835929495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-67742928167659410976573357249690372630726435082895648124584475101935645103341403090354926454674825268702341572264628376134451808196283372 : Int) * (1257857383624793225807817677389240200788145244201580608726928405435640930029716831877438629457533948529619864275856369808827425279835929495 : Int) = (-135485856335318821953146714499380745261452870165791296249168950203871290206682806180709852909349650537404683144529256752268903616392566744 : Int) * 1 * 1257857383624793225807817677389240200788145244201580608726928405435640930029716831877438629457533948529619864275856369808827425279835929495 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G007082P02LogY * q11EdgeS003G007082P02LogH0)) = N3.frac (-135485856335318821953146714499380745261452870165791296249168950203871290206682806180709852909349650537404683144529256752268903616392566744) (1257857383624793225807817677389240200788145244201580608726928405435640930029716831877438629457533948529619864275856369808827425279835929495) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2086748265863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (6817744711641578174042631988572658114934618218664464912375391621177609074788197714226460723570691936349702209008417412877488463719825541233381774881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14226916954114702242692012302386285553916189109424038295760158713567875962738803454181247359379221607468738658984775413092151936538133938461654820899955803187303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (112274989689 : Int) * (4012326685122775679343138397966243897508297845727663936353638750810925448161051322661132230611019677080741139641664705967449381836321 : Int) * (14226916954114702242692012302386285553916189109424038295760158713567875962738803454181247359379221607468738658984775413092151936538133938461654820899955803187303 : Int) = (450483937201059189097310833924560012162803313421014381156161943004927495080829741263178433232917804414016321073746014017290596115302364160694169 : Int) * 2086748265863 * 6817744711641578174042631988572658114934618218664464912375391621177609074788197714226460723570691936349702209008417412877488463719825541233381774881 := rfl
  have hBridge32 : ((-q11EdgeS003G007082P02LogY) * q11EdgeS003G007082P02LogP6) = N3.frac (450483937201059189097310833924560012162803313421014381156161943004927495080829741263178433232917804414016321073746014017290596115302364160694169) (14226916954114702242692012302386285553916189109424038295760158713567875962738803454181247359379221607468738658984775413092151936538133938461654820899955803187303) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2086748265863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2086748265863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4354518325082237731134769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-112274989689 : Int) * (-112274989689 : Int) * (4354518325082237731134769 : Int) = (12605673309665056316721 : Int) * 2086748265863 * 2086748265863 := rfl
  have hBridge37 : (q11EdgeS003G007082P02LogY * q11EdgeS003G007082P02LogY) = N3.frac (12605673309665056316721) (4354518325082237731134769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G007082P02LogY ^ 2) = (q11EdgeS003G007082P02LogY * q11EdgeS003G007082P02LogY) := pow_two q11EdgeS003G007082P02LogY
  have hBridge39 : (q11EdgeS003G007082P02LogY ^ 2) = N3.frac (12605673309665056316721) (4354518325082237731134769) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4354518325082237731134769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4354518325082237731134769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4354518325082237731134769 - (12605673309665056316721 : Int) * 1) * (4354518325082237731134769 : Int) = (4341912651772572674818048 : Int) * 1 * 4354518325082237731134769 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G007082P02LogY ^ 2)) = N3.frac (4341912651772572674818048) (4354518325082237731134769) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (14226916954114702242692012302386285553916189109424038295760158713567875962738803454181247359379221607468738658984775413092151936538133938461654820899955803187303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4354518325082237731134769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (14185732176846847241040782598121311794780613721372557625494208349536602462834412713514315040293711468824198506316953881053912076084548732054634392653368420990976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4341912651772572674818048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (450483937201059189097310833924560012162803313421014381156161943004927495080829741263178433232917804414016321073746014017290596115302364160694169 : Int) * 4354518325082237731134769 * (14185732176846847241040782598121311794780613721372557625494208349536602462834412713514315040293711468824198506316953881053912076084548732054634392653368420990976 : Int) = (450483937201059189097310833924560012162803313421014381156161943004927495080829741263178433232917804414016321073746014017290596115302364160694169 : Int) * 14226916954114702242692012302386285553916189109424038295760158713567875962738803454181247359379221607468738658984775413092151936538133938461654820899955803187303 * (4341912651772572674818048 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G007082P02LogY) * q11EdgeS003G007082P02LogP6) / ((1 : Rat) - (q11EdgeS003G007082P02LogY ^ 2))) = N3.frac (450483937201059189097310833924560012162803313421014381156161943004927495080829741263178433232917804414016321073746014017290596115302364160694169) (14185732176846847241040782598121311794780613721372557625494208349536602462834412713514315040293711468824198506316953881053912076084548732054634392653368420990976) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (14185732176846847241040782598121311794780613721372557625494208349536602462834412713514315040293711468824198506316953881053912076084548732054634392653368420990976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (7092866088423423620520391299060655897390306860686278812747104174768301231417206356757157520146855734412099253158476940526956038042274366027317196326684210495488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (450483937201059189097310833924560012162803313421014381156161943004927495080829741263178433232917804414016321073746014017290596115302364160694169 : Int) * (7092866088423423620520391299060655897390306860686278812747104174768301231417206356757157520146855734412099253158476940526956038042274366027317196326684210495488 : Int) = (450483937201059189097310833924560012162803313421014381156161943004927495080829741263178433232917804414016321073746014017290596115302364160694169 : Int) * 1 * 14185732176846847241040782598121311794780613721372557625494208349536602462834412713514315040293711468824198506316953881053912076084548732054634392653368420990976 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G007082P02LogY) * q11EdgeS003G007082P02LogP6) / ((1 : Rat) - (q11EdgeS003G007082P02LogY ^ 2)))) = N3.frac (450483937201059189097310833924560012162803313421014381156161943004927495080829741263178433232917804414016321073746014017290596115302364160694169) (7092866088423423620520391299060655897390306860686278812747104174768301231417206356757157520146855734412099253158476940526956038042274366027317196326684210495488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS003G007082P02LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS003G007082P02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G007082P02LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G007082P02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((123404579761 : Int) * 1099511627776 - (987236638087 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS003G007082P02LogUp - q11EdgeS003G007082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (987236638087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (987236638087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (987236638087 : Int) = (1 : Int) * 1099511627776 * (987236638087 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G007082P02LogUp - q11EdgeS003G007082P02LogDown) / q11EdgeS003G007082P02LogDown) = N3.frac (1) (987236638087) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (1257857383624793225807817677389240200788145244201580608726928405435640930029716831877438629457533948529619864275856369808827425279835929495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (7092866088423423620520391299060655897390306860686278812747104174768301231417206356757157520146855734412099253158476940526956038042274366027317196326684210495488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (390107634863288299128621521448336074356466877337745334701090729612256567727946349621643663608077065392665458923716231728982582092325090131502445797967631577251840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-135485856335318821953146714499380745261452870165791296249168950203871290206682806180709852909349650537404683144529256752268903616392566744 : Int) * 7092866088423423620520391299060655897390306860686278812747104174768301231417206356757157520146855734412099253158476940526956038042274366027317196326684210495488 - (450483937201059189097310833924560012162803313421014381156161943004927495080829741263178433232917804414016321073746014017290596115302364160694169 : Int) * 1257857383624793225807817677389240200788145244201580608726928405435640930029716831877438629457533948529619864275856369808827425279835929495) * (390107634863288299128621521448336074356466877337745334701090729612256567727946349621643663608077065392665458923716231728982582092325090131502445797967631577251840 : Int) = (-42019125268468736318457637891556381860148682766990139635507717850727367058543031706968554585586169357787157476287384008913233924835295835967088193967047402164703 : Int) * 1257857383624793225807817677389240200788145244201580608726928405435640930029716831877438629457533948529619864275856369808827425279835929495 * 7092866088423423620520391299060655897390306860686278812747104174768301231417206356757157520146855734412099253158476940526956038042274366027317196326684210495488 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G007082P02LogY * q11EdgeS003G007082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G007082P02LogY) * q11EdgeS003G007082P02LogP6) / ((1 : Rat) - (q11EdgeS003G007082P02LogY ^ 2))))) = N3.frac (-42019125268468736318457637891556381860148682766990139635507717850727367058543031706968554585586169357787157476287384008913233924835295835967088193967047402164703) (390107634863288299128621521448336074356466877337745334701090729612256567727946349621643663608077065392665458923716231728982582092325090131502445797967631577251840) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G007082P02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (390107634863288299128621521448336074356466877337745334701090729612256567727946349621643663608077065392665458923716231728982582092325090131502445797967631577251840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (37203563200310544884550239701112372813841521962904485197171280823922783634943613969959608422095972575441881077167151615999468049271115315580601291462672384000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-42019125268468736318457637891556381860148682766990139635507717850727367058543031706968554585586169357787157476287384008913233924835295835967088193967047402164703 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 390107634863288299128621521448336074356466877337745334701090729612256567727946349621643663608077065392665458923716231728982582092325090131502445797967631577251840) * (37203563200310544884550239701112372813841521962904485197171280823922783634943613969959608422095972575441881077167151615999468049271115315580601291462672384000000000000000000000 : Int) = (47567833821518429225583967033976956178751913936978145842410835243580803990928419462216840842987266639680910453779879024147562648579866936913257832644870775109094711129406220881 : Int) * 390107634863288299128621521448336074356466877337745334701090729612256567727946349621643663608077065392665458923716231728982582092325090131502445797967631577251840 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G007082P02LogY * q11EdgeS003G007082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G007082P02LogY) * q11EdgeS003G007082P02LogP6) / ((1 : Rat) - (q11EdgeS003G007082P02LogY ^ 2))))) + ((q11EdgeS003G007082P02LogK : Rat) * L2.lo)) = N3.frac (47567833821518429225583967033976956178751913936978145842410835243580803990928419462216840842987266639680910453779879024147562648579866936913257832644870775109094711129406220881) (37203563200310544884550239701112372813841521962904485197171280823922783634943613969959608422095972575441881077167151615999468049271115315580601291462672384000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (1257857383624793225807817677389240200788145244201580608726928405435640930029716831877438629457533948529619864275856369808827425279835929495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7092866088423423620520391299060655897390306860686278812747104174768301231417206356757157520146855734412099253158476940526956038042274366027317196326684210495488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (55729662123326899875517360206905153479495268191106476385870104230322366818278049945949094801153866484666494131959461675568940298903584304500349399709661653893120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-135485856335318821953146714499380745261452870165791296249168950203871290206682806180709852909349650537404683144529256752268903616392566744 : Int) * 7092866088423423620520391299060655897390306860686278812747104174768301231417206356757157520146855734412099253158476940526956038042274366027317196326684210495488 + (450483937201059189097310833924560012162803313421014381156161943004927495080829741263178433232917804414016321073746014017290596115302364160694169 : Int) * 1257857383624793225807817677389240200788145244201580608726928405435640930029716831877438629457533948529619864275856369808827425279835929495) * (55729662123326899875517360206905153479495268191106476385870104230322366818278049945949094801153866484666494131959461675568940298903584304500349399709661653893120 : Int) = (-6002732181209812395032077967863654450850993009341257389591891648449348554389900166420585099187804344022785979332699781016845116110536276285930787243855675115159 : Int) * 1257857383624793225807817677389240200788145244201580608726928405435640930029716831877438629457533948529619864275856369808827425279835929495 * 7092866088423423620520391299060655897390306860686278812747104174768301231417206356757157520146855734412099253158476940526956038042274366027317196326684210495488 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G007082P02LogY * q11EdgeS003G007082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G007082P02LogY) * q11EdgeS003G007082P02LogP6) / ((1 : Rat) - (q11EdgeS003G007082P02LogY ^ 2))))) = N3.frac (-6002732181209812395032077967863654450850993009341257389591891648449348554389900166420585099187804344022785979332699781016845116110536276285930787243855675115159) (55729662123326899875517360206905153479495268191106476385870104230322366818278049945949094801153866484666494131959461675568940298903584304500349399709661653893120) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (55729662123326899875517360206905153479495268191106476385870104230322366818278049945949094801153866484666494131959461675568940298903584304500349399709661653893120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (987236638087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (390107634863288299128621521448336074356466877337745334701090729612256567727946349621643663608077065392665458923716231728982582092325090131502445797967631577251840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-6002732181209812395032077967863654450850993009341257389591891648449348554389900166420585099187804344022785979332699781016845116110536276285930787243855675115159 : Int) * 987236638087 + (1 : Int) * 55729662123326899875517360206905153479495268191106476385870104230322366818278049945949094801153866484666494131959461675568940298903584304500349399709661653893120) * (390107634863288299128621521448336074356466877337745334701090729612256567727946349621643663608077065392665458923716231728982582092325090131502445797967631577251840 : Int) = (-42019125268073535673973300950205760713953387887355535825550100704695890737259257266263288701780370901415388810867589056054929804583787629914857392092916177333793 : Int) * 55729662123326899875517360206905153479495268191106476385870104230322366818278049945949094801153866484666494131959461675568940298903584304500349399709661653893120 * 987236638087 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G007082P02LogY * q11EdgeS003G007082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G007082P02LogY) * q11EdgeS003G007082P02LogP6) / ((1 : Rat) - (q11EdgeS003G007082P02LogY ^ 2))))) + ((q11EdgeS003G007082P02LogUp - q11EdgeS003G007082P02LogDown) / q11EdgeS003G007082P02LogDown)) = N3.frac (-42019125268073535673973300950205760713953387887355535825550100704695890737259257266263288701780370901415388810867589056054929804583787629914857392092916177333793) (390107634863288299128621521448336074356466877337745334701090729612256567727946349621643663608077065392665458923716231728982582092325090131502445797967631577251840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G007082P02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (390107634863288299128621521448336074356466877337745334701090729612256567727946349621643663608077065392665458923716231728982582092325090131502445797967631577251840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (37203563200310544884550239701112372813841521962904485197171280823922783634943613969959608422095972575441881077167151615999468049271115315580601291462672384000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-42019125268073535673973300950205760713953387887355535825550100704695890737259257266263288701780370901415388810867589056054929804583787629914857392092916177333793 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 390107634863288299128621521448336074356466877337745334701090729612256567727946349621643663608077065392665458923716231728982582092325090131502445797967631577251840) * (37203563200310544884550239701112372813841521962904485197171280823922783634943613969959608422095972575441881077167151615999468049271115315580601291462672384000000000000000000000 : Int) = (47567833821556118496105565107085362030540676785119937754362906519359285187397340732580627446844468326121860465284619651783865123374153728667999116639429243459878525711843284399 : Int) * 390107634863288299128621521448336074356466877337745334701090729612256567727946349621643663608077065392665458923716231728982582092325090131502445797967631577251840 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G007082P02LogY * q11EdgeS003G007082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G007082P02LogY) * q11EdgeS003G007082P02LogP6) / ((1 : Rat) - (q11EdgeS003G007082P02LogY ^ 2))))) + ((q11EdgeS003G007082P02LogUp - q11EdgeS003G007082P02LogDown) / q11EdgeS003G007082P02LogDown)) + ((q11EdgeS003G007082P02LogK : Rat) * L2.hi)) = N3.frac (47567833821556118496105565107085362030540676785119937754362906519359285187397340732580627446844468326121860465284619651783865123374153728667999116639429243459878525711843284399) (37203563200310544884550239701112372813841521962904485197171280823922783634943613969959608422095972575441881077167151615999468049271115315580601291462672384000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (37203563200310544884550239701112372813841521962904485197171280823922783634943613969959608422095972575441881077167151615999468049271115315580601291462672384000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1405816591095 : Int) * 37203563200310544884550239701112372813841521962904485197171280823922783634943613969959608422095972575441881077167151615999468049271115315580601291462672384000000000000000000000 ≤ (47567833821518429225583967033976956178751913936978145842410835243580803990928419462216840842987266639680910453779879024147562648579866936913257832644870775109094711129406220881 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28035918824070388812598158291896279465345388754245290087208635872819306612720757961237536500186557071697873521452384203298518148813172212135039963694729335645937301208910790656 rfl
  have hInt115 : (47567833821518429225583967033976956178751913936978145842410835243580803990928419462216840842987266639680910453779879024147562648579866936913257832644870775109094711129406220881 : Int) * 1099511627776 < ((1405816591095 : Int)+1) * 37203563200310544884550239701112372813841521962904485197171280823922783634943613969959608422095972575441881077167151615999468049271115315580601291462672384000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9167644376240156071952081409216093348496133208659195109962644951103477022222856008722071921909415503744007555714767412700949900457943103445561327767943048354062698791089209343 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G007082P02LogY * q11EdgeS003G007082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G007082P02LogY) * q11EdgeS003G007082P02LogP6) / ((1 : Rat) - (q11EdgeS003G007082P02LogY ^ 2))))) + ((q11EdgeS003G007082P02LogK : Rat) * L2.lo))) = N3.frac (1405816591095) 1099511627776 := root129_rdn_cert (1405816591095 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (37203563200310544884550239701112372813841521962904485197171280823922783634943613969959608422095972575441881077167151615999468049271115315580601291462672384000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1405816591097 : Int)-1) * 37203563200310544884550239701112372813841521962904485197171280823922783634943613969959608422095972575441881077167151615999468049271115315580601291462672384000000000000000000000 < (47567833821556118496105565107085362030540676785119937754362906519359285187397340732580627446844468326121860465284619651783865123374153728667999116639429243459878525711843284399 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32272146804652153856296288799490347117119388755233963016008216971448212350253940481412634597111879749679287077356057958262531246774381427159715735007747088655878750958595866623 rfl
  have hInt119 : (47567833821556118496105565107085362030540676785119937754362906519359285187397340732580627446844468326121860465284619651783865123374153728667999116639429243459878525711843284399 : Int) * 1099511627776 ≤ (1405816591097 : Int) * 37203563200310544884550239701112372813841521962904485197171280823922783634943613969959608422095972575441881077167151615999468049271115315580601291462672384000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4931416395658391028253950901622025696722133207670522181163063852474571284689673488546973824984092825762593999811093657736936802496733888420885556454925295344121249041404133376 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G007082P02LogY * q11EdgeS003G007082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G007082P02LogY) * q11EdgeS003G007082P02LogP6) / ((1 : Rat) - (q11EdgeS003G007082P02LogY ^ 2))))) + ((q11EdgeS003G007082P02LogUp - q11EdgeS003G007082P02LogDown) / q11EdgeS003G007082P02LogDown)) + ((q11EdgeS003G007082P02LogK : Rat) * L2.hi))) = N3.frac (1405816591097) 1099511627776 := root129_rup_cert (1405816591097 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G007082P02LogPositive.lo = N3.frac (1405816591095) (1099511627776) := rfl
  have hBridge122 : q11EdgeS003G007082P02LogPositive.hi = N3.frac (1405816591097) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1405816591095 : Int) * 1099511627776 = (1405816591095 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G007082P02LogY * q11EdgeS003G007082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G007082P02LogY) * q11EdgeS003G007082P02LogP6) / ((1 : Rat) - (q11EdgeS003G007082P02LogY ^ 2))))) + ((q11EdgeS003G007082P02LogK : Rat) * L2.lo))) = q11EdgeS003G007082P02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1405816591097 : Int) * 1099511627776 = (1405816591097 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G007082P02LogY * q11EdgeS003G007082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G007082P02LogY) * q11EdgeS003G007082P02LogP6) / ((1 : Rat) - (q11EdgeS003G007082P02LogY ^ 2))))) + ((q11EdgeS003G007082P02LogUp - q11EdgeS003G007082P02LogDown) / q11EdgeS003G007082P02LogDown)) + ((q11EdgeS003G007082P02LogK : Rat) * L2.hi))) = q11EdgeS003G007082P02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G007082P02LogValue : QI := ⟨((1405816591095 : Rat) / 1099511627776), ((1405816591097 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G007082P02LogValue_exact : logI q11EdgeS003G007082P02LogArgument = q11EdgeS003G007082P02LogValue := by
  refine q11LogI082_exact q11EdgeS003G007082P02LogArgument q11EdgeS003G007082P02LogK q11EdgeS003G007082P02LogPositive q11EdgeS003G007082P02LogValue q11EdgeS003G007082P02LogK_exact q11EdgeS003G007082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G007082P02LogArgument = N3.frac (91525296245015166458140811265645279158302681) (25483537475869766202967303309095342025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25483537475869766202967303309095342025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25483537475869766202967303309095342024999999 rfl
  have hInt7 : (0 : Int) * 25483537475869766202967303309095342025000000 < (91525296245015166458140811265645279158302681 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 91525296245015166458140811265645279158302680 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G007082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G007082P02LogPositive.lo = N3.frac (1405816591095) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G007082P02LogPositive.hi = N3.frac (1405816591097) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G007082P02LogValue.lo = N3.frac (1405816591095) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G007082P02LogValue.hi = N3.frac (1405816591097) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1405816591095 : Int) * 1099511627776 = (1405816591095 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G007082P02LogPositive.lo = q11EdgeS003G007082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1405816591097 : Int) * 1099511627776 = (1405816591097 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G007082P02LogPositive.hi = q11EdgeS003G007082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G007082P02AtanMagnitude : Rat := ((9500710962964991805541 : Rat) / 1123293124350000000000)
def q11EdgeS003G007082P02AtanReduced : Rat := ((1123293124350000000000 : Rat) / 9500710962964991805541)
def q11EdgeS003G007082P02AtanRatio : Rat := ((1123293124350000000000 : Rat) / 9500710962964991805541)
def q11EdgeS003G007082P02AtanDown : Rat := ((64999022517 : Rat) / 549755813888)
def q11EdgeS003G007082P02AtanUp : Rat := ((129998045035 : Rat) / 1099511627776)
def q11EdgeS003G007082P02AtanIndex : Nat := 0
theorem q11EdgeS003G007082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G007082P02AtanArgument = q11EdgeS003G007082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS003G007082P02AtanArgument = N3.frac (9500710962964991805541) (1123293124350000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1123293124350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1123293124349999999999 rfl
  have hInt5 : (0 : Int) * 1123293124350000000000 ≤ (9500710962964991805541 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9500710962964991805541 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G007082P02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G007082P02AtanMagnitude = N3.frac (9500710962964991805541) (1123293124350000000000) := rfl
  have hInt8 : (1123293124350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1123293124350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (9500710962964991805541 : Int) * 1123293124350000000000 = (9500710962964991805541 : Int) * 1123293124350000000000 := rfl
  have hBridge11 : q11EdgeS003G007082P02AtanArgument = q11EdgeS003G007082P02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G007082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS003G007082P02AtanMagnitude = q11EdgeS003G007082P02AtanReduced := by
  have hBridge1 : q11EdgeS003G007082P02AtanMagnitude = N3.frac (9500710962964991805541) (1123293124350000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1123293124350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1123293124349999999999 rfl
  have hInt5 : (1 : Int) * 1123293124350000000000 < (9500710962964991805541 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8377417838614991805540 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G007082P02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1123293124350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (9500710962964991805541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (9500710962964991805541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1123293124350000000000 * (9500710962964991805541 : Int) = (1123293124350000000000 : Int) * 1 * (9500710962964991805541 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G007082P02AtanMagnitude) = N3.frac (1123293124350000000000) (9500710962964991805541) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G007082P02AtanReduced = N3.frac (1123293124350000000000) (9500710962964991805541) := rfl
  have hInt14 : (9500710962964991805541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9500710962964991805541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1123293124350000000000 : Int) * 9500710962964991805541 = (1123293124350000000000 : Int) * 9500710962964991805541 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G007082P02AtanMagnitude) = q11EdgeS003G007082P02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G007082P02AtanIndex_exact : atIdx q11EdgeS003G007082P02AtanReduced = q11EdgeS003G007082P02AtanIndex := by
  have hBridge1 : q11EdgeS003G007082P02AtanReduced = N3.frac (1123293124350000000000) (9500710962964991805541) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (9500710962964991805541 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9500710962964991805540 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (1123293124350000000000 : Int) * 8 < (1 : Int) * 9500710962964991805541 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 514365968164991805540 rfl
  have hBridge13 : q11EdgeS003G007082P02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS003G007082P02AtanIndex]
theorem q11EdgeS003G007082P02AtanRatio_exact : (q11EdgeS003G007082P02AtanReduced - (q11EdgeS003G007082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS003G007082P02AtanReduced * ((q11EdgeS003G007082P02AtanIndex : Rat) / 4)) = q11EdgeS003G007082P02AtanRatio := by
  have hBridge1 : q11EdgeS003G007082P02AtanReduced = N3.frac (1123293124350000000000) (9500710962964991805541) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS003G007082P02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS003G007082P02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS003G007082P02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G007082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (9500710962964991805541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9500710962964991805541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1123293124350000000000 : Int) * 1 - (0 : Int) * 9500710962964991805541) * (9500710962964991805541 : Int) = (1123293124350000000000 : Int) * 9500710962964991805541 * 1 := rfl
  have hBridge16 : (q11EdgeS003G007082P02AtanReduced - ((q11EdgeS003G007082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (1123293124350000000000) (9500710962964991805541) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (9500710962964991805541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1123293124350000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 9500710962964991805541 * 1 := rfl
  have hBridge22 : (q11EdgeS003G007082P02AtanReduced * ((q11EdgeS003G007082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G007082P02AtanReduced * ((q11EdgeS003G007082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (9500710962964991805541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9500710962964991805541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1123293124350000000000 : Int) * 1 * (9500710962964991805541 : Int) = (1123293124350000000000 : Int) * 9500710962964991805541 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G007082P02AtanReduced - ((q11EdgeS003G007082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G007082P02AtanReduced * ((q11EdgeS003G007082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1123293124350000000000) (9500710962964991805541) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G007082P02AtanRatio = N3.frac (1123293124350000000000) (9500710962964991805541) := rfl
  have hInt35 : (9500710962964991805541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (9500710962964991805541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (1123293124350000000000 : Int) * 9500710962964991805541 = (1123293124350000000000 : Int) * 9500710962964991805541 := rfl
  have hBridge38 : ((q11EdgeS003G007082P02AtanReduced - ((q11EdgeS003G007082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G007082P02AtanReduced * ((q11EdgeS003G007082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G007082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G007082P02AtanDown_exact : rdn q11EdgeS003G007082P02AtanRatio = q11EdgeS003G007082P02AtanDown := by
  have hBridge1 : q11EdgeS003G007082P02AtanRatio = N3.frac (1123293124350000000000) (9500710962964991805541) := rfl
  have hInt2 : 0 < (9500710962964991805541 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (129998045034 : Int) * 9500710962964991805541 ≤ (1123293124350000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5116771043440111266606 rfl
  have hInt4 : (1123293124350000000000 : Int) * 1099511627776 < ((129998045034 : Int)+1) * 9500710962964991805541 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4383939919524880538934 rfl
  have hBridge5 : (rdn q11EdgeS003G007082P02AtanRatio) = N3.frac (129998045034) 1099511627776 := root129_rdn_cert (129998045034 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G007082P02AtanDown = N3.frac (64999022517) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (129998045034 : Int) * 549755813888 = (64999022517 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G007082P02AtanRatio) = q11EdgeS003G007082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G007082P02AtanUp_exact : rup q11EdgeS003G007082P02AtanRatio = q11EdgeS003G007082P02AtanUp := by
  have hBridge1 : q11EdgeS003G007082P02AtanRatio = N3.frac (1123293124350000000000) (9500710962964991805541) := rfl
  have hInt2 : 0 < (9500710962964991805541 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((129998045035 : Int)-1) * 9500710962964991805541 < (1123293124350000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5116771043440111266605 rfl
  have hInt4 : (1123293124350000000000 : Int) * 1099511627776 ≤ (129998045035 : Int) * 9500710962964991805541 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4383939919524880538935 rfl
  have hBridge5 : (rup q11EdgeS003G007082P02AtanRatio) = N3.frac (129998045035) 1099511627776 := root129_rup_cert (129998045035 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G007082P02AtanUp = N3.frac (129998045035) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (129998045035 : Int) * 1099511627776 = (129998045035 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G007082P02AtanRatio) = q11EdgeS003G007082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G007082P02AtanH0 : Rat := ((87852646736066178904114606074703989846427124567695462069031972928346225084866140255163196364438994084493096353074273183 : Rat) / (35 * 2 ^ 390))
def q11EdgeS003G007082P02AtanH1 : Rat := ((289604315295620151460957435682590954700825166981938788441519383933037755109233222791707062809339 : Rat) / (105 * 2 ^ 312))
def q11EdgeS003G007082P02AtanH2 : Rat := ((191340056290941856094474453001450164999578365917138738206947075435053263 : Rat) / (35 * 2 ^ 234))
def q11EdgeS003G007082P02AtanH3 : Rat := ((90362074867079530242315542303274669330889036645 : Rat) / (7 * 2 ^ 156))
def q11EdgeS003G007082P02AtanH4 : Rat := ((298774740689703724845853 : Rat) / (9 * 2 ^ 78))
def q11EdgeS003G007082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G007082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G007082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G007082P02AtanP1 : Rat := ((4224872928165473015289 : Rat) / (1 * 2 ^ 78))
def q11EdgeS003G007082P02AtanP2 : Rat := ((17849551259145498109245433711172833627753521 : Rat) / (1 * 2 ^ 156))
def q11EdgeS003G007082P02AtanP3 : Rat := ((75412085894665746443232591603659366167686218638586199715156582569 : Rat) / (1 * 2 ^ 234))
def q11EdgeS003G007082P02AtanP4 : Rat := ((318606480152862636999149071378326185856512032851065442365503727967575304664469127897441 : Rat) / (1 * 2 ^ 312))
def q11EdgeS003G007082P02AtanP5 : Rat := ((1346071892735919431721905184891906999946850101354176714578537803577771913182432827230670574392889751016975449 : Rat) / (1 * 2 ^ 390))
def q11EdgeS003G007082P02AtanP6 : Rat := ((5686982698984444435157805604397443498624971330899888590159618179255772273725915907635952808905286192246517100583668053770914639761 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS003G007082P02AtanH6_exact : hsum (-q11EdgeS003G007082P02AtanDown ^ 2) 6 0 = q11EdgeS003G007082P02AtanH6 := by
  have hBridge1 : q11EdgeS003G007082P02AtanDown = N3.frac (64999022517) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (64999022517 : Int) * (64999022517 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4224872928165473015289 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G007082P02AtanDown * q11EdgeS003G007082P02AtanDown) = N3.frac (4224872928165473015289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082P02AtanDown ^ 2) = (q11EdgeS003G007082P02AtanDown * q11EdgeS003G007082P02AtanDown) := pow_two q11EdgeS003G007082P02AtanDown
  have hBridge8 : (q11EdgeS003G007082P02AtanDown ^ 2) = N3.frac (4224872928165473015289) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G007082P02AtanDown ^ 2)) = N3.frac (-4224872928165473015289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4224872928165473015289) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G007082P02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G007082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G007082P02AtanH5_exact : hsum (-q11EdgeS003G007082P02AtanDown ^ 2) 5 1 = q11EdgeS003G007082P02AtanH5 := by
  have hBridge1 : q11EdgeS003G007082P02AtanDown = N3.frac (64999022517) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (64999022517 : Int) * (64999022517 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4224872928165473015289 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G007082P02AtanDown * q11EdgeS003G007082P02AtanDown) = N3.frac (4224872928165473015289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082P02AtanDown ^ 2) = (q11EdgeS003G007082P02AtanDown * q11EdgeS003G007082P02AtanDown) := pow_two q11EdgeS003G007082P02AtanDown
  have hBridge8 : (q11EdgeS003G007082P02AtanDown ^ 2) = N3.frac (4224872928165473015289) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G007082P02AtanDown ^ 2)) = N3.frac (-4224872928165473015289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4224872928165473015289) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G007082P02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G007082P02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-4224872928165473015289 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G007082P02AtanDown ^ 2)) * q11EdgeS003G007082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G007082P02AtanDown ^ 2)) * q11EdgeS003G007082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G007082P02AtanDown ^ 2)) * q11EdgeS003G007082P02AtanH6)) = q11EdgeS003G007082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G007082P02AtanDown ^ 2) 5 0 q11EdgeS003G007082P02AtanH6 q11EdgeS003G007082P02AtanH5 q11EdgeS003G007082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_8913ce23fe03984a : q11EdgeS003G007082P02AtanH4 = N3.frac (298774740689703724845853) (((9 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G007082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G007082P02AtanH4_exact : hsum (-q11EdgeS003G007082P02AtanDown ^ 2) 4 2 = q11EdgeS003G007082P02AtanH4 := by
  have hBridge1 : q11EdgeS003G007082P02AtanDown = N3.frac (64999022517) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (64999022517 : Int) * (64999022517 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4224872928165473015289 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G007082P02AtanDown * q11EdgeS003G007082P02AtanDown) = N3.frac (4224872928165473015289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082P02AtanDown ^ 2) = (q11EdgeS003G007082P02AtanDown * q11EdgeS003G007082P02AtanDown) := pow_two q11EdgeS003G007082P02AtanDown
  have hBridge8 : (q11EdgeS003G007082P02AtanDown ^ 2) = N3.frac (4224872928165473015289) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G007082P02AtanDown ^ 2)) = N3.frac (-4224872928165473015289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4224872928165473015289) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G007082P02AtanH4 = N3.frac (298774740689703724845853) (((9 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_8913ce23fe03984a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G007082P02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-4224872928165473015289 : Int) * (1 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (-384079357105952092299 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G007082P02AtanDown ^ 2)) * q11EdgeS003G007082P02AtanH5) = N3.frac (-384079357105952092299) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 78 : Nat) : Int) + (-384079357105952092299 : Int) * 9) * (((9 * 2 ^ 78 : Nat) : Int) : Int) = (298774740689703724845853 : Int) * 9 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G007082P02AtanDown ^ 2)) * q11EdgeS003G007082P02AtanH5)) = N3.frac (298774740689703724845853) (((9 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (298774740689703724845853 : Int) * ((9 * 2 ^ 78 : Nat) : Int) = (298774740689703724845853 : Int) * ((9 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G007082P02AtanDown ^ 2)) * q11EdgeS003G007082P02AtanH5)) = q11EdgeS003G007082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G007082P02AtanDown ^ 2) 4 1 q11EdgeS003G007082P02AtanH5 q11EdgeS003G007082P02AtanH4 q11EdgeS003G007082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_714645351259d663 : q11EdgeS003G007082P02AtanH3 = N3.frac (90362074867079530242315542303274669330889036645) (((7 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G007082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G007082P02AtanH3_exact : hsum (-q11EdgeS003G007082P02AtanDown ^ 2) 3 3 = q11EdgeS003G007082P02AtanH3 := by
  have hBridge1 : q11EdgeS003G007082P02AtanDown = N3.frac (64999022517) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (64999022517 : Int) * (64999022517 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4224872928165473015289 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G007082P02AtanDown * q11EdgeS003G007082P02AtanDown) = N3.frac (4224872928165473015289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082P02AtanDown ^ 2) = (q11EdgeS003G007082P02AtanDown * q11EdgeS003G007082P02AtanDown) := pow_two q11EdgeS003G007082P02AtanDown
  have hBridge8 : (q11EdgeS003G007082P02AtanDown ^ 2) = N3.frac (4224872928165473015289) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G007082P02AtanDown ^ 2)) = N3.frac (-4224872928165473015289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4224872928165473015289) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G007082P02AtanH3 = N3.frac (90362074867079530242315542303274669330889036645) (((7 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_714645351259d663
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G007082P02AtanH4 = N3.frac (298774740689703724845853) (((9 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_8913ce23fe03984a
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-4224872928165473015289 : Int) * (298774740689703724845853 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (-140253923728843163630679963070431342515249613 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((9 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G007082P02AtanDown ^ 2)) * q11EdgeS003G007082P02AtanH4) = N3.frac (-140253923728843163630679963070431342515249613) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((7 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 156 : Nat) : Int) + (-140253923728843163630679963070431342515249613 : Int) * 7) * (((7 * 2 ^ 156 : Nat) : Int) : Int) = (90362074867079530242315542303274669330889036645 : Int) * 7 * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G007082P02AtanDown ^ 2)) * q11EdgeS003G007082P02AtanH4)) = N3.frac (90362074867079530242315542303274669330889036645) (((7 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((7 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt31 : (((7 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt32 : (90362074867079530242315542303274669330889036645 : Int) * ((7 * 2 ^ 156 : Nat) : Int) = (90362074867079530242315542303274669330889036645 : Int) * ((7 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G007082P02AtanDown ^ 2)) * q11EdgeS003G007082P02AtanH4)) = q11EdgeS003G007082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G007082P02AtanDown ^ 2) 3 2 q11EdgeS003G007082P02AtanH4 q11EdgeS003G007082P02AtanH3 q11EdgeS003G007082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_9c29c0b18e9527ad : q11EdgeS003G007082P02AtanH2 = N3.frac (191340056290941856094474453001450164999578365917138738206947075435053263) (((35 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G007082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G007082P02AtanH2_exact : hsum (-q11EdgeS003G007082P02AtanDown ^ 2) 2 4 = q11EdgeS003G007082P02AtanH2 := by
  have hBridge1 : q11EdgeS003G007082P02AtanDown = N3.frac (64999022517) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (64999022517 : Int) * (64999022517 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4224872928165473015289 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G007082P02AtanDown * q11EdgeS003G007082P02AtanDown) = N3.frac (4224872928165473015289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082P02AtanDown ^ 2) = (q11EdgeS003G007082P02AtanDown * q11EdgeS003G007082P02AtanDown) := pow_two q11EdgeS003G007082P02AtanDown
  have hBridge8 : (q11EdgeS003G007082P02AtanDown ^ 2) = N3.frac (4224872928165473015289) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G007082P02AtanDown ^ 2)) = N3.frac (-4224872928165473015289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4224872928165473015289) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G007082P02AtanH2 = N3.frac (191340056290941856094474453001450164999578365917138738206947075435053263) (((35 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_9c29c0b18e9527ad
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G007082P02AtanH3 = N3.frac (90362074867079530242315542303274669330889036645) (((7 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_714645351259d663
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((7 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt22 : (((7 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt23 : (-4224872928165473015289 : Int) * (90362074867079530242315542303274669330889036645 : Int) * (((7 * 2 ^ 234 : Nat) : Int) : Int) = (-381768283838785990739742228461309533810537060726417067520720566265405 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((7 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G007082P02AtanDown ^ 2)) * q11EdgeS003G007082P02AtanH3) = N3.frac (-381768283838785990739742228461309533810537060726417067520720566265405) (((7 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((7 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt27 : (((35 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt28 : ((1 : Int) * ((7 * 2 ^ 234 : Nat) : Int) + (-381768283838785990739742228461309533810537060726417067520720566265405 : Int) * 5) * (((35 * 2 ^ 234 : Nat) : Int) : Int) = (191340056290941856094474453001450164999578365917138738206947075435053263 : Int) * 5 * ((7 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G007082P02AtanDown ^ 2)) * q11EdgeS003G007082P02AtanH3)) = N3.frac (191340056290941856094474453001450164999578365917138738206947075435053263) (((35 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((35 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt31 : (((35 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt32 : (191340056290941856094474453001450164999578365917138738206947075435053263 : Int) * ((35 * 2 ^ 234 : Nat) : Int) = (191340056290941856094474453001450164999578365917138738206947075435053263 : Int) * ((35 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G007082P02AtanDown ^ 2)) * q11EdgeS003G007082P02AtanH3)) = q11EdgeS003G007082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G007082P02AtanDown ^ 2) 2 3 q11EdgeS003G007082P02AtanH3 q11EdgeS003G007082P02AtanH2 q11EdgeS003G007082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_9b69fb64a5610b30 : q11EdgeS003G007082P02AtanH1 = N3.frac (289604315295620151460957435682590954700825166981938788441519383933037755109233222791707062809339) (((105 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G007082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G007082P02AtanH1_exact : hsum (-q11EdgeS003G007082P02AtanDown ^ 2) 1 5 = q11EdgeS003G007082P02AtanH1 := by
  have hBridge1 : q11EdgeS003G007082P02AtanDown = N3.frac (64999022517) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (64999022517 : Int) * (64999022517 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4224872928165473015289 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G007082P02AtanDown * q11EdgeS003G007082P02AtanDown) = N3.frac (4224872928165473015289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082P02AtanDown ^ 2) = (q11EdgeS003G007082P02AtanDown * q11EdgeS003G007082P02AtanDown) := pow_two q11EdgeS003G007082P02AtanDown
  have hBridge8 : (q11EdgeS003G007082P02AtanDown ^ 2) = N3.frac (4224872928165473015289) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G007082P02AtanDown ^ 2)) = N3.frac (-4224872928165473015289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4224872928165473015289) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G007082P02AtanH1 = N3.frac (289604315295620151460957435682590954700825166981938788441519383933037755109233222791707062809339) (((105 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_9b69fb64a5610b30
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G007082P02AtanH2 = N3.frac (191340056290941856094474453001450164999578365917138738206947075435053263) (((35 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_9c29c0b18e9527ad
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((35 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt22 : (((35 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt23 : (-4224872928165473015289 : Int) * (191340056290941856094474453001450164999578365917138738206947075435053263 : Int) * (((35 * 2 ^ 312 : Nat) : Int) : Int) = (-808387423897257955495646069259166155837780644669944149892570295468782674946242468914928338007 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((35 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G007082P02AtanDown ^ 2)) * q11EdgeS003G007082P02AtanH2) = N3.frac (-808387423897257955495646069259166155837780644669944149892570295468782674946242468914928338007) (((35 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((35 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt27 : (((105 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt28 : ((1 : Int) * ((35 * 2 ^ 312 : Nat) : Int) + (-808387423897257955495646069259166155837780644669944149892570295468782674946242468914928338007 : Int) * 3) * (((105 * 2 ^ 312 : Nat) : Int) : Int) = (289604315295620151460957435682590954700825166981938788441519383933037755109233222791707062809339 : Int) * 3 * ((35 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G007082P02AtanDown ^ 2)) * q11EdgeS003G007082P02AtanH2)) = N3.frac (289604315295620151460957435682590954700825166981938788441519383933037755109233222791707062809339) (((105 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((105 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt31 : (((105 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt32 : (289604315295620151460957435682590954700825166981938788441519383933037755109233222791707062809339 : Int) * ((105 * 2 ^ 312 : Nat) : Int) = (289604315295620151460957435682590954700825166981938788441519383933037755109233222791707062809339 : Int) * ((105 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G007082P02AtanDown ^ 2)) * q11EdgeS003G007082P02AtanH2)) = q11EdgeS003G007082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G007082P02AtanDown ^ 2) 1 4 q11EdgeS003G007082P02AtanH2 q11EdgeS003G007082P02AtanH1 q11EdgeS003G007082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_20d16ab216e9fe09 : q11EdgeS003G007082P02AtanH0 = N3.frac (87852646736066178904114606074703989846427124567695462069031972928346225084866140255163196364438994084493096353074273183) (((35 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G007082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G007082P02AtanH0_exact : hsum (-q11EdgeS003G007082P02AtanDown ^ 2) 0 6 = q11EdgeS003G007082P02AtanH0 := by
  have hBridge1 : q11EdgeS003G007082P02AtanDown = N3.frac (64999022517) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (64999022517 : Int) * (64999022517 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4224872928165473015289 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G007082P02AtanDown * q11EdgeS003G007082P02AtanDown) = N3.frac (4224872928165473015289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082P02AtanDown ^ 2) = (q11EdgeS003G007082P02AtanDown * q11EdgeS003G007082P02AtanDown) := pow_two q11EdgeS003G007082P02AtanDown
  have hBridge8 : (q11EdgeS003G007082P02AtanDown ^ 2) = N3.frac (4224872928165473015289) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G007082P02AtanDown ^ 2)) = N3.frac (-4224872928165473015289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4224872928165473015289) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G007082P02AtanH0 = N3.frac (87852646736066178904114606074703989846427124567695462069031972928346225084866140255163196364438994084493096353074273183) (((35 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_20d16ab216e9fe09
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G007082P02AtanH1 = N3.frac (289604315295620151460957435682590954700825166981938788441519383933037755109233222791707062809339) (((105 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_9b69fb64a5610b30
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((105 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt22 : (((35 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt23 : (-4224872928165473015289 : Int) * (289604315295620151460957435682590954700825166981938788441519383933037755109233222791707062809339 : Int) * (((35 * 2 ^ 390 : Nat) : Int) : Int) = (-407847143857454531390443749617705076951491398147138467172204297164191683287611514404760046503216950913750345212994657 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((105 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G007082P02AtanDown ^ 2)) * q11EdgeS003G007082P02AtanH1) = N3.frac (-407847143857454531390443749617705076951491398147138467172204297164191683287611514404760046503216950913750345212994657) (((35 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((35 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt27 : (((35 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt28 : ((1 : Int) * ((35 * 2 ^ 390 : Nat) : Int) + (-407847143857454531390443749617705076951491398147138467172204297164191683287611514404760046503216950913750345212994657 : Int) * 1) * (((35 * 2 ^ 390 : Nat) : Int) : Int) = (87852646736066178904114606074703989846427124567695462069031972928346225084866140255163196364438994084493096353074273183 : Int) * 1 * ((35 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G007082P02AtanDown ^ 2)) * q11EdgeS003G007082P02AtanH1)) = N3.frac (87852646736066178904114606074703989846427124567695462069031972928346225084866140255163196364438994084493096353074273183) (((35 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((35 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt31 : (((35 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt32 : (87852646736066178904114606074703989846427124567695462069031972928346225084866140255163196364438994084493096353074273183 : Int) * ((35 * 2 ^ 390 : Nat) : Int) = (87852646736066178904114606074703989846427124567695462069031972928346225084866140255163196364438994084493096353074273183 : Int) * ((35 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G007082P02AtanDown ^ 2)) * q11EdgeS003G007082P02AtanH1)) = q11EdgeS003G007082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G007082P02AtanDown ^ 2) 0 5 q11EdgeS003G007082P02AtanH1 q11EdgeS003G007082P02AtanH0 q11EdgeS003G007082P02AtanH1_exact hBridge33
theorem q11EdgeS003G007082P02AtanP0_exact : (q11EdgeS003G007082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G007082P02AtanP0 := by
  have hBridge1 : q11EdgeS003G007082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G007082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_f4cb02d04a102026 : q11EdgeS003G007082P02AtanP1 = N3.frac (4224872928165473015289) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G007082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G007082P02AtanP1_exact : (q11EdgeS003G007082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G007082P02AtanP1 := by
  have hBridge1 : q11EdgeS003G007082P02AtanP1 = N3.frac (4224872928165473015289) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_f4cb02d04a102026
  have hBridge2 : q11EdgeS003G007082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G007082P02AtanDown = N3.frac (64999022517) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (64999022517 : Int) * (64999022517 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4224872928165473015289 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G007082P02AtanDown * q11EdgeS003G007082P02AtanDown) = N3.frac (4224872928165473015289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G007082P02AtanDown ^ 2) = (q11EdgeS003G007082P02AtanDown * q11EdgeS003G007082P02AtanDown) := pow_two q11EdgeS003G007082P02AtanDown
  have hBridge10 : (q11EdgeS003G007082P02AtanDown ^ 2) = N3.frac (4224872928165473015289) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (4224872928165473015289 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4224872928165473015289 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G007082P02AtanP0 * (q11EdgeS003G007082P02AtanDown ^ 2)) = N3.frac (4224872928165473015289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4224872928165473015289 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (4224872928165473015289 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G007082P02AtanP0 * (q11EdgeS003G007082P02AtanDown ^ 2)) = q11EdgeS003G007082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G007082P02AtanDown ^ 2) 0 q11EdgeS003G007082P02AtanP0 q11EdgeS003G007082P02AtanP1 q11EdgeS003G007082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_7434bb4d76719bc8 : q11EdgeS003G007082P02AtanP2 = N3.frac (17849551259145498109245433711172833627753521) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G007082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G007082P02AtanP2_exact : (q11EdgeS003G007082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G007082P02AtanP2 := by
  have hBridge1 : q11EdgeS003G007082P02AtanP2 = N3.frac (17849551259145498109245433711172833627753521) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_7434bb4d76719bc8
  have hBridge2 : q11EdgeS003G007082P02AtanP1 = N3.frac (4224872928165473015289) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_f4cb02d04a102026
  have hBridge3 : q11EdgeS003G007082P02AtanDown = N3.frac (64999022517) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (64999022517 : Int) * (64999022517 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4224872928165473015289 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G007082P02AtanDown * q11EdgeS003G007082P02AtanDown) = N3.frac (4224872928165473015289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G007082P02AtanDown ^ 2) = (q11EdgeS003G007082P02AtanDown * q11EdgeS003G007082P02AtanDown) := pow_two q11EdgeS003G007082P02AtanDown
  have hBridge10 : (q11EdgeS003G007082P02AtanDown ^ 2) = N3.frac (4224872928165473015289) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4224872928165473015289 : Int) * (4224872928165473015289 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (17849551259145498109245433711172833627753521 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G007082P02AtanP1 * (q11EdgeS003G007082P02AtanDown ^ 2)) = N3.frac (17849551259145498109245433711172833627753521) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (17849551259145498109245433711172833627753521 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (17849551259145498109245433711172833627753521 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G007082P02AtanP1 * (q11EdgeS003G007082P02AtanDown ^ 2)) = q11EdgeS003G007082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G007082P02AtanDown ^ 2) 1 q11EdgeS003G007082P02AtanP1 q11EdgeS003G007082P02AtanP2 q11EdgeS003G007082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_f005be81ac92da43 : q11EdgeS003G007082P02AtanP3 = N3.frac (75412085894665746443232591603659366167686218638586199715156582569) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G007082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G007082P02AtanP3_exact : (q11EdgeS003G007082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G007082P02AtanP3 := by
  have hBridge1 : q11EdgeS003G007082P02AtanP3 = N3.frac (75412085894665746443232591603659366167686218638586199715156582569) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_f005be81ac92da43
  have hBridge2 : q11EdgeS003G007082P02AtanP2 = N3.frac (17849551259145498109245433711172833627753521) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_7434bb4d76719bc8
  have hBridge3 : q11EdgeS003G007082P02AtanDown = N3.frac (64999022517) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (64999022517 : Int) * (64999022517 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4224872928165473015289 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G007082P02AtanDown * q11EdgeS003G007082P02AtanDown) = N3.frac (4224872928165473015289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G007082P02AtanDown ^ 2) = (q11EdgeS003G007082P02AtanDown * q11EdgeS003G007082P02AtanDown) := pow_two q11EdgeS003G007082P02AtanDown
  have hBridge10 : (q11EdgeS003G007082P02AtanDown ^ 2) = N3.frac (4224872928165473015289) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (17849551259145498109245433711172833627753521 : Int) * (4224872928165473015289 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (75412085894665746443232591603659366167686218638586199715156582569 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G007082P02AtanP2 * (q11EdgeS003G007082P02AtanDown ^ 2)) = N3.frac (75412085894665746443232591603659366167686218638586199715156582569) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (75412085894665746443232591603659366167686218638586199715156582569 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (75412085894665746443232591603659366167686218638586199715156582569 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G007082P02AtanP2 * (q11EdgeS003G007082P02AtanDown ^ 2)) = q11EdgeS003G007082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G007082P02AtanDown ^ 2) 2 q11EdgeS003G007082P02AtanP2 q11EdgeS003G007082P02AtanP3 q11EdgeS003G007082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_3a1d68a91382811e : q11EdgeS003G007082P02AtanP4 = N3.frac (318606480152862636999149071378326185856512032851065442365503727967575304664469127897441) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G007082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G007082P02AtanP4_exact : (q11EdgeS003G007082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G007082P02AtanP4 := by
  have hBridge1 : q11EdgeS003G007082P02AtanP4 = N3.frac (318606480152862636999149071378326185856512032851065442365503727967575304664469127897441) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_3a1d68a91382811e
  have hBridge2 : q11EdgeS003G007082P02AtanP3 = N3.frac (75412085894665746443232591603659366167686218638586199715156582569) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_f005be81ac92da43
  have hBridge3 : q11EdgeS003G007082P02AtanDown = N3.frac (64999022517) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (64999022517 : Int) * (64999022517 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4224872928165473015289 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G007082P02AtanDown * q11EdgeS003G007082P02AtanDown) = N3.frac (4224872928165473015289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G007082P02AtanDown ^ 2) = (q11EdgeS003G007082P02AtanDown * q11EdgeS003G007082P02AtanDown) := pow_two q11EdgeS003G007082P02AtanDown
  have hBridge10 : (q11EdgeS003G007082P02AtanDown ^ 2) = N3.frac (4224872928165473015289) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (75412085894665746443232591603659366167686218638586199715156582569 : Int) * (4224872928165473015289 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (318606480152862636999149071378326185856512032851065442365503727967575304664469127897441 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G007082P02AtanP3 * (q11EdgeS003G007082P02AtanDown ^ 2)) = N3.frac (318606480152862636999149071378326185856512032851065442365503727967575304664469127897441) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (318606480152862636999149071378326185856512032851065442365503727967575304664469127897441 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (318606480152862636999149071378326185856512032851065442365503727967575304664469127897441 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G007082P02AtanP3 * (q11EdgeS003G007082P02AtanDown ^ 2)) = q11EdgeS003G007082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G007082P02AtanDown ^ 2) 3 q11EdgeS003G007082P02AtanP3 q11EdgeS003G007082P02AtanP4 q11EdgeS003G007082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_fd4add295825e525 : q11EdgeS003G007082P02AtanP5 = N3.frac (1346071892735919431721905184891906999946850101354176714578537803577771913182432827230670574392889751016975449) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G007082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G007082P02AtanP5_exact : (q11EdgeS003G007082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G007082P02AtanP5 := by
  have hBridge1 : q11EdgeS003G007082P02AtanP5 = N3.frac (1346071892735919431721905184891906999946850101354176714578537803577771913182432827230670574392889751016975449) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_fd4add295825e525
  have hBridge2 : q11EdgeS003G007082P02AtanP4 = N3.frac (318606480152862636999149071378326185856512032851065442365503727967575304664469127897441) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_3a1d68a91382811e
  have hBridge3 : q11EdgeS003G007082P02AtanDown = N3.frac (64999022517) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (64999022517 : Int) * (64999022517 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4224872928165473015289 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G007082P02AtanDown * q11EdgeS003G007082P02AtanDown) = N3.frac (4224872928165473015289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G007082P02AtanDown ^ 2) = (q11EdgeS003G007082P02AtanDown * q11EdgeS003G007082P02AtanDown) := pow_two q11EdgeS003G007082P02AtanDown
  have hBridge10 : (q11EdgeS003G007082P02AtanDown ^ 2) = N3.frac (4224872928165473015289) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (318606480152862636999149071378326185856512032851065442365503727967575304664469127897441 : Int) * (4224872928165473015289 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (1346071892735919431721905184891906999946850101354176714578537803577771913182432827230670574392889751016975449 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G007082P02AtanP4 * (q11EdgeS003G007082P02AtanDown ^ 2)) = N3.frac (1346071892735919431721905184891906999946850101354176714578537803577771913182432827230670574392889751016975449) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1346071892735919431721905184891906999946850101354176714578537803577771913182432827230670574392889751016975449 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (1346071892735919431721905184891906999946850101354176714578537803577771913182432827230670574392889751016975449 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G007082P02AtanP4 * (q11EdgeS003G007082P02AtanDown ^ 2)) = q11EdgeS003G007082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G007082P02AtanDown ^ 2) 4 q11EdgeS003G007082P02AtanP4 q11EdgeS003G007082P02AtanP5 q11EdgeS003G007082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_3d5f5b9a27417ffd : q11EdgeS003G007082P02AtanP6 = N3.frac (5686982698984444435157805604397443498624971330899888590159618179255772273725915907635952808905286192246517100583668053770914639761) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G007082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G007082P02AtanP6_exact : (q11EdgeS003G007082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G007082P02AtanP6 := by
  have hBridge1 : q11EdgeS003G007082P02AtanP6 = N3.frac (5686982698984444435157805604397443498624971330899888590159618179255772273725915907635952808905286192246517100583668053770914639761) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_3d5f5b9a27417ffd
  have hBridge2 : q11EdgeS003G007082P02AtanP5 = N3.frac (1346071892735919431721905184891906999946850101354176714578537803577771913182432827230670574392889751016975449) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_fd4add295825e525
  have hBridge3 : q11EdgeS003G007082P02AtanDown = N3.frac (64999022517) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (64999022517 : Int) * (64999022517 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4224872928165473015289 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G007082P02AtanDown * q11EdgeS003G007082P02AtanDown) = N3.frac (4224872928165473015289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G007082P02AtanDown ^ 2) = (q11EdgeS003G007082P02AtanDown * q11EdgeS003G007082P02AtanDown) := pow_two q11EdgeS003G007082P02AtanDown
  have hBridge10 : (q11EdgeS003G007082P02AtanDown ^ 2) = N3.frac (4224872928165473015289) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1346071892735919431721905184891906999946850101354176714578537803577771913182432827230670574392889751016975449 : Int) * (4224872928165473015289 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (5686982698984444435157805604397443498624971330899888590159618179255772273725915907635952808905286192246517100583668053770914639761 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G007082P02AtanP5 * (q11EdgeS003G007082P02AtanDown ^ 2)) = N3.frac (5686982698984444435157805604397443498624971330899888590159618179255772273725915907635952808905286192246517100583668053770914639761) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5686982698984444435157805604397443498624971330899888590159618179255772273725915907635952808905286192246517100583668053770914639761 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (5686982698984444435157805604397443498624971330899888590159618179255772273725915907635952808905286192246517100583668053770914639761 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G007082P02AtanP5 * (q11EdgeS003G007082P02AtanDown ^ 2)) = q11EdgeS003G007082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G007082P02AtanDown ^ 2) 5 q11EdgeS003G007082P02AtanP5 q11EdgeS003G007082P02AtanP6 q11EdgeS003G007082P02AtanP5_exact hBridge19
def q11EdgeS003G007082P02AtanSeries : QI := ⟨((1725843206644984515115016226481316952991800502711117200490247487001080966169933766750223281937711887566258843212675256242418524034988088055678953697779669 : Rat) / (35 * 2 ^ 507)), ((1725843206660312477864888983769998214097449838164015820358268235480700391418424416284597141109479932151412376101270588675548809021121578626029525445697579 : Rat) / (35 * 2 ^ 507))⟩
def q11EdgeS003G007082P02AtanShifted : QI := ⟨((1725843206644984515115016226481316952991800502711117200490247487001080966169933766750223281937711887566258843212675256242418524034988088055678953697779669 : Rat) / (35 * 2 ^ 507)), ((1725843206660312477864888983769998214097449838164015820358268235480700391418424416284597141109479932151412376101270588675548809021121578626029525445697579 : Rat) / (35 * 2 ^ 507))⟩
def q11EdgeS003G007082P02AtanPositive : QI := ⟨((406447504772100528805269416529807693542596896454126816467179491196883416544135535944584297299447391412553862950887683213650571954697141527731551307198263557076334820033 : Rat) / (667572021484375 * 2 ^ 507)), ((406447504772392886494615667195578316539765337934035508653109238402827174107400695097182244538583758344746451431964793228629174301319433782388477239024773849213377037631 : Rat) / (667572021484375 * 2 ^ 507))⟩
def q11EdgeS003G007082P02AtanValue : QI := ⟨((199713936917 : Rat) / 137438953472), ((1597711495339 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_3fb0d37441311e21 : q11EdgeS003G007082P02AtanSeries.lo = N3.frac (1725843206644984515115016226481316952991800502711117200490247487001080966169933766750223281937711887566258843212675256242418524034988088055678953697779669) (((35 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G007082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_25d60521691ce761 : q11EdgeS003G007082P02AtanSeries.hi = N3.frac (1725843206660312477864888983769998214097449838164015820358268235480700391418424416284597141109479932151412376101270588675548809021121578626029525445697579) (((35 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G007082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G007082P02AtanSeries_exact : atser q11EdgeS003G007082P02AtanRatio = q11EdgeS003G007082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G007082P02AtanRatio q11EdgeS003G007082P02AtanDown q11EdgeS003G007082P02AtanUp q11EdgeS003G007082P02AtanH0 q11EdgeS003G007082P02AtanP6 q11EdgeS003G007082P02AtanSeries
    q11EdgeS003G007082P02AtanDown_exact q11EdgeS003G007082P02AtanUp_exact q11EdgeS003G007082P02AtanH0_exact q11EdgeS003G007082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G007082P02AtanDown = N3.frac (64999022517) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G007082P02AtanUp = N3.frac (129998045035) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G007082P02AtanH0 = N3.frac (87852646736066178904114606074703989846427124567695462069031972928346225084866140255163196364438994084493096353074273183) (((35 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_20d16ab216e9fe09
  have hBridge7 : q11EdgeS003G007082P02AtanP6 = N3.frac (5686982698984444435157805604397443498624971330899888590159618179255772273725915907635952808905286192246517100583668053770914639761) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_3d5f5b9a27417ffd
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (64999022517 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 64999022517 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G007082P02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((35 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt14 : (((35 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt15 : (64999022517 : Int) * (87852646736066178904114606074703989846427124567695462069031972928346225084866140255163196364438994084493096353074273183 : Int) * (((35 * 2 ^ 429 : Nat) : Int) : Int) = (5710336163375612118590695664198269620137656041775201229823728616762510711863164486376232726001862714570796570384525264795226261611 : Int) * 549755813888 * ((35 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G007082P02AtanDown * q11EdgeS003G007082P02AtanH0) = N3.frac (5710336163375612118590695664198269620137656041775201229823728616762510711863164486376232726001862714570796570384525264795226261611) (((35 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (64999022517 : Int) * (5686982698984444435157805604397443498624971330899888590159618179255772273725915907635952808905286192246517100583668053770914639761 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (369648316505079336873557552928538224184359770075641316344576406657568484322135095566877788864784095330160555835663393669509247429510182498437 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G007082P02AtanDown * q11EdgeS003G007082P02AtanP6) = N3.frac (369648316505079336873557552928538224184359770075641316344576406657568484322135095566877788864784095330160555835663393669509247429510182498437) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (369648316505079336873557552928538224184359770075641316344576406657568484322135095566877788864784095330160555835663393669509247429510182498437 : Int) * 1 * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (28434485885006102836427504071426017244950751544280101257275108204428344947856545812836752989598776563858504295051030282269942109962321730649 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G007082P02AtanDown * q11EdgeS003G007082P02AtanP6) / (13 : Rat)) = N3.frac (28434485885006102836427504071426017244950751544280101257275108204428344947856545812836752989598776563858504295051030282269942109962321730649) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((35 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt30 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt31 : (((35 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt32 : ((5710336163375612118590695664198269620137656041775201229823728616762510711863164486376232726001862714570796570384525264795226261611 : Int) * ((1 * 2 ^ 507 : Nat) : Int) - (28434485885006102836427504071426017244950751544280101257275108204428344947856545812836752989598776563858504295051030282269942109962321730649 : Int) * ((35 * 2 ^ 429 : Nat) : Int)) * (((35 * 2 ^ 507 : Nat) : Int) : Int) = (1725843206644984515115016226481316952991800502711117200490247487001080966169933766750223281937711887566258843212675256242418524034988088055678953697779669 : Int) * ((35 * 2 ^ 429 : Nat) : Int) * ((1 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G007082P02AtanDown * q11EdgeS003G007082P02AtanH0) - ((q11EdgeS003G007082P02AtanDown * q11EdgeS003G007082P02AtanP6) / (13 : Rat))) = N3.frac (1725843206644984515115016226481316952991800502711117200490247487001080966169933766750223281937711887566258843212675256242418524034988088055678953697779669) (((35 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((35 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt35 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt36 : (((35 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt37 : ((5710336163375612118590695664198269620137656041775201229823728616762510711863164486376232726001862714570796570384525264795226261611 : Int) * ((1 * 2 ^ 507 : Nat) : Int) + (28434485885006102836427504071426017244950751544280101257275108204428344947856545812836752989598776563858504295051030282269942109962321730649 : Int) * ((35 * 2 ^ 429 : Nat) : Int)) * (((35 * 2 ^ 507 : Nat) : Int) : Int) = (1725843206646974929126966653679866878276800323918263753098347094089090223744243750896573240144610460275530757572145351543072096154746984003376316218925099 : Int) * ((35 * 2 ^ 429 : Nat) : Int) * ((1 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G007082P02AtanDown * q11EdgeS003G007082P02AtanH0) + ((q11EdgeS003G007082P02AtanDown * q11EdgeS003G007082P02AtanP6) / (13 : Rat))) = N3.frac (1725843206646974929126966653679866878276800323918263753098347094089090223744243750896573240144610460275530757572145351543072096154746984003376316218925099) (((35 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((129998045035 : Int) * 549755813888 - (64999022517 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS003G007082P02AtanUp - q11EdgeS003G007082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((35 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((35 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt47 : ((1725843206646974929126966653679866878276800323918263753098347094089090223744243750896573240144610460275530757572145351543072096154746984003376316218925099 : Int) * 1099511627776 + (1 : Int) * ((35 * 2 ^ 507 : Nat) : Int)) * (((35 * 2 ^ 507 : Nat) : Int) : Int) = (1725843206660312477864888983769998214097449838164015820358268235480700391418424416284597141109479932151412376101270588675548809021121578626029525445697579 : Int) * ((35 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G007082P02AtanDown * q11EdgeS003G007082P02AtanH0) + ((q11EdgeS003G007082P02AtanDown * q11EdgeS003G007082P02AtanP6) / (13 : Rat))) + (q11EdgeS003G007082P02AtanUp - q11EdgeS003G007082P02AtanDown)) = N3.frac (1725843206660312477864888983769998214097449838164015820358268235480700391418424416284597141109479932151412376101270588675548809021121578626029525445697579) (((35 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G007082P02AtanSeries.lo = N3.frac (1725843206644984515115016226481316952991800502711117200490247487001080966169933766750223281937711887566258843212675256242418524034988088055678953697779669) (((35 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3fb0d37441311e21
  have hBridge52 : q11EdgeS003G007082P02AtanSeries.hi = N3.frac (1725843206660312477864888983769998214097449838164015820358268235480700391418424416284597141109479932151412376101270588675548809021121578626029525445697579) (((35 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_25d60521691ce761
  have hInt53 : (((35 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt54 : (((35 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt55 : (1725843206644984515115016226481316952991800502711117200490247487001080966169933766750223281937711887566258843212675256242418524034988088055678953697779669 : Int) * ((35 * 2 ^ 507 : Nat) : Int) = (1725843206644984515115016226481316952991800502711117200490247487001080966169933766750223281937711887566258843212675256242418524034988088055678953697779669 : Int) * ((35 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G007082P02AtanDown * q11EdgeS003G007082P02AtanH0) - ((q11EdgeS003G007082P02AtanDown * q11EdgeS003G007082P02AtanP6) / (13 : Rat))) = q11EdgeS003G007082P02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((35 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt58 : (((35 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt59 : (1725843206660312477864888983769998214097449838164015820358268235480700391418424416284597141109479932151412376101270588675548809021121578626029525445697579 : Int) * ((35 * 2 ^ 507 : Nat) : Int) = (1725843206660312477864888983769998214097449838164015820358268235480700391418424416284597141109479932151412376101270588675548809021121578626029525445697579 : Int) * ((35 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G007082P02AtanDown * q11EdgeS003G007082P02AtanH0) + ((q11EdgeS003G007082P02AtanDown * q11EdgeS003G007082P02AtanP6) / (13 : Rat))) + (q11EdgeS003G007082P02AtanUp - q11EdgeS003G007082P02AtanDown)) = q11EdgeS003G007082P02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_5831b5a6516b63a5 : q11EdgeS003G007082P02AtanShifted.lo = N3.frac (1725843206644984515115016226481316952991800502711117200490247487001080966169933766750223281937711887566258843212675256242418524034988088055678953697779669) (((35 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G007082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6e43fd9317ad5f86 : q11EdgeS003G007082P02AtanShifted.hi = N3.frac (1725843206660312477864888983769998214097449838164015820358268235480700391418424416284597141109479932151412376101270588675548809021121578626029525445697579) (((35 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G007082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G007082P02AtanShifted_exact : atanS q11EdgeS003G007082P02AtanReduced = q11EdgeS003G007082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G007082P02AtanReduced q11EdgeS003G007082P02AtanRatio q11EdgeS003G007082P02AtanIndex q11EdgeS003G007082P02AtanSeries q11EdgeS003G007082P02AtanShifted
    q11EdgeS003G007082P02AtanIndex_exact q11EdgeS003G007082P02AtanRatio_exact q11EdgeS003G007082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G007082P02AtanSeries.lo = N3.frac (1725843206644984515115016226481316952991800502711117200490247487001080966169933766750223281937711887566258843212675256242418524034988088055678953697779669) (((35 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3fb0d37441311e21
  have hBridge5 : q11EdgeS003G007082P02AtanSeries.hi = N3.frac (1725843206660312477864888983769998214097449838164015820358268235480700391418424416284597141109479932151412376101270588675548809021121578626029525445697579) (((35 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_25d60521691ce761
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((35 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt8 : (((35 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt9 : ((0 : Int) * ((35 * 2 ^ 507 : Nat) : Int) + (1725843206644984515115016226481316952991800502711117200490247487001080966169933766750223281937711887566258843212675256242418524034988088055678953697779669 : Int) * 1) * (((35 * 2 ^ 507 : Nat) : Int) : Int) = (1725843206644984515115016226481316952991800502711117200490247487001080966169933766750223281937711887566258843212675256242418524034988088055678953697779669 : Int) * 1 * ((35 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS003G007082P02AtanSeries.lo) = N3.frac (1725843206644984515115016226481316952991800502711117200490247487001080966169933766750223281937711887566258843212675256242418524034988088055678953697779669) (((35 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((35 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt13 : (((35 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt14 : ((0 : Int) * ((35 * 2 ^ 507 : Nat) : Int) + (1725843206660312477864888983769998214097449838164015820358268235480700391418424416284597141109479932151412376101270588675548809021121578626029525445697579 : Int) * 1) * (((35 * 2 ^ 507 : Nat) : Int) : Int) = (1725843206660312477864888983769998214097449838164015820358268235480700391418424416284597141109479932151412376101270588675548809021121578626029525445697579 : Int) * 1 * ((35 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS003G007082P02AtanSeries.hi) = N3.frac (1725843206660312477864888983769998214097449838164015820358268235480700391418424416284597141109479932151412376101270588675548809021121578626029525445697579) (((35 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS003G007082P02AtanShifted.lo = N3.frac (1725843206644984515115016226481316952991800502711117200490247487001080966169933766750223281937711887566258843212675256242418524034988088055678953697779669) (((35 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5831b5a6516b63a5
  have hBridge17 : q11EdgeS003G007082P02AtanShifted.hi = N3.frac (1725843206660312477864888983769998214097449838164015820358268235480700391418424416284597141109479932151412376101270588675548809021121578626029525445697579) (((35 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6e43fd9317ad5f86
  have hInt18 : (((35 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt19 : (((35 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt20 : (1725843206644984515115016226481316952991800502711117200490247487001080966169933766750223281937711887566258843212675256242418524034988088055678953697779669 : Int) * ((35 * 2 ^ 507 : Nat) : Int) = (1725843206644984515115016226481316952991800502711117200490247487001080966169933766750223281937711887566258843212675256242418524034988088055678953697779669 : Int) * ((35 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS003G007082P02AtanSeries.lo) = q11EdgeS003G007082P02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((35 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt23 : (((35 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt24 : (1725843206660312477864888983769998214097449838164015820358268235480700391418424416284597141109479932151412376101270588675548809021121578626029525445697579 : Int) * ((35 * 2 ^ 507 : Nat) : Int) = (1725843206660312477864888983769998214097449838164015820358268235480700391418424416284597141109479932151412376101270588675548809021121578626029525445697579 : Int) * ((35 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS003G007082P02AtanSeries.hi) = q11EdgeS003G007082P02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS003G007082P02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_292cb74a98d96a73 : q11EdgeS003G007082P02AtanPositive.lo = N3.frac (406447504772100528805269416529807693542596896454126816467179491196883416544135535944584297299447391412553862950887683213650571954697141527731551307198263557076334820033) (((667572021484375 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G007082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e8413caea6e48a82 : q11EdgeS003G007082P02AtanPositive.hi = N3.frac (406447504772392886494615667195578316539765337934035508653109238402827174107400695097182244538583758344746451431964793228629174301319433782388477239024773849213377037631) (((667572021484375 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G007082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G007082P02AtanPositive_exact : atanP q11EdgeS003G007082P02AtanMagnitude = q11EdgeS003G007082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G007082P02AtanMagnitude q11EdgeS003G007082P02AtanReduced q11EdgeS003G007082P02AtanShifted q11EdgeS003G007082P02AtanPositive
    q11EdgeS003G007082P02AtanReduced_exact q11EdgeS003G007082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G007082P02AtanMagnitude = N3.frac (9500710962964991805541) (1123293124350000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1123293124350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1123293124349999999999 rfl
  have hInt7 : (1 : Int) * 1123293124350000000000 < (9500710962964991805541 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8377417838614991805540 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G007082P02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G007082P02AtanShifted.lo = N3.frac (1725843206644984515115016226481316952991800502711117200490247487001080966169933766750223281937711887566258843212675256242418524034988088055678953697779669) (((35 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5831b5a6516b63a5
  have hBridge24 : q11EdgeS003G007082P02AtanShifted.hi = N3.frac (1725843206660312477864888983769998214097449838164015820358268235480700391418424416284597141109479932151412376101270588675548809021121578626029525445697579) (((35 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6e43fd9317ad5f86
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((35 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt32 : (((667572021484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 667572021484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 667572021484374)
  have hInt33 : ((157079632679489661923 : Int) * ((35 * 2 ^ 507 : Nat) : Int) - (1725843206660312477864888983769998214097449838164015820358268235480700391418424416284597141109479932151412376101270588675548809021121578626029525445697579 : Int) * 100000000000000000000) * (((667572021484375 * 2 ^ 507 : Nat) : Int) : Int) = (406447504772100528805269416529807693542596896454126816467179491196883416544135535944584297299447391412553862950887683213650571954697141527731551307198263557076334820033 : Int) * 100000000000000000000 * ((35 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G007082P02AtanShifted.hi) = N3.frac (406447504772100528805269416529807693542596896454126816467179491196883416544135535944584297299447391412553862950887683213650571954697141527731551307198263557076334820033) (((667572021484375 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((35 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt42 : (((667572021484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 667572021484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 667572021484374)
  have hInt43 : ((314159265358979323847 : Int) * ((35 * 2 ^ 507 : Nat) : Int) - (1725843206644984515115016226481316952991800502711117200490247487001080966169933766750223281937711887566258843212675256242418524034988088055678953697779669 : Int) * 200000000000000000000) * (((667572021484375 * 2 ^ 507 : Nat) : Int) : Int) = (406447504772392886494615667195578316539765337934035508653109238402827174107400695097182244538583758344746451431964793228629174301319433782388477239024773849213377037631 : Int) * 200000000000000000000 * ((35 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G007082P02AtanShifted.lo) = N3.frac (406447504772392886494615667195578316539765337934035508653109238402827174107400695097182244538583758344746451431964793228629174301319433782388477239024773849213377037631) (((667572021484375 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G007082P02AtanPositive.lo = N3.frac (406447504772100528805269416529807693542596896454126816467179491196883416544135535944584297299447391412553862950887683213650571954697141527731551307198263557076334820033) (((667572021484375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_292cb74a98d96a73
  have hBridge46 : q11EdgeS003G007082P02AtanPositive.hi = N3.frac (406447504772392886494615667195578316539765337934035508653109238402827174107400695097182244538583758344746451431964793228629174301319433782388477239024773849213377037631) (((667572021484375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e8413caea6e48a82
  have hInt47 : (((667572021484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 667572021484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 667572021484374)
  have hInt48 : (((667572021484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 667572021484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 667572021484374)
  have hInt49 : (406447504772100528805269416529807693542596896454126816467179491196883416544135535944584297299447391412553862950887683213650571954697141527731551307198263557076334820033 : Int) * ((667572021484375 * 2 ^ 507 : Nat) : Int) = (406447504772100528805269416529807693542596896454126816467179491196883416544135535944584297299447391412553862950887683213650571954697141527731551307198263557076334820033 : Int) * ((667572021484375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G007082P02AtanShifted.hi) = q11EdgeS003G007082P02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((667572021484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 667572021484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 667572021484374)
  have hInt52 : (((667572021484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 667572021484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 667572021484374)
  have hInt53 : (406447504772392886494615667195578316539765337934035508653109238402827174107400695097182244538583758344746451431964793228629174301319433782388477239024773849213377037631 : Int) * ((667572021484375 * 2 ^ 507 : Nat) : Int) = (406447504772392886494615667195578316539765337934035508653109238402827174107400695097182244538583758344746451431964793228629174301319433782388477239024773849213377037631 : Int) * ((667572021484375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G007082P02AtanShifted.lo) = q11EdgeS003G007082P02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G007082P02AtanValue_exact : atanI q11EdgeS003G007082P02AtanArgument = q11EdgeS003G007082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G007082P02AtanArgument q11EdgeS003G007082P02AtanMagnitude q11EdgeS003G007082P02AtanPositive q11EdgeS003G007082P02AtanValue
    q11EdgeS003G007082P02AtanMagnitude_exact q11EdgeS003G007082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G007082P02AtanArgument = N3.frac (9500710962964991805541) (1123293124350000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1123293124350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1123293124349999999999 rfl
  have hInt7 : (0 : Int) * 1123293124350000000000 ≤ (9500710962964991805541 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9500710962964991805541 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G007082P02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G007082P02AtanPositive.lo = N3.frac (406447504772100528805269416529807693542596896454126816467179491196883416544135535944584297299447391412553862950887683213650571954697141527731551307198263557076334820033) (((667572021484375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_292cb74a98d96a73
  have hBridge10 : q11EdgeS003G007082P02AtanPositive.hi = N3.frac (406447504772392886494615667195578316539765337934035508653109238402827174107400695097182244538583758344746451431964793228629174301319433782388477239024773849213377037631) (((667572021484375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e8413caea6e48a82
  have hInt11 : 0 < ((667572021484375 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 667572021484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 667572021484374)
  have hInt12 : (1597711495336 : Int) * ((667572021484375 * 2 ^ 507 : Nat) : Int) ≤ (406447504772100528805269416529807693542596896454126816467179491196883416544135535944584297299447391412553862950887683213650571954697141527731551307198263557076334820033 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 269245512345661728974238978954433072773601237980312210060736118706357356291038199296287811166986209791333320382559639953041947638116884344902315016060781462471844036608 rfl
  have hInt13 : (406447504772100528805269416529807693542596896454126816467179491196883416544135535944584297299447391412553862950887683213650571954697141527731551307198263557076334820033 : Int) * 1099511627776 < ((1597711495336 : Int)+1) * ((667572021484375 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 10463157762651174957552132835034628221473155602469205056244344876075951507212800266491615667502670824587172645918393458390190982747346018541284753539218537528155963391 rfl
  have hBridge14 : (rdn q11EdgeS003G007082P02AtanPositive.lo) = N3.frac (1597711495336) 1099511627776 := root129_rdn_cert (1597711495336 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((667572021484375 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 667572021484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 667572021484374)
  have hInt16 : ((1597711495339 : Int)-1) * ((667572021484375 * 2 ^ 507 : Nat) : Int) < (406447504772392886494615667195578316539765337934035508653109238402827174107400695097182244538583758344746451431964793228629174301319433782388477239024773849213377037631 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 31278851034962123914638172433790601214856996017697374214183972233077182075209948349720895551900826111492940668558381074267602762622171352847051614077363799681616838655 rfl
  have hInt17 : (406447504772392886494615667195578316539765337934035508653109238402827174107400695097182244538583758344746451431964793228629174301319433782388477239024773849213377037631 : Int) * 1099511627776 ≤ (1597711495339 : Int) * ((667572021484375 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 248429819073350780017152939355677099780217397565084040902796491349356125723041051213058531282588054504427552359919652337164535858242059010596548155522636200318383161344 rfl
  have hBridge18 : (rup q11EdgeS003G007082P02AtanPositive.hi) = N3.frac (1597711495339) 1099511627776 := root129_rup_cert (1597711495339 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G007082P02AtanValue.lo = N3.frac (199713936917) (137438953472) := rfl
  have hBridge20 : q11EdgeS003G007082P02AtanValue.hi = N3.frac (1597711495339) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1597711495336 : Int) * 137438953472 = (199713936917 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G007082P02AtanPositive.lo) = q11EdgeS003G007082P02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1597711495339 : Int) * 1099511627776 = (1597711495339 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G007082P02AtanPositive.hi) = q11EdgeS003G007082P02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G007082P02 : EV := ⟨⟨((-6107825907 : Rat) / 17179869184), ((-390900858045 : Rat) / 1099511627776)⟩, ⟨((1405816591095 : Rat) / 2199023255552), ((1405816591097 : Rat) / 2199023255552)⟩, ⟨((199713936917 : Rat) / 137438953472), ((1597711495339 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G007082P02AtU_exact : edge q11EdgeS003G007082P02U q11EdgeS003G007082Y = q11EdgeS003G007082P02 := by
  refine q11Edge082_exact q11EdgeS003G007082P02U q11EdgeS003G007082Y q11EdgeS003G007082P02LogArgument q11EdgeS003G007082P02AtanArgument q11EdgeS003G007082P02LogValue q11EdgeS003G007082P02AtanValue q11EdgeS003G007082P02
    q11EdgeS003G007082P02LogArgument_exact q11EdgeS003G007082P02AtanArgument_exact q11EdgeS003G007082P02LogValue_exact q11EdgeS003G007082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G007082P02U = N3.frac (9500710962964991805541) (5048122173231326045000) := rfl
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
  have hInt18 : (0 : Int) * 5048122173231326045000 ≤ (9500710962964991805541 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9500710962964991805541 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G007082P02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1009624434646265209 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1009624434646265208 rfl
  have hInt22 : (0 : Int) * 1009624434646265209 ≤ (224658624870000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 224658624870000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G007082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G007082P02LogValue.lo = N3.frac (1405816591095) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G007082P02LogValue.hi = N3.frac (1405816591097) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1405816591095 : Int) * (2199023255552 : Int) = (1405816591095 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G007082P02LogValue.lo) = N3.frac (1405816591095) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1405816591097 : Int) * (2199023255552 : Int) = (1405816591097 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G007082P02LogValue.hi) = N3.frac (1405816591097) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G007082P02AtanValue.lo = N3.frac (199713936917) (137438953472) := rfl
  have hBridge37 : q11EdgeS003G007082P02AtanValue.hi = N3.frac (1597711495339) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1405816591095 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-793206664457 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G007082P02LogValue.lo) - (1 : Rat)) = N3.frac (-793206664457) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5048122173231326045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11100938055803387907065868451840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (9500710962964991805541 : Int) * (-793206664457 : Int) * (11100938055803387907065868451840000 : Int) = (-7536027252903513608935514580356237 : Int) * 5048122173231326045000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G007082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G007082P02LogValue.lo) - (1 : Rat))) = N3.frac (-7536027252903513608935514580356237) (11100938055803387907065868451840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1009624434646265209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1084075982012049600299401216 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (224658624870000000 : Int) * (199713936917 : Int) * (1084075982012049600299401216 : Int) = (350527019024587088482734375 : Int) * 1009624434646265209 * 137438953472 := rfl
  have hBridge52 : (q11EdgeS003G007082Y * q11EdgeS003G007082P02AtanValue.lo) = N3.frac (350527019024587088482734375) (1084075982012049600299401216) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11100938055803387907065868451840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1084075982012049600299401216 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11100938055803387907065868451840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-7536027252903513608935514580356237 : Int) * 1084075982012049600299401216 + (350527019024587088482734375 : Int) * 11100938055803387907065868451840000) * (11100938055803387907065868451840000 : Int) = (-3946630578091741822872314580356237 : Int) * 11100938055803387907065868451840000 * 1084075982012049600299401216 := rfl
  have hBridge57 : ((q11EdgeS003G007082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G007082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G007082Y * q11EdgeS003G007082P02AtanValue.lo)) = N3.frac (-3946630578091741822872314580356237) (11100938055803387907065868451840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1405816591097 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-793206664455 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G007082P02LogValue.hi) - (1 : Rat)) = N3.frac (-793206664455) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5048122173231326045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2220187611160677581413173690368000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (9500710962964991805541 : Int) * (-793206664455 : Int) * (2220187611160677581413173690368000 : Int) = (-1507205450576902437401916919349031 : Int) * 5048122173231326045000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G007082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G007082P02LogValue.hi) - (1 : Rat))) = N3.frac (-1507205450576902437401916919349031) (2220187611160677581413173690368000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1009624434646265209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8672607856096396802395209728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (224658624870000000 : Int) * (1597711495339 : Int) * (8672607856096396802395209728 : Int) = (2804216152201962144382265625 : Int) * 1009624434646265209 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G007082Y * q11EdgeS003G007082P02AtanValue.hi) = N3.frac (2804216152201962144382265625) (8672607856096396802395209728) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2220187611160677581413173690368000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8672607856096396802395209728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2220187611160677581413173690368000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1507205450576902437401916919349031 : Int) * 8672607856096396802395209728 + (2804216152201962144382265625 : Int) * 2220187611160677581413173690368000) * (2220187611160677581413173690368000 : Int) = (-789326115613200128440056919349031 : Int) * 2220187611160677581413173690368000 * 8672607856096396802395209728 := rfl
  have hBridge77 : ((q11EdgeS003G007082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G007082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G007082Y * q11EdgeS003G007082P02AtanValue.hi)) = N3.frac (-789326115613200128440056919349031) (2220187611160677581413173690368000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11100938055803387907065868451840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-390900858048 : Int) * 11100938055803387907065868451840000 ≤ (-3946630578091741822872314580356237 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3054303327958787826324866584281088 rfl
  have hInt80 : (-3946630578091741822872314580356237 : Int) * 1099511627776 < ((-390900858048 : Int)+1) * 11100938055803387907065868451840000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8046634727844600080741001867558911 rfl
  have hBridge81 : (rdn ((q11EdgeS003G007082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G007082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G007082Y * q11EdgeS003G007082P02AtanValue.lo))) = N3.frac (-390900858048) 1099511627776 := root129_rdn_cert (-390900858048 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2220187611160677581413173690368000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-390900858045 : Int)-1) * 2220187611160677581413173690368000 < (-789326115613200128440056919349031 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1831030935586361777338500402642943 rfl
  have hInt84 : (-789326115613200128440056919349031 : Int) * 1099511627776 ≤ (-390900858045 : Int) * 2220187611160677581413173690368000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 389156675574315804074673287725056 rfl
  have hBridge85 : (rup ((q11EdgeS003G007082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G007082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G007082Y * q11EdgeS003G007082P02AtanValue.hi))) = N3.frac (-390900858045) 1099511627776 := root129_rup_cert (-390900858045 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G007082P02.g.lo = N3.frac (-6107825907) (17179869184) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-390900858048 : Int) * 17179869184 = (-6107825907 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G007082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G007082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G007082Y * q11EdgeS003G007082P02AtanValue.lo))) = q11EdgeS003G007082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G007082P02.g.hi = N3.frac (-390900858045) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-390900858045 : Int) * 1099511627776 = (-390900858045 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G007082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G007082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G007082Y * q11EdgeS003G007082P02AtanValue.hi))) = q11EdgeS003G007082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G007082P02.l.lo = N3.frac (1405816591095) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1405816591095 : Int) * 2199023255552 = (1405816591095 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G007082P02LogValue.lo) = q11EdgeS003G007082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G007082P02.l.hi = N3.frac (1405816591097) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1405816591097 : Int) * 2199023255552 = (1405816591097 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G007082P02LogValue.hi) = q11EdgeS003G007082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G007082P02.a.lo = N3.frac (199713936917) (137438953472) := rfl
  have hInt107 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (199713936917 : Int) * 137438953472 = (199713936917 : Int) * 137438953472 := rfl
  have hBridge110 : q11EdgeS003G007082P02AtanValue.lo = q11EdgeS003G007082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G007082P02.a.hi = N3.frac (1597711495339) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1597711495339 : Int) * 1099511627776 = (1597711495339 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G007082P02AtanValue.hi = q11EdgeS003G007082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G007082P02_exact : edge (q11EdgeS003G007082X - pinnedEdge 2) q11EdgeS003G007082Y = q11EdgeS003G007082P02 := by
  rw [q11EdgeS003G007082P02U_exact]
  exact q11EdgeS003G007082P02AtU_exact

end Li2Lean.P0.Q11Data
end
