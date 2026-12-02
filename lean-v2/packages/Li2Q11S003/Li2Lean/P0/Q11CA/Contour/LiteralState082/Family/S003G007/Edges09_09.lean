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
def q11EdgeS003G007082F00U : Rat := ((14548833136196317850541 : Rat) / 5048122173231326045000)
def q11EdgeS003G007082F00LogArgument : Rat := ((212930333068095970357239433351593038413992681 : Rat) / 25483537475869766202967303309095342025000000)
def q11EdgeS003G007082F00AtanArgument : Rat := ((4849611045398772616847 : Rat) / 374431041450000000000)
theorem q11EdgeS003G007082F00U_exact : q11EdgeS003G007082X + frequencyEdge 0 = q11EdgeS003G007082F00U := by
  have hBridge1 : q11EdgeS003G007082X = N3.frac (12024772049580654828041) (5048122173231326045000) := rfl
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5048122173231326045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5048122173231326045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12024772049580654828041 : Int) * 2 + (1 : Int) * 5048122173231326045000) * (5048122173231326045000 : Int) = (14548833136196317850541 : Int) * 5048122173231326045000 * 2 := rfl
  have hBridge7 : (q11EdgeS003G007082X + frequencyEdge 0) = N3.frac (14548833136196317850541) (5048122173231326045000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G007082F00U = N3.frac (14548833136196317850541) (5048122173231326045000) := rfl
  have hInt9 : (5048122173231326045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5048122173231326045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (14548833136196317850541 : Int) * 5048122173231326045000 = (14548833136196317850541 : Int) * 5048122173231326045000 := rfl
  have hBridge12 : (q11EdgeS003G007082X + frequencyEdge 0) = q11EdgeS003G007082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G007082F00LogArgument_exact : q11EdgeS003G007082F00U ^ 2 + q11EdgeS003G007082Y ^ 2 = q11EdgeS003G007082F00LogArgument := by
  have hBridge1 : q11EdgeS003G007082F00U = N3.frac (14548833136196317850541) (5048122173231326045000) := rfl
  have hInt2 : (5048122173231326045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5048122173231326045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25483537475869766202967303309095342025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (14548833136196317850541 : Int) * (14548833136196317850541 : Int) * (25483537475869766202967303309095342025000000 : Int) = (211668545624883985794316933351593038413992681 : Int) * 5048122173231326045000 * 5048122173231326045000 := rfl
  have hBridge6 : (q11EdgeS003G007082F00U * q11EdgeS003G007082F00U) = N3.frac (211668545624883985794316933351593038413992681) (25483537475869766202967303309095342025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082F00U ^ 2) = (q11EdgeS003G007082F00U * q11EdgeS003G007082F00U) := pow_two q11EdgeS003G007082F00U
  have hBridge8 : (q11EdgeS003G007082F00U ^ 2) = N3.frac (211668545624883985794316933351593038413992681) (25483537475869766202967303309095342025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((211668545624883985794316933351593038413992681 : Int) * 1019341499034790648118692132363813681 + (50471497728479382516900000000000000 : Int) * 25483537475869766202967303309095342025000000) * (25483537475869766202967303309095342025000000 : Int) = (212930333068095970357239433351593038413992681 : Int) * 25483537475869766202967303309095342025000000 * 1019341499034790648118692132363813681 := rfl
  have hBridge21 : ((q11EdgeS003G007082F00U ^ 2) + (q11EdgeS003G007082Y ^ 2)) = N3.frac (212930333068095970357239433351593038413992681) (25483537475869766202967303309095342025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G007082F00LogArgument = N3.frac (212930333068095970357239433351593038413992681) (25483537475869766202967303309095342025000000) := rfl
  have hInt23 : (25483537475869766202967303309095342025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25483537475869766202967303309095342025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (212930333068095970357239433351593038413992681 : Int) * 25483537475869766202967303309095342025000000 = (212930333068095970357239433351593038413992681 : Int) * 25483537475869766202967303309095342025000000 := rfl
  have hBridge26 : ((q11EdgeS003G007082F00U ^ 2) + (q11EdgeS003G007082Y ^ 2)) = q11EdgeS003G007082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G007082F00AtanArgument_exact : q11EdgeS003G007082F00U / q11EdgeS003G007082Y = q11EdgeS003G007082F00AtanArgument := by
  have hBridge1 : q11EdgeS003G007082F00U = N3.frac (14548833136196317850541) (5048122173231326045000) := rfl
  have hBridge2 : q11EdgeS003G007082Y = N3.frac (224658624870000000) (1009624434646265209) := rfl
  have hInt3 : (5048122173231326045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1009624434646265209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (374431041450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (224658624870000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (14548833136196317850541 : Int) * 1009624434646265209 * (374431041450000000000 : Int) = (4849611045398772616847 : Int) * 5048122173231326045000 * (224658624870000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G007082F00U / q11EdgeS003G007082Y) = N3.frac (4849611045398772616847) (374431041450000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G007082F00AtanArgument = N3.frac (4849611045398772616847) (374431041450000000000) := rfl
  have hInt10 : (374431041450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (374431041450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4849611045398772616847 : Int) * 374431041450000000000 = (4849611045398772616847 : Int) * 374431041450000000000 := rfl
  have hBridge13 : (q11EdgeS003G007082F00U / q11EdgeS003G007082Y) = q11EdgeS003G007082F00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G007082F00LogK : Int := 3
def q11EdgeS003G007082F00LogDown : Rat := ((143548173831 : Rat) / 137438953472)
def q11EdgeS003G007082F00LogUp : Rat := ((1148385390649 : Rat) / 1099511627776)
def q11EdgeS003G007082F00LogY : Rat := ((6109220359 : Rat) / 280987127303)
theorem q11EdgeS003G007082F00LogK_exact : logRed q11EdgeS003G007082F00LogArgument = q11EdgeS003G007082F00LogK := by
  have hBridge1 : q11EdgeS003G007082F00LogArgument = N3.frac (212930333068095970357239433351593038413992681) (25483537475869766202967303309095342025000000) := rfl
  have hInt2 : (25483537475869766202967303309095342025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-9272254371312577338345135695873837460282279 : Int) * 212930333068095970357239433351593038413992681 + (77475280401914079948461648935723787073950308 : Int) * 25483537475869766202967303309095342025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G007082F00LogArgument.num = (212930333068095970357239433351593038413992681 : Int) ∧ q11EdgeS003G007082F00LogArgument.den = (25483537475869766202967303309095342025000000 : Nat) := N3.canonical hInt2 (-9272254371312577338345135695873837460282279) (77475280401914079948461648935723787073950308) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 147 ≤ 212930333068095970357239433351593038413992681 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (212930333068095970357239433351593038413992681 : Nat) < 2 ^ (147 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 212930333068095970357239433351593038413992681 = 147 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25483537475869766202967303309095342025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25483537475869766202967303309095342025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25483537475869766202967303309095342025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt13 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (25483537475869766202967303309095342025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (203868299806958129623738426472762736200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (212930333068095970357239433351593038413992681 : Int) * 1 * (203868299806958129623738426472762736200000000 : Int) = (212930333068095970357239433351593038413992681 : Int) * 25483537475869766202967303309095342025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS003G007082F00LogArgument / pow2z (3 : Int)) = N3.frac (212930333068095970357239433351593038413992681) (203868299806958129623738426472762736200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (203868299806958129623738426472762736200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 203868299806958129623738426472762736199999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (212930333068095970357239433351593038413992681 : Int) * 3 ≤ (4 : Int) * 203868299806958129623738426472762736200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 176682200023544607423235405836271829558021957 rfl
  have hBridge42 : (q11EdgeS003G007082F00LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (203868299806958129623738426472762736200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 203868299806958129623738426472762736199999999 rfl
  have hInt45 : (2 : Int) * 203868299806958129623738426472762736200000000 ≤ (212930333068095970357239433351593038413992681 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 231054399590371651824241447109253642841978043 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G007082F00LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (147 : Int) - 144 = 3 := rfl
  have he : (Nat.log2 q11EdgeS003G007082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G007082F00LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 212930333068095970357239433351593038413992681 : Int) - (Nat.log2 25483537475869766202967303309095342025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G007082F00LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS003G007082F00LogDown_exact : rdn (q11EdgeS003G007082F00LogArgument / pow2z q11EdgeS003G007082F00LogK) = q11EdgeS003G007082F00LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G007082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS003G007082F00LogK]
  have hBridge8 : pow2z q11EdgeS003G007082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G007082F00LogArgument = N3.frac (212930333068095970357239433351593038413992681) (25483537475869766202967303309095342025000000) := rfl
  have hInt10 : (25483537475869766202967303309095342025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (203868299806958129623738426472762736200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (212930333068095970357239433351593038413992681 : Int) * 1 * (203868299806958129623738426472762736200000000 : Int) = (212930333068095970357239433351593038413992681 : Int) * 25483537475869766202967303309095342025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS003G007082F00LogArgument / pow2z q11EdgeS003G007082F00LogK) = N3.frac (212930333068095970357239433351593038413992681) (203868299806958129623738426472762736200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (203868299806958129623738426472762736200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1148385390648 : Int) * 203868299806958129623738426472762736200000000 ≤ (212930333068095970357239433351593038413992681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 30845943938299451093465446424419004060307456 rfl
  have hInt18 : (212930333068095970357239433351593038413992681 : Int) * 1099511627776 < ((1148385390648 : Int)+1) * 203868299806958129623738426472762736200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 173022355868658678530272980048343732139692543 rfl
  have hBridge19 : (rdn (q11EdgeS003G007082F00LogArgument / pow2z q11EdgeS003G007082F00LogK)) = N3.frac (1148385390648) 1099511627776 := root129_rdn_cert (1148385390648 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G007082F00LogDown = N3.frac (143548173831) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1148385390648 : Int) * 137438953472 = (143548173831 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G007082F00LogArgument / pow2z q11EdgeS003G007082F00LogK)) = q11EdgeS003G007082F00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G007082F00LogUp_exact : rup (q11EdgeS003G007082F00LogArgument / pow2z q11EdgeS003G007082F00LogK) = q11EdgeS003G007082F00LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G007082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS003G007082F00LogK]
  have hBridge8 : pow2z q11EdgeS003G007082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G007082F00LogArgument = N3.frac (212930333068095970357239433351593038413992681) (25483537475869766202967303309095342025000000) := rfl
  have hInt10 : (25483537475869766202967303309095342025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (203868299806958129623738426472762736200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (212930333068095970357239433351593038413992681 : Int) * 1 * (203868299806958129623738426472762736200000000 : Int) = (212930333068095970357239433351593038413992681 : Int) * 25483537475869766202967303309095342025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS003G007082F00LogArgument / pow2z q11EdgeS003G007082F00LogK) = N3.frac (212930333068095970357239433351593038413992681) (203868299806958129623738426472762736200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (203868299806958129623738426472762736200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1148385390649 : Int)-1) * 203868299806958129623738426472762736200000000 < (212930333068095970357239433351593038413992681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30845943938299451093465446424419004060307455 rfl
  have hInt18 : (212930333068095970357239433351593038413992681 : Int) * 1099511627776 ≤ (1148385390649 : Int) * 203868299806958129623738426472762736200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 173022355868658678530272980048343732139692544 rfl
  have hBridge19 : (rup (q11EdgeS003G007082F00LogArgument / pow2z q11EdgeS003G007082F00LogK)) = N3.frac (1148385390649) 1099511627776 := root129_rup_cert (1148385390649 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G007082F00LogUp = N3.frac (1148385390649) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1148385390649 : Int) * 1099511627776 = (1148385390649 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G007082F00LogArgument / pow2z q11EdgeS003G007082F00LogK)) = q11EdgeS003G007082F00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G007082F00LogY_exact : logCoordinate q11EdgeS003G007082F00LogDown = q11EdgeS003G007082F00LogY := by
  have hBridge1 : q11EdgeS003G007082F00LogDown = N3.frac (143548173831) (137438953472) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((143548173831 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (6109220359 : Int) * 137438953472 * 1 := rfl
  have hBridge7 : (q11EdgeS003G007082F00LogDown - (1 : Rat)) = N3.frac (6109220359) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((143548173831 : Int) * 1 + (1 : Int) * 137438953472) * (137438953472 : Int) = (280987127303 : Int) * 137438953472 * 1 := rfl
  have hBridge13 : (q11EdgeS003G007082F00LogDown + (1 : Rat)) = N3.frac (280987127303) (137438953472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (280987127303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (280987127303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6109220359 : Int) * 137438953472 * (280987127303 : Int) = (6109220359 : Int) * 137438953472 * (280987127303 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G007082F00LogDown - (1 : Rat)) / (q11EdgeS003G007082F00LogDown + (1 : Rat))) = N3.frac (6109220359) (280987127303) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G007082F00LogDown = ((q11EdgeS003G007082F00LogDown - (1 : Rat)) / (q11EdgeS003G007082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G007082F00LogDown = N3.frac (6109220359) (280987127303) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G007082F00LogY = N3.frac (6109220359) (280987127303) := rfl
  have hInt23 : (280987127303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (280987127303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6109220359 : Int) * 280987127303 = (6109220359 : Int) * 280987127303 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G007082F00LogDown = q11EdgeS003G007082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G007082F00LogH0 : Rat := ((966592103898908126211081278483605096968796552583353224802172487890527183006958412668033854196675562128282692703425412 : Rat) / 966439777394306036846725904612683260786104951787089968505131503044403663645285241339537098964533850774663266658935435)
def q11EdgeS003G007082F00LogH1 : Rat := ((4081350527218211521605527793587099351553988747446029358808399220714277686627582614862539059017 : Rat) / 12240578631096175310057042989254627677226962339930010072679759830702916712873798117744839118715)
def q11EdgeS003G007082F00LogH2 : Rat := ((31017426743509396742676630496183815443889099620472034480333884249400352 : Rat) / 155034766499389617630986084550056816629600378718569231379643106770550635)
def q11EdgeS003G007082F00LogH3 : Rat := ((56123909360048580091172948135587359622000626445 : Rat) / 392722918546666701798994907153364916528762734303)
def q11EdgeS003G007082F00LogH4 : Rat := ((78984302360951726308348 : Rat) / 710583891389930952484281)
def q11EdgeS003G007082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G007082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G007082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G007082F00LogP1 : Rat := ((37322573394820088881 : Rat) / 78953765709992328053809)
def q11EdgeS003G007082F00LogP2 : Rat := ((1392974484811732334138124210000739832161 : Rat) / 6233697119788360346015792177037538357599408481)
def q11EdgeS003G007082F00LogP3 : Rat := ((51989392446497581199663877626815733562946679862563042301841 : Rat) / 492173861902824182955511379523989894062223424503394385332200338954129)
def q11EdgeS003G007082F00LogP4 : Rat := ((1940377915336511115243247694592703745396122828609962065013541982971626449929921 : Rat) / 38858979781257699397006485680173421197545912190254000230729396287945767342456501961094727361)
def q11EdgeS003G007082F00LogP5 : Rat := ((72419897158834936659868336383301379519109844039160607443277018838708231291722864869194905441308401 : Rat) / 3068062785378749323322939379722804002495571275514571328587719057283821154429476956633451107823916986586232592568049)
def q11EdgeS003G007082F00LogP6 : Rat := ((2702896926955939751442401221511543554715338795115048291569488970218645931889706201673989256836815017085546411751989281 : Rat) / 242235110340340249673860359108803580705048401530780538915856642605019528039735745629369678667353923416008766394959687532568197501566148641)
theorem q11EdgeS003G007082F00LogH6_exact : hsum (q11EdgeS003G007082F00LogY ^ 2) 6 0 = q11EdgeS003G007082F00LogH6 := by
  have hBridge1 : q11EdgeS003G007082F00LogY = N3.frac (6109220359) (280987127303) := rfl
  have hInt2 : (280987127303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (280987127303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (78953765709992328053809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6109220359 : Int) * (6109220359 : Int) * (78953765709992328053809 : Int) = (37322573394820088881 : Int) * 280987127303 * 280987127303 := rfl
  have hBridge6 : (q11EdgeS003G007082F00LogY * q11EdgeS003G007082F00LogY) = N3.frac (37322573394820088881) (78953765709992328053809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082F00LogY ^ 2) = (q11EdgeS003G007082F00LogY * q11EdgeS003G007082F00LogY) := pow_two q11EdgeS003G007082F00LogY
  have hBridge8 : (q11EdgeS003G007082F00LogY ^ 2) = N3.frac (37322573394820088881) (78953765709992328053809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G007082F00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G007082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G007082F00LogH5_exact : hsum (q11EdgeS003G007082F00LogY ^ 2) 5 1 = q11EdgeS003G007082F00LogH5 := by
  have hBridge1 : q11EdgeS003G007082F00LogY = N3.frac (6109220359) (280987127303) := rfl
  have hInt2 : (280987127303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (280987127303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (78953765709992328053809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6109220359 : Int) * (6109220359 : Int) * (78953765709992328053809 : Int) = (37322573394820088881 : Int) * 280987127303 * 280987127303 := rfl
  have hBridge6 : (q11EdgeS003G007082F00LogY * q11EdgeS003G007082F00LogY) = N3.frac (37322573394820088881) (78953765709992328053809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082F00LogY ^ 2) = (q11EdgeS003G007082F00LogY * q11EdgeS003G007082F00LogY) := pow_two q11EdgeS003G007082F00LogY
  have hBridge8 : (q11EdgeS003G007082F00LogY ^ 2) = N3.frac (37322573394820088881) (78953765709992328053809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G007082F00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G007082F00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (78953765709992328053809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (37322573394820088881 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 78953765709992328053809 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G007082F00LogY ^ 2) * q11EdgeS003G007082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G007082F00LogY ^ 2) * q11EdgeS003G007082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G007082F00LogY ^ 2) * q11EdgeS003G007082F00LogH6)) = q11EdgeS003G007082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G007082F00LogY ^ 2) 5 0 q11EdgeS003G007082F00LogH6 q11EdgeS003G007082F00LogH5 q11EdgeS003G007082F00LogH6_exact hBridge32
theorem q11EdgeS003G007082F00LogH4_exact : hsum (q11EdgeS003G007082F00LogY ^ 2) 4 2 = q11EdgeS003G007082F00LogH4 := by
  have hBridge1 : q11EdgeS003G007082F00LogY = N3.frac (6109220359) (280987127303) := rfl
  have hInt2 : (280987127303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (280987127303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (78953765709992328053809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6109220359 : Int) * (6109220359 : Int) * (78953765709992328053809 : Int) = (37322573394820088881 : Int) * 280987127303 * 280987127303 := rfl
  have hBridge6 : (q11EdgeS003G007082F00LogY * q11EdgeS003G007082F00LogY) = N3.frac (37322573394820088881) (78953765709992328053809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082F00LogY ^ 2) = (q11EdgeS003G007082F00LogY * q11EdgeS003G007082F00LogY) := pow_two q11EdgeS003G007082F00LogY
  have hBridge8 : (q11EdgeS003G007082F00LogY ^ 2) = N3.frac (37322573394820088881) (78953765709992328053809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G007082F00LogH4 = N3.frac (78984302360951726308348) (710583891389930952484281) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G007082F00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (78953765709992328053809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (78953765709992328053809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (37322573394820088881 : Int) * (1 : Int) * (78953765709992328053809 : Int) = (3392961217710917171 : Int) * 78953765709992328053809 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G007082F00LogY ^ 2) * q11EdgeS003G007082F00LogH5) = N3.frac (3392961217710917171) (78953765709992328053809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (78953765709992328053809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (710583891389930952484281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 78953765709992328053809 + (3392961217710917171 : Int) * 9) * (710583891389930952484281 : Int) = (78984302360951726308348 : Int) * 9 * 78953765709992328053809 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G007082F00LogY ^ 2) * q11EdgeS003G007082F00LogH5)) = N3.frac (78984302360951726308348) (710583891389930952484281) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (710583891389930952484281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (710583891389930952484281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (78984302360951726308348 : Int) * 710583891389930952484281 = (78984302360951726308348 : Int) * 710583891389930952484281 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G007082F00LogY ^ 2) * q11EdgeS003G007082F00LogH5)) = q11EdgeS003G007082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G007082F00LogY ^ 2) 4 1 q11EdgeS003G007082F00LogH5 q11EdgeS003G007082F00LogH4 q11EdgeS003G007082F00LogH5_exact hBridge32
theorem q11EdgeS003G007082F00LogH3_exact : hsum (q11EdgeS003G007082F00LogY ^ 2) 3 3 = q11EdgeS003G007082F00LogH3 := by
  have hBridge1 : q11EdgeS003G007082F00LogY = N3.frac (6109220359) (280987127303) := rfl
  have hInt2 : (280987127303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (280987127303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (78953765709992328053809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6109220359 : Int) * (6109220359 : Int) * (78953765709992328053809 : Int) = (37322573394820088881 : Int) * 280987127303 * 280987127303 := rfl
  have hBridge6 : (q11EdgeS003G007082F00LogY * q11EdgeS003G007082F00LogY) = N3.frac (37322573394820088881) (78953765709992328053809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082F00LogY ^ 2) = (q11EdgeS003G007082F00LogY * q11EdgeS003G007082F00LogY) := pow_two q11EdgeS003G007082F00LogY
  have hBridge8 : (q11EdgeS003G007082F00LogY ^ 2) = N3.frac (37322573394820088881) (78953765709992328053809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G007082F00LogH3 = N3.frac (56123909360048580091172948135587359622000626445) (392722918546666701798994907153364916528762734303) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G007082F00LogH4 = N3.frac (78984302360951726308348) (710583891389930952484281) := rfl
  have hInt19 : (78953765709992328053809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (710583891389930952484281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (56103274078095243114142129593337845218394676329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (37322573394820088881 : Int) * (78984302360951726308348 : Int) * (56103274078095243114142129593337845218394676329 : Int) = (2947897421905282432974077464216343372278588 : Int) * 78953765709992328053809 * 710583891389930952484281 := rfl
  have hBridge23 : ((q11EdgeS003G007082F00LogY ^ 2) * q11EdgeS003G007082F00LogH4) = N3.frac (2947897421905282432974077464216343372278588) (56103274078095243114142129593337845218394676329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (56103274078095243114142129593337845218394676329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (392722918546666701798994907153364916528762734303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 56103274078095243114142129593337845218394676329 + (2947897421905282432974077464216343372278588 : Int) * 7) * (392722918546666701798994907153364916528762734303 : Int) = (56123909360048580091172948135587359622000626445 : Int) * 7 * 56103274078095243114142129593337845218394676329 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G007082F00LogY ^ 2) * q11EdgeS003G007082F00LogH4)) = N3.frac (56123909360048580091172948135587359622000626445) (392722918546666701798994907153364916528762734303) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (392722918546666701798994907153364916528762734303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (392722918546666701798994907153364916528762734303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (56123909360048580091172948135587359622000626445 : Int) * 392722918546666701798994907153364916528762734303 = (56123909360048580091172948135587359622000626445 : Int) * 392722918546666701798994907153364916528762734303 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G007082F00LogY ^ 2) * q11EdgeS003G007082F00LogH4)) = q11EdgeS003G007082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G007082F00LogY ^ 2) 3 2 q11EdgeS003G007082F00LogH4 q11EdgeS003G007082F00LogH3 q11EdgeS003G007082F00LogH4_exact hBridge32
theorem q11EdgeS003G007082F00LogH2_exact : hsum (q11EdgeS003G007082F00LogY ^ 2) 2 4 = q11EdgeS003G007082F00LogH2 := by
  have hBridge1 : q11EdgeS003G007082F00LogY = N3.frac (6109220359) (280987127303) := rfl
  have hInt2 : (280987127303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (280987127303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (78953765709992328053809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6109220359 : Int) * (6109220359 : Int) * (78953765709992328053809 : Int) = (37322573394820088881 : Int) * 280987127303 * 280987127303 := rfl
  have hBridge6 : (q11EdgeS003G007082F00LogY * q11EdgeS003G007082F00LogY) = N3.frac (37322573394820088881) (78953765709992328053809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082F00LogY ^ 2) = (q11EdgeS003G007082F00LogY * q11EdgeS003G007082F00LogY) := pow_two q11EdgeS003G007082F00LogY
  have hBridge8 : (q11EdgeS003G007082F00LogY ^ 2) = N3.frac (37322573394820088881) (78953765709992328053809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G007082F00LogH2 = N3.frac (31017426743509396742676630496183815443889099620472034480333884249400352) (155034766499389617630986084550056816629600378718569231379643106770550635) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G007082F00LogH3 = N3.frac (56123909360048580091172948135587359622000626445) (392722918546666701798994907153364916528762734303) := rfl
  have hInt19 : (78953765709992328053809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (392722918546666701798994907153364916528762734303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (31006953299877923526197216910011363325920075743713846275928621354110127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (37322573394820088881 : Int) * (56123909360048580091172948135587359622000626445 : Int) * (31006953299877923526197216910011363325920075743713846275928621354110127 : Int) = (2094688726294643295882717234490423593804775351637640881052579058045 : Int) * 78953765709992328053809 * 392722918546666701798994907153364916528762734303 := rfl
  have hBridge23 : ((q11EdgeS003G007082F00LogY ^ 2) * q11EdgeS003G007082F00LogH3) = N3.frac (2094688726294643295882717234490423593804775351637640881052579058045) (31006953299877923526197216910011363325920075743713846275928621354110127) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (31006953299877923526197216910011363325920075743713846275928621354110127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (155034766499389617630986084550056816629600378718569231379643106770550635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 31006953299877923526197216910011363325920075743713846275928621354110127 + (2094688726294643295882717234490423593804775351637640881052579058045 : Int) * 5) * (155034766499389617630986084550056816629600378718569231379643106770550635 : Int) = (31017426743509396742676630496183815443889099620472034480333884249400352 : Int) * 5 * 31006953299877923526197216910011363325920075743713846275928621354110127 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G007082F00LogY ^ 2) * q11EdgeS003G007082F00LogH3)) = N3.frac (31017426743509396742676630496183815443889099620472034480333884249400352) (155034766499389617630986084550056816629600378718569231379643106770550635) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (155034766499389617630986084550056816629600378718569231379643106770550635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (155034766499389617630986084550056816629600378718569231379643106770550635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (31017426743509396742676630496183815443889099620472034480333884249400352 : Int) * 155034766499389617630986084550056816629600378718569231379643106770550635 = (31017426743509396742676630496183815443889099620472034480333884249400352 : Int) * 155034766499389617630986084550056816629600378718569231379643106770550635 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G007082F00LogY ^ 2) * q11EdgeS003G007082F00LogH3)) = q11EdgeS003G007082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G007082F00LogY ^ 2) 2 3 q11EdgeS003G007082F00LogH3 q11EdgeS003G007082F00LogH2 q11EdgeS003G007082F00LogH3_exact hBridge32
theorem q11EdgeS003G007082F00LogH1_exact : hsum (q11EdgeS003G007082F00LogY ^ 2) 1 5 = q11EdgeS003G007082F00LogH1 := by
  have hBridge1 : q11EdgeS003G007082F00LogY = N3.frac (6109220359) (280987127303) := rfl
  have hInt2 : (280987127303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (280987127303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (78953765709992328053809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6109220359 : Int) * (6109220359 : Int) * (78953765709992328053809 : Int) = (37322573394820088881 : Int) * 280987127303 * 280987127303 := rfl
  have hBridge6 : (q11EdgeS003G007082F00LogY * q11EdgeS003G007082F00LogY) = N3.frac (37322573394820088881) (78953765709992328053809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082F00LogY ^ 2) = (q11EdgeS003G007082F00LogY * q11EdgeS003G007082F00LogY) := pow_two q11EdgeS003G007082F00LogY
  have hBridge8 : (q11EdgeS003G007082F00LogY ^ 2) = N3.frac (37322573394820088881) (78953765709992328053809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G007082F00LogH1 = N3.frac (4081350527218211521605527793587099351553988747446029358808399220714277686627582614862539059017) (12240578631096175310057042989254627677226962339930010072679759830702916712873798117744839118715) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G007082F00LogH2 = N3.frac (31017426743509396742676630496183815443889099620472034480333884249400352) (155034766499389617630986084550056816629600378718569231379643106770550635) := rfl
  have hInt19 : (78953765709992328053809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (155034766499389617630986084550056816629600378718569231379643106770550635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12240578631096175310057042989254627677226962339930010072679759830702916712873798117744839118715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (37322573394820088881 : Int) * (31017426743509396742676630496183815443889099620472034480333884249400352 : Int) * (12240578631096175310057042989254627677226962339930010072679759830702916712873798117744839118715 : Int) = (1157650186153084919846797168890125811667967469359334581812610479972115669649908947592686112 : Int) * 78953765709992328053809 * 155034766499389617630986084550056816629600378718569231379643106770550635 := rfl
  have hBridge23 : ((q11EdgeS003G007082F00LogY ^ 2) * q11EdgeS003G007082F00LogH2) = N3.frac (1157650186153084919846797168890125811667967469359334581812610479972115669649908947592686112) (12240578631096175310057042989254627677226962339930010072679759830702916712873798117744839118715) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12240578631096175310057042989254627677226962339930010072679759830702916712873798117744839118715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (12240578631096175310057042989254627677226962339930010072679759830702916712873798117744839118715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 12240578631096175310057042989254627677226962339930010072679759830702916712873798117744839118715 + (1157650186153084919846797168890125811667967469359334581812610479972115669649908947592686112 : Int) * 3) * (12240578631096175310057042989254627677226962339930010072679759830702916712873798117744839118715 : Int) = (4081350527218211521605527793587099351553988747446029358808399220714277686627582614862539059017 : Int) * 3 * 12240578631096175310057042989254627677226962339930010072679759830702916712873798117744839118715 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G007082F00LogY ^ 2) * q11EdgeS003G007082F00LogH2)) = N3.frac (4081350527218211521605527793587099351553988747446029358808399220714277686627582614862539059017) (12240578631096175310057042989254627677226962339930010072679759830702916712873798117744839118715) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (12240578631096175310057042989254627677226962339930010072679759830702916712873798117744839118715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12240578631096175310057042989254627677226962339930010072679759830702916712873798117744839118715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4081350527218211521605527793587099351553988747446029358808399220714277686627582614862539059017 : Int) * 12240578631096175310057042989254627677226962339930010072679759830702916712873798117744839118715 = (4081350527218211521605527793587099351553988747446029358808399220714277686627582614862539059017 : Int) * 12240578631096175310057042989254627677226962339930010072679759830702916712873798117744839118715 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G007082F00LogY ^ 2) * q11EdgeS003G007082F00LogH2)) = q11EdgeS003G007082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G007082F00LogY ^ 2) 1 4 q11EdgeS003G007082F00LogH2 q11EdgeS003G007082F00LogH1 q11EdgeS003G007082F00LogH2_exact hBridge32
theorem q11EdgeS003G007082F00LogH0_exact : hsum (q11EdgeS003G007082F00LogY ^ 2) 0 6 = q11EdgeS003G007082F00LogH0 := by
  have hBridge1 : q11EdgeS003G007082F00LogY = N3.frac (6109220359) (280987127303) := rfl
  have hInt2 : (280987127303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (280987127303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (78953765709992328053809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6109220359 : Int) * (6109220359 : Int) * (78953765709992328053809 : Int) = (37322573394820088881 : Int) * 280987127303 * 280987127303 := rfl
  have hBridge6 : (q11EdgeS003G007082F00LogY * q11EdgeS003G007082F00LogY) = N3.frac (37322573394820088881) (78953765709992328053809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082F00LogY ^ 2) = (q11EdgeS003G007082F00LogY * q11EdgeS003G007082F00LogY) := pow_two q11EdgeS003G007082F00LogY
  have hBridge8 : (q11EdgeS003G007082F00LogY ^ 2) = N3.frac (37322573394820088881) (78953765709992328053809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G007082F00LogH0 = N3.frac (966592103898908126211081278483605096968796552583353224802172487890527183006958412668033854196675562128282692703425412) (966439777394306036846725904612683260786104951787089968505131503044403663645285241339537098964533850774663266658935435) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G007082F00LogH1 = N3.frac (4081350527218211521605527793587099351553988747446029358808399220714277686627582614862539059017) (12240578631096175310057042989254627677226962339930010072679759830702916712873798117744839118715) := rfl
  have hInt19 : (78953765709992328053809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (12240578631096175310057042989254627677226962339930010072679759830702916712873798117744839118715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (966439777394306036846725904612683260786104951787089968505131503044403663645285241339537098964533850774663266658935435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (37322573394820088881 : Int) * (4081350527218211521605527793587099351553988747446029358808399220714277686627582614862539059017 : Int) * (966439777394306036846725904612683260786104951787089968505131503044403663645285241339537098964533850774663266658935435 : Int) = (152326504602089364355373870921836182691600796263256297040984846123519361673171328496755232141711353619426044489977 : Int) * 78953765709992328053809 * 12240578631096175310057042989254627677226962339930010072679759830702916712873798117744839118715 := rfl
  have hBridge23 : ((q11EdgeS003G007082F00LogY ^ 2) * q11EdgeS003G007082F00LogH1) = N3.frac (152326504602089364355373870921836182691600796263256297040984846123519361673171328496755232141711353619426044489977) (966439777394306036846725904612683260786104951787089968505131503044403663645285241339537098964533850774663266658935435) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (966439777394306036846725904612683260786104951787089968505131503044403663645285241339537098964533850774663266658935435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (966439777394306036846725904612683260786104951787089968505131503044403663645285241339537098964533850774663266658935435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 966439777394306036846725904612683260786104951787089968505131503044403663645285241339537098964533850774663266658935435 + (152326504602089364355373870921836182691600796263256297040984846123519361673171328496755232141711353619426044489977 : Int) * 1) * (966439777394306036846725904612683260786104951787089968505131503044403663645285241339537098964533850774663266658935435 : Int) = (966592103898908126211081278483605096968796552583353224802172487890527183006958412668033854196675562128282692703425412 : Int) * 1 * 966439777394306036846725904612683260786104951787089968505131503044403663645285241339537098964533850774663266658935435 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G007082F00LogY ^ 2) * q11EdgeS003G007082F00LogH1)) = N3.frac (966592103898908126211081278483605096968796552583353224802172487890527183006958412668033854196675562128282692703425412) (966439777394306036846725904612683260786104951787089968505131503044403663645285241339537098964533850774663266658935435) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (966439777394306036846725904612683260786104951787089968505131503044403663645285241339537098964533850774663266658935435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (966439777394306036846725904612683260786104951787089968505131503044403663645285241339537098964533850774663266658935435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (966592103898908126211081278483605096968796552583353224802172487890527183006958412668033854196675562128282692703425412 : Int) * 966439777394306036846725904612683260786104951787089968505131503044403663645285241339537098964533850774663266658935435 = (966592103898908126211081278483605096968796552583353224802172487890527183006958412668033854196675562128282692703425412 : Int) * 966439777394306036846725904612683260786104951787089968505131503044403663645285241339537098964533850774663266658935435 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G007082F00LogY ^ 2) * q11EdgeS003G007082F00LogH1)) = q11EdgeS003G007082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G007082F00LogY ^ 2) 0 5 q11EdgeS003G007082F00LogH1 q11EdgeS003G007082F00LogH0 q11EdgeS003G007082F00LogH1_exact hBridge32
theorem q11EdgeS003G007082F00LogP0_exact : (q11EdgeS003G007082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G007082F00LogP0 := by
  have hBridge1 : q11EdgeS003G007082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G007082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G007082F00LogP1_exact : (q11EdgeS003G007082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G007082F00LogP1 := by
  have hBridge1 : q11EdgeS003G007082F00LogP1 = N3.frac (37322573394820088881) (78953765709992328053809) := rfl
  have hBridge2 : q11EdgeS003G007082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G007082F00LogY = N3.frac (6109220359) (280987127303) := rfl
  have hInt4 : (280987127303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (280987127303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (78953765709992328053809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (6109220359 : Int) * (6109220359 : Int) * (78953765709992328053809 : Int) = (37322573394820088881 : Int) * 280987127303 * 280987127303 := rfl
  have hBridge8 : (q11EdgeS003G007082F00LogY * q11EdgeS003G007082F00LogY) = N3.frac (37322573394820088881) (78953765709992328053809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G007082F00LogY ^ 2) = (q11EdgeS003G007082F00LogY * q11EdgeS003G007082F00LogY) := pow_two q11EdgeS003G007082F00LogY
  have hBridge10 : (q11EdgeS003G007082F00LogY ^ 2) = N3.frac (37322573394820088881) (78953765709992328053809) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (78953765709992328053809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (78953765709992328053809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (37322573394820088881 : Int) * (78953765709992328053809 : Int) = (37322573394820088881 : Int) * 1 * 78953765709992328053809 := rfl
  have hBridge15 : (q11EdgeS003G007082F00LogP0 * (q11EdgeS003G007082F00LogY ^ 2)) = N3.frac (37322573394820088881) (78953765709992328053809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (78953765709992328053809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (78953765709992328053809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (37322573394820088881 : Int) * 78953765709992328053809 = (37322573394820088881 : Int) * 78953765709992328053809 := rfl
  have hBridge19 : (q11EdgeS003G007082F00LogP0 * (q11EdgeS003G007082F00LogY ^ 2)) = q11EdgeS003G007082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G007082F00LogY ^ 2) 0 q11EdgeS003G007082F00LogP0 q11EdgeS003G007082F00LogP1 q11EdgeS003G007082F00LogP0_exact hBridge19
theorem q11EdgeS003G007082F00LogP2_exact : (q11EdgeS003G007082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G007082F00LogP2 := by
  have hBridge1 : q11EdgeS003G007082F00LogP2 = N3.frac (1392974484811732334138124210000739832161) (6233697119788360346015792177037538357599408481) := rfl
  have hBridge2 : q11EdgeS003G007082F00LogP1 = N3.frac (37322573394820088881) (78953765709992328053809) := rfl
  have hBridge3 : q11EdgeS003G007082F00LogY = N3.frac (6109220359) (280987127303) := rfl
  have hInt4 : (280987127303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (280987127303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (78953765709992328053809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (6109220359 : Int) * (6109220359 : Int) * (78953765709992328053809 : Int) = (37322573394820088881 : Int) * 280987127303 * 280987127303 := rfl
  have hBridge8 : (q11EdgeS003G007082F00LogY * q11EdgeS003G007082F00LogY) = N3.frac (37322573394820088881) (78953765709992328053809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G007082F00LogY ^ 2) = (q11EdgeS003G007082F00LogY * q11EdgeS003G007082F00LogY) := pow_two q11EdgeS003G007082F00LogY
  have hBridge10 : (q11EdgeS003G007082F00LogY ^ 2) = N3.frac (37322573394820088881) (78953765709992328053809) := hBridge9.trans hBridge8
  have hInt11 : (78953765709992328053809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (78953765709992328053809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6233697119788360346015792177037538357599408481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (37322573394820088881 : Int) * (37322573394820088881 : Int) * (6233697119788360346015792177037538357599408481 : Int) = (1392974484811732334138124210000739832161 : Int) * 78953765709992328053809 * 78953765709992328053809 := rfl
  have hBridge15 : (q11EdgeS003G007082F00LogP1 * (q11EdgeS003G007082F00LogY ^ 2)) = N3.frac (1392974484811732334138124210000739832161) (6233697119788360346015792177037538357599408481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6233697119788360346015792177037538357599408481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6233697119788360346015792177037538357599408481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1392974484811732334138124210000739832161 : Int) * 6233697119788360346015792177037538357599408481 = (1392974484811732334138124210000739832161 : Int) * 6233697119788360346015792177037538357599408481 := rfl
  have hBridge19 : (q11EdgeS003G007082F00LogP1 * (q11EdgeS003G007082F00LogY ^ 2)) = q11EdgeS003G007082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G007082F00LogY ^ 2) 1 q11EdgeS003G007082F00LogP1 q11EdgeS003G007082F00LogP2 q11EdgeS003G007082F00LogP1_exact hBridge19
theorem q11EdgeS003G007082F00LogP3_exact : (q11EdgeS003G007082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G007082F00LogP3 := by
  have hBridge1 : q11EdgeS003G007082F00LogP3 = N3.frac (51989392446497581199663877626815733562946679862563042301841) (492173861902824182955511379523989894062223424503394385332200338954129) := rfl
  have hBridge2 : q11EdgeS003G007082F00LogP2 = N3.frac (1392974484811732334138124210000739832161) (6233697119788360346015792177037538357599408481) := rfl
  have hBridge3 : q11EdgeS003G007082F00LogY = N3.frac (6109220359) (280987127303) := rfl
  have hInt4 : (280987127303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (280987127303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (78953765709992328053809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (6109220359 : Int) * (6109220359 : Int) * (78953765709992328053809 : Int) = (37322573394820088881 : Int) * 280987127303 * 280987127303 := rfl
  have hBridge8 : (q11EdgeS003G007082F00LogY * q11EdgeS003G007082F00LogY) = N3.frac (37322573394820088881) (78953765709992328053809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G007082F00LogY ^ 2) = (q11EdgeS003G007082F00LogY * q11EdgeS003G007082F00LogY) := pow_two q11EdgeS003G007082F00LogY
  have hBridge10 : (q11EdgeS003G007082F00LogY ^ 2) = N3.frac (37322573394820088881) (78953765709992328053809) := hBridge9.trans hBridge8
  have hInt11 : (6233697119788360346015792177037538357599408481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (78953765709992328053809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (492173861902824182955511379523989894062223424503394385332200338954129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1392974484811732334138124210000739832161 : Int) * (37322573394820088881 : Int) * (492173861902824182955511379523989894062223424503394385332200338954129 : Int) = (51989392446497581199663877626815733562946679862563042301841 : Int) * 6233697119788360346015792177037538357599408481 * 78953765709992328053809 := rfl
  have hBridge15 : (q11EdgeS003G007082F00LogP2 * (q11EdgeS003G007082F00LogY ^ 2)) = N3.frac (51989392446497581199663877626815733562946679862563042301841) (492173861902824182955511379523989894062223424503394385332200338954129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (492173861902824182955511379523989894062223424503394385332200338954129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (492173861902824182955511379523989894062223424503394385332200338954129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (51989392446497581199663877626815733562946679862563042301841 : Int) * 492173861902824182955511379523989894062223424503394385332200338954129 = (51989392446497581199663877626815733562946679862563042301841 : Int) * 492173861902824182955511379523989894062223424503394385332200338954129 := rfl
  have hBridge19 : (q11EdgeS003G007082F00LogP2 * (q11EdgeS003G007082F00LogY ^ 2)) = q11EdgeS003G007082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G007082F00LogY ^ 2) 2 q11EdgeS003G007082F00LogP2 q11EdgeS003G007082F00LogP3 q11EdgeS003G007082F00LogP2_exact hBridge19
theorem q11EdgeS003G007082F00LogP4_exact : (q11EdgeS003G007082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G007082F00LogP4 := by
  have hBridge1 : q11EdgeS003G007082F00LogP4 = N3.frac (1940377915336511115243247694592703745396122828609962065013541982971626449929921) (38858979781257699397006485680173421197545912190254000230729396287945767342456501961094727361) := rfl
  have hBridge2 : q11EdgeS003G007082F00LogP3 = N3.frac (51989392446497581199663877626815733562946679862563042301841) (492173861902824182955511379523989894062223424503394385332200338954129) := rfl
  have hBridge3 : q11EdgeS003G007082F00LogY = N3.frac (6109220359) (280987127303) := rfl
  have hInt4 : (280987127303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (280987127303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (78953765709992328053809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (6109220359 : Int) * (6109220359 : Int) * (78953765709992328053809 : Int) = (37322573394820088881 : Int) * 280987127303 * 280987127303 := rfl
  have hBridge8 : (q11EdgeS003G007082F00LogY * q11EdgeS003G007082F00LogY) = N3.frac (37322573394820088881) (78953765709992328053809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G007082F00LogY ^ 2) = (q11EdgeS003G007082F00LogY * q11EdgeS003G007082F00LogY) := pow_two q11EdgeS003G007082F00LogY
  have hBridge10 : (q11EdgeS003G007082F00LogY ^ 2) = N3.frac (37322573394820088881) (78953765709992328053809) := hBridge9.trans hBridge8
  have hInt11 : (492173861902824182955511379523989894062223424503394385332200338954129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (78953765709992328053809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (38858979781257699397006485680173421197545912190254000230729396287945767342456501961094727361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (51989392446497581199663877626815733562946679862563042301841 : Int) * (37322573394820088881 : Int) * (38858979781257699397006485680173421197545912190254000230729396287945767342456501961094727361 : Int) = (1940377915336511115243247694592703745396122828609962065013541982971626449929921 : Int) * 492173861902824182955511379523989894062223424503394385332200338954129 * 78953765709992328053809 := rfl
  have hBridge15 : (q11EdgeS003G007082F00LogP3 * (q11EdgeS003G007082F00LogY ^ 2)) = N3.frac (1940377915336511115243247694592703745396122828609962065013541982971626449929921) (38858979781257699397006485680173421197545912190254000230729396287945767342456501961094727361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (38858979781257699397006485680173421197545912190254000230729396287945767342456501961094727361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (38858979781257699397006485680173421197545912190254000230729396287945767342456501961094727361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1940377915336511115243247694592703745396122828609962065013541982971626449929921 : Int) * 38858979781257699397006485680173421197545912190254000230729396287945767342456501961094727361 = (1940377915336511115243247694592703745396122828609962065013541982971626449929921 : Int) * 38858979781257699397006485680173421197545912190254000230729396287945767342456501961094727361 := rfl
  have hBridge19 : (q11EdgeS003G007082F00LogP3 * (q11EdgeS003G007082F00LogY ^ 2)) = q11EdgeS003G007082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G007082F00LogY ^ 2) 3 q11EdgeS003G007082F00LogP3 q11EdgeS003G007082F00LogP4 q11EdgeS003G007082F00LogP3_exact hBridge19
theorem q11EdgeS003G007082F00LogP5_exact : (q11EdgeS003G007082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G007082F00LogP5 := by
  have hBridge1 : q11EdgeS003G007082F00LogP5 = N3.frac (72419897158834936659868336383301379519109844039160607443277018838708231291722864869194905441308401) (3068062785378749323322939379722804002495571275514571328587719057283821154429476956633451107823916986586232592568049) := rfl
  have hBridge2 : q11EdgeS003G007082F00LogP4 = N3.frac (1940377915336511115243247694592703745396122828609962065013541982971626449929921) (38858979781257699397006485680173421197545912190254000230729396287945767342456501961094727361) := rfl
  have hBridge3 : q11EdgeS003G007082F00LogY = N3.frac (6109220359) (280987127303) := rfl
  have hInt4 : (280987127303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (280987127303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (78953765709992328053809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (6109220359 : Int) * (6109220359 : Int) * (78953765709992328053809 : Int) = (37322573394820088881 : Int) * 280987127303 * 280987127303 := rfl
  have hBridge8 : (q11EdgeS003G007082F00LogY * q11EdgeS003G007082F00LogY) = N3.frac (37322573394820088881) (78953765709992328053809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G007082F00LogY ^ 2) = (q11EdgeS003G007082F00LogY * q11EdgeS003G007082F00LogY) := pow_two q11EdgeS003G007082F00LogY
  have hBridge10 : (q11EdgeS003G007082F00LogY ^ 2) = N3.frac (37322573394820088881) (78953765709992328053809) := hBridge9.trans hBridge8
  have hInt11 : (38858979781257699397006485680173421197545912190254000230729396287945767342456501961094727361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (78953765709992328053809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3068062785378749323322939379722804002495571275514571328587719057283821154429476956633451107823916986586232592568049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1940377915336511115243247694592703745396122828609962065013541982971626449929921 : Int) * (37322573394820088881 : Int) * (3068062785378749323322939379722804002495571275514571328587719057283821154429476956633451107823916986586232592568049 : Int) = (72419897158834936659868336383301379519109844039160607443277018838708231291722864869194905441308401 : Int) * 38858979781257699397006485680173421197545912190254000230729396287945767342456501961094727361 * 78953765709992328053809 := rfl
  have hBridge15 : (q11EdgeS003G007082F00LogP4 * (q11EdgeS003G007082F00LogY ^ 2)) = N3.frac (72419897158834936659868336383301379519109844039160607443277018838708231291722864869194905441308401) (3068062785378749323322939379722804002495571275514571328587719057283821154429476956633451107823916986586232592568049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3068062785378749323322939379722804002495571275514571328587719057283821154429476956633451107823916986586232592568049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3068062785378749323322939379722804002495571275514571328587719057283821154429476956633451107823916986586232592568049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (72419897158834936659868336383301379519109844039160607443277018838708231291722864869194905441308401 : Int) * 3068062785378749323322939379722804002495571275514571328587719057283821154429476956633451107823916986586232592568049 = (72419897158834936659868336383301379519109844039160607443277018838708231291722864869194905441308401 : Int) * 3068062785378749323322939379722804002495571275514571328587719057283821154429476956633451107823916986586232592568049 := rfl
  have hBridge19 : (q11EdgeS003G007082F00LogP4 * (q11EdgeS003G007082F00LogY ^ 2)) = q11EdgeS003G007082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G007082F00LogY ^ 2) 4 q11EdgeS003G007082F00LogP4 q11EdgeS003G007082F00LogP5 q11EdgeS003G007082F00LogP4_exact hBridge19
theorem q11EdgeS003G007082F00LogP6_exact : (q11EdgeS003G007082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G007082F00LogP6 := by
  have hBridge1 : q11EdgeS003G007082F00LogP6 = N3.frac (2702896926955939751442401221511543554715338795115048291569488970218645931889706201673989256836815017085546411751989281) (242235110340340249673860359108803580705048401530780538915856642605019528039735745629369678667353923416008766394959687532568197501566148641) := rfl
  have hBridge2 : q11EdgeS003G007082F00LogP5 = N3.frac (72419897158834936659868336383301379519109844039160607443277018838708231291722864869194905441308401) (3068062785378749323322939379722804002495571275514571328587719057283821154429476956633451107823916986586232592568049) := rfl
  have hBridge3 : q11EdgeS003G007082F00LogY = N3.frac (6109220359) (280987127303) := rfl
  have hInt4 : (280987127303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (280987127303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (78953765709992328053809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (6109220359 : Int) * (6109220359 : Int) * (78953765709992328053809 : Int) = (37322573394820088881 : Int) * 280987127303 * 280987127303 := rfl
  have hBridge8 : (q11EdgeS003G007082F00LogY * q11EdgeS003G007082F00LogY) = N3.frac (37322573394820088881) (78953765709992328053809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G007082F00LogY ^ 2) = (q11EdgeS003G007082F00LogY * q11EdgeS003G007082F00LogY) := pow_two q11EdgeS003G007082F00LogY
  have hBridge10 : (q11EdgeS003G007082F00LogY ^ 2) = N3.frac (37322573394820088881) (78953765709992328053809) := hBridge9.trans hBridge8
  have hInt11 : (3068062785378749323322939379722804002495571275514571328587719057283821154429476956633451107823916986586232592568049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (78953765709992328053809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (242235110340340249673860359108803580705048401530780538915856642605019528039735745629369678667353923416008766394959687532568197501566148641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (72419897158834936659868336383301379519109844039160607443277018838708231291722864869194905441308401 : Int) * (37322573394820088881 : Int) * (242235110340340249673860359108803580705048401530780538915856642605019528039735745629369678667353923416008766394959687532568197501566148641 : Int) = (2702896926955939751442401221511543554715338795115048291569488970218645931889706201673989256836815017085546411751989281 : Int) * 3068062785378749323322939379722804002495571275514571328587719057283821154429476956633451107823916986586232592568049 * 78953765709992328053809 := rfl
  have hBridge15 : (q11EdgeS003G007082F00LogP5 * (q11EdgeS003G007082F00LogY ^ 2)) = N3.frac (2702896926955939751442401221511543554715338795115048291569488970218645931889706201673989256836815017085546411751989281) (242235110340340249673860359108803580705048401530780538915856642605019528039735745629369678667353923416008766394959687532568197501566148641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (242235110340340249673860359108803580705048401530780538915856642605019528039735745629369678667353923416008766394959687532568197501566148641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (242235110340340249673860359108803580705048401530780538915856642605019528039735745629369678667353923416008766394959687532568197501566148641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2702896926955939751442401221511543554715338795115048291569488970218645931889706201673989256836815017085546411751989281 : Int) * 242235110340340249673860359108803580705048401530780538915856642605019528039735745629369678667353923416008766394959687532568197501566148641 = (2702896926955939751442401221511543554715338795115048291569488970218645931889706201673989256836815017085546411751989281 : Int) * 242235110340340249673860359108803580705048401530780538915856642605019528039735745629369678667353923416008766394959687532568197501566148641 := rfl
  have hBridge19 : (q11EdgeS003G007082F00LogP5 * (q11EdgeS003G007082F00LogY ^ 2)) = q11EdgeS003G007082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G007082F00LogY ^ 2) 5 q11EdgeS003G007082F00LogP5 q11EdgeS003G007082F00LogP6 q11EdgeS003G007082F00LogP5_exact hBridge19
def q11EdgeS003G007082F00LogPositive : QI := ⟨((291773604999 : Rat) / 137438953472), ((1167094419997 : Rat) / 549755813888)⟩
theorem q11EdgeS003G007082F00LogPositive_exact : logPos q11EdgeS003G007082F00LogArgument q11EdgeS003G007082F00LogK = q11EdgeS003G007082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G007082F00LogArgument q11EdgeS003G007082F00LogK q11EdgeS003G007082F00LogDown q11EdgeS003G007082F00LogUp q11EdgeS003G007082F00LogY q11EdgeS003G007082F00LogH0 q11EdgeS003G007082F00LogP6 q11EdgeS003G007082F00LogPositive
    q11EdgeS003G007082F00LogDown_exact q11EdgeS003G007082F00LogUp_exact q11EdgeS003G007082F00LogY_exact q11EdgeS003G007082F00LogH0_exact q11EdgeS003G007082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G007082F00LogDown = N3.frac (143548173831) (137438953472) := rfl
  have hBridge5 : q11EdgeS003G007082F00LogUp = N3.frac (1148385390649) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G007082F00LogY = N3.frac (6109220359) (280987127303) := rfl
  have hBridge7 : q11EdgeS003G007082F00LogH0 = N3.frac (966592103898908126211081278483605096968796552583353224802172487890527183006958412668033854196675562128282692703425412) (966439777394306036846725904612683260786104951787089968505131503044403663645285241339537098964533850774663266658935435) := rfl
  have hBridge8 : q11EdgeS003G007082F00LogP6 = N3.frac (2702896926955939751442401221511543554715338795115048291569488970218645931889706201673989256836815017085546411751989281) (242235110340340249673860359108803580705048401530780538915856642605019528039735745629369678667353923416008766394959687532568197501566148641) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt11 : (0 : Int) * 137438953472 < (143548173831 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 143548173830 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G007082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (280987127303 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 280987127302 rfl
  have hInt15 : (0 : Int) * 280987127303 ≤ (6109220359 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6109220359 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G007082F00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (280987127303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (966439777394306036846725904612683260786104951787089968505131503044403663645285241339537098964533850774663266658935435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (271557136761376852002792380458151866306922419941317726332265646254693584298417357144019589073838782609673112475652126556802681805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6109220359 : Int) * (966592103898908126211081278483605096968796552583353224802172487890527183006958412668033854196675562128282692703425412 : Int) * (271557136761376852002792380458151866306922419941317726332265646254693584298417357144019589073838782609673112475652126556802681805 : Int) = (5905124159987852802519279277915788906117941086771235565449735910450489629669029173337875930559567934271873995971107276028362908 : Int) * 280987127303 * 966439777394306036846725904612683260786104951787089968505131503044403663645285241339537098964533850774663266658935435 := rfl
  have hBridge21 : (q11EdgeS003G007082F00LogY * q11EdgeS003G007082F00LogH0) = N3.frac (5905124159987852802519279277915788906117941086771235565449735910450489629669029173337875930559567934271873995971107276028362908) (271557136761376852002792380458151866306922419941317726332265646254693584298417357144019589073838782609673112475652126556802681805) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (271557136761376852002792380458151866306922419941317726332265646254693584298417357144019589073838782609673112475652126556802681805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (271557136761376852002792380458151866306922419941317726332265646254693584298417357144019589073838782609673112475652126556802681805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (5905124159987852802519279277915788906117941086771235565449735910450489629669029173337875930559567934271873995971107276028362908 : Int) * (271557136761376852002792380458151866306922419941317726332265646254693584298417357144019589073838782609673112475652126556802681805 : Int) = (11810248319975705605038558555831577812235882173542471130899471820900979259338058346675751861119135868543747991942214552056725816 : Int) * 1 * 271557136761376852002792380458151866306922419941317726332265646254693584298417357144019589073838782609673112475652126556802681805 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G007082F00LogY * q11EdgeS003G007082F00LogH0)) = N3.frac (11810248319975705605038558555831577812235882173542471130899471820900979259338058346675751861119135868543747991942214552056725816) (271557136761376852002792380458151866306922419941317726332265646254693584298417357144019589073838782609673112475652126556802681805) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (280987127303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (242235110340340249673860359108803580705048401530780538915856642605019528039735745629369678667353923416008766394959687532568197501566148641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (68064947786457437391443804956350687359591669695706091361304756040954795672102205999639323755351980269050567871184526098266842069901813950064087445223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6109220359 : Int) * (2702896926955939751442401221511543554715338795115048291569488970218645931889706201673989256836815017085546411751989281 : Int) * (68064947786457437391443804956350687359591669695706091361304756040954795672102205999639323755351980269050567871184526098266842069901813950064087445223 : Int) = (16512592934437763025489317158304790637982178216699382770124490080085696408513120469795295048614750243095952983314649774234971879 : Int) * 280987127303 * 242235110340340249673860359108803580705048401530780538915856642605019528039735745629369678667353923416008766394959687532568197501566148641 := rfl
  have hBridge31 : (q11EdgeS003G007082F00LogY * q11EdgeS003G007082F00LogP6) = N3.frac (16512592934437763025489317158304790637982178216699382770124490080085696408513120469795295048614750243095952983314649774234971879) (68064947786457437391443804956350687359591669695706091361304756040954795672102205999639323755351980269050567871184526098266842069901813950064087445223) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (280987127303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (280987127303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (78953765709992328053809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (6109220359 : Int) * (6109220359 : Int) * (78953765709992328053809 : Int) = (37322573394820088881 : Int) * 280987127303 * 280987127303 := rfl
  have hBridge36 : (q11EdgeS003G007082F00LogY * q11EdgeS003G007082F00LogY) = N3.frac (37322573394820088881) (78953765709992328053809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G007082F00LogY ^ 2) = (q11EdgeS003G007082F00LogY * q11EdgeS003G007082F00LogY) := pow_two q11EdgeS003G007082F00LogY
  have hBridge38 : (q11EdgeS003G007082F00LogY ^ 2) = N3.frac (37322573394820088881) (78953765709992328053809) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (78953765709992328053809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (78953765709992328053809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 78953765709992328053809 - (37322573394820088881 : Int) * 1) * (78953765709992328053809 : Int) = (78916443136597507964928 : Int) * 1 * 78953765709992328053809 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G007082F00LogY ^ 2)) = N3.frac (78916443136597507964928) (78953765709992328053809) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (68064947786457437391443804956350687359591669695706091361304756040954795672102205999639323755351980269050567871184526098266842069901813950064087445223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (78953765709992328053809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (68032772512909298712041325286448555242169436553547705248212588808089719689610173106583462328044446031495270157316825423301717024524492110094470742016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (78916443136597507964928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (16512592934437763025489317158304790637982178216699382770124490080085696408513120469795295048614750243095952983314649774234971879 : Int) * 78953765709992328053809 * (68032772512909298712041325286448555242169436553547705248212588808089719689610173106583462328044446031495270157316825423301717024524492110094470742016 : Int) = (16512592934437763025489317158304790637982178216699382770124490080085696408513120469795295048614750243095952983314649774234971879 : Int) * 68064947786457437391443804956350687359591669695706091361304756040954795672102205999639323755351980269050567871184526098266842069901813950064087445223 * (78916443136597507964928 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G007082F00LogY * q11EdgeS003G007082F00LogP6) / ((1 : Rat) - (q11EdgeS003G007082F00LogY ^ 2))) = N3.frac (16512592934437763025489317158304790637982178216699382770124490080085696408513120469795295048614750243095952983314649774234971879) (68032772512909298712041325286448555242169436553547705248212588808089719689610173106583462328044446031495270157316825423301717024524492110094470742016) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (68032772512909298712041325286448555242169436553547705248212588808089719689610173106583462328044446031495270157316825423301717024524492110094470742016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (34016386256454649356020662643224277621084718276773852624106294404044859844805086553291731164022223015747635078658412711650858512262246055047235371008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (16512592934437763025489317158304790637982178216699382770124490080085696408513120469795295048614750243095952983314649774234971879 : Int) * (34016386256454649356020662643224277621084718276773852624106294404044859844805086553291731164022223015747635078658412711650858512262246055047235371008 : Int) = (16512592934437763025489317158304790637982178216699382770124490080085696408513120469795295048614750243095952983314649774234971879 : Int) * 1 * 68032772512909298712041325286448555242169436553547705248212588808089719689610173106583462328044446031495270157316825423301717024524492110094470742016 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G007082F00LogY * q11EdgeS003G007082F00LogP6) / ((1 : Rat) - (q11EdgeS003G007082F00LogY ^ 2)))) = N3.frac (16512592934437763025489317158304790637982178216699382770124490080085696408513120469795295048614750243095952983314649774234971879) (34016386256454649356020662643224277621084718276773852624106294404044859844805086553291731164022223015747635078658412711650858512262246055047235371008) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge60 : (q11EdgeS003G007082F00LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS003G007082F00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS003G007082F00LogK : Rat) = N3.frac (3) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS003G007082F00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1148385390649 : Int) * 137438953472 - (143548173831 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge70 : (q11EdgeS003G007082F00LogUp - q11EdgeS003G007082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1148385390648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (143548173831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 137438953472 * (1148385390648 : Int) = (1 : Int) * 1099511627776 * (143548173831 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G007082F00LogUp - q11EdgeS003G007082F00LogDown) / q11EdgeS003G007082F00LogDown) = N3.frac (1) (1148385390648) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (271557136761376852002792380458151866306922419941317726332265646254693584298417357144019589073838782609673112475652126556802681805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (34016386256454649356020662643224277621084718276773852624106294404044859844805086553291731164022223015747635078658412711650858512262246055047235371008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (3571720556927738182382169577538549150213895419061254525531160912424710283704534088095631772222333416653501683259133334723340143787535835779959713955840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((11810248319975705605038558555831577812235882173542471130899471820900979259338058346675751861119135868543747991942214552056725816 : Int) * 34016386256454649356020662643224277621084718276773852624106294404044859844805086553291731164022223015747635078658412711650858512262246055047235371008 - (16512592934437763025489317158304790637982178216699382770124490080085696408513120469795295048614750243095952983314649774234971879 : Int) * 271557136761376852002792380458151866306922419941317726332265646254693584298417357144019589073838782609673112475652126556802681805) * (3571720556927738182382169577538549150213895419061254525531160912424710283704534088095631772222333416653501683259133334723340143787535835779959713955840 : Int) = (155337131662076503618343660439410105495346583247122804839272193910007638161157579396380429603965390333973537835861028805958157247398655162894167982913 : Int) * 271557136761376852002792380458151866306922419941317726332265646254693584298417357144019589073838782609673112475652126556802681805 * 34016386256454649356020662643224277621084718276773852624106294404044859844805086553291731164022223015747635078658412711650858512262246055047235371008 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G007082F00LogY * q11EdgeS003G007082F00LogH0)) - ((2 : Rat) * ((q11EdgeS003G007082F00LogY * q11EdgeS003G007082F00LogP6) / ((1 : Rat) - (q11EdgeS003G007082F00LogY ^ 2))))) = N3.frac (155337131662076503618343660439410105495346583247122804839272193910007638161157579396380429603965390333973537835861028805958157247398655162894167982913) (3571720556927738182382169577538549150213895419061254525531160912424710283704534088095631772222333416653501683259133334723340143787535835779959713955840) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G007082F00LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (3571720556927738182382169577538549150213895419061254525531160912424710283704534088095631772222333416653501683259133334723340143787535835779959713955840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (340625816052221124876229245904784121533765355974317028573146907083960560198262604531825234625085202851629417730248769256910337809327682092662784000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((155337131662076503618343660439410105495346583247122804839272193910007638161157579396380429603965390333973537835861028805958157247398655162894167982913 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 3571720556927738182382169577538549150213895419061254525531160912424710283704534088095631772222333416653501683259133334723340143787535835779959713955840) * (340625816052221124876229245904784121533765355974317028573146907083960560198262604531825234625085202851629417730248769256910337809327682092662784000000000000000000000 : Int) = (723125575352616746474057101595799210214384253916182471868434705214926204176918236456394978351640798530844152124612504153785065850976256087961937745147719027518551409 : Int) * 3571720556927738182382169577538549150213895419061254525531160912424710283704534088095631772222333416653501683259133334723340143787535835779959713955840 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G007082F00LogY * q11EdgeS003G007082F00LogH0)) - ((2 : Rat) * ((q11EdgeS003G007082F00LogY * q11EdgeS003G007082F00LogP6) / ((1 : Rat) - (q11EdgeS003G007082F00LogY ^ 2))))) + ((q11EdgeS003G007082F00LogK : Rat) * L2.lo)) = N3.frac (723125575352616746474057101595799210214384253916182471868434705214926204176918236456394978351640798530844152124612504153785065850976256087961937745147719027518551409) (340625816052221124876229245904784121533765355974317028573146907083960560198262604531825234625085202851629417730248769256910337809327682092662784000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (271557136761376852002792380458151866306922419941317726332265646254693584298417357144019589073838782609673112475652126556802681805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (34016386256454649356020662643224277621084718276773852624106294404044859844805086553291731164022223015747635078658412711650858512262246055047235371008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3571720556927738182382169577538549150213895419061254525531160912424710283704534088095631772222333416653501683259133334723340143787535835779959713955840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((11810248319975705605038558555831577812235882173542471130899471820900979259338058346675751861119135868543747991942214552056725816 : Int) * 34016386256454649356020662643224277621084718276773852624106294404044859844805086553291731164022223015747635078658412711650858512262246055047235371008 + (16512592934437763025489317158304790637982178216699382770124490080085696408513120469795295048614750243095952983314649774234971879 : Int) * 271557136761376852002792380458151866306922419941317726332265646254693584298417357144019589073838782609673112475652126556802681805) * (3571720556927738182382169577538549150213895419061254525531160912424710283704534088095631772222333416653501683259133334723340143787535835779959713955840 : Int) = (155337131662076503621811304955642035730699339850366810873248451335514508542883722313198425849753145632630549796070126357008307373894731615483512077503 : Int) * 271557136761376852002792380458151866306922419941317726332265646254693584298417357144019589073838782609673112475652126556802681805 * 34016386256454649356020662643224277621084718276773852624106294404044859844805086553291731164022223015747635078658412711650858512262246055047235371008 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G007082F00LogY * q11EdgeS003G007082F00LogH0)) + ((2 : Rat) * ((q11EdgeS003G007082F00LogY * q11EdgeS003G007082F00LogP6) / ((1 : Rat) - (q11EdgeS003G007082F00LogY ^ 2))))) = N3.frac (155337131662076503621811304955642035730699339850366810873248451335514508542883722313198425849753145632630549796070126357008307373894731615483512077503) (3571720556927738182382169577538549150213895419061254525531160912424710283704534088095631772222333416653501683259133334723340143787535835779959713955840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (3571720556927738182382169577538549150213895419061254525531160912424710283704534088095631772222333416653501683259133334723340143787535835779959713955840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1148385390648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3571720556927738182382169577538549150213895419061254525531160912424710283704534088095631772222333416653501683259133334723340143787535835779959713955840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((155337131662076503621811304955642035730699339850366810873248451335514508542883722313198425849753145632630549796070126357008307373894731615483512077503 : Int) * 1148385390648 + (1 : Int) * 3571720556927738182382169577538549150213895419061254525531160912424710283704534088095631772222333416653501683259133334723340143787535835779959713955840) * (3571720556927738182382169577538549150213895419061254525531160912424710283704534088095631772222333416653501683259133334723340143787535835779959713955840 : Int) = (155337131665186714345506006116397836730021344550072400452067485665493599156878959196032350259065988558111873797363458493897521986786253227957030075583 : Int) * 3571720556927738182382169577538549150213895419061254525531160912424710283704534088095631772222333416653501683259133334723340143787535835779959713955840 * 1148385390648 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G007082F00LogY * q11EdgeS003G007082F00LogH0)) + ((2 : Rat) * ((q11EdgeS003G007082F00LogY * q11EdgeS003G007082F00LogP6) / ((1 : Rat) - (q11EdgeS003G007082F00LogY ^ 2))))) + ((q11EdgeS003G007082F00LogUp - q11EdgeS003G007082F00LogDown) / q11EdgeS003G007082F00LogDown)) = N3.frac (155337131665186714345506006116397836730021344550072400452067485665493599156878959196032350259065988558111873797363458493897521986786253227957030075583) (3571720556927738182382169577538549150213895419061254525531160912424710283704534088095631772222333416653501683259133334723340143787535835779959713955840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G007082F00LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (3571720556927738182382169577538549150213895419061254525531160912424710283704534088095631772222333416653501683259133334723340143787535835779959713955840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (340625816052221124876229245904784121533765355974317028573146907083960560198262604531825234625085202851629417730248769256910337809327682092662784000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((155337131665186714345506006116397836730021344550072400452067485665493599156878959196032350259065988558111873797363458493897521986786253227957030075583 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 3571720556927738182382169577538549150213895419061254525531160912424710283704534088095631772222333416653501683259133334723340143787535835779959713955840) * (340625816052221124876229245904784121533765355974317028573146907083960560198262604531825234625085202851629417730248769256910337809327682092662784000000000000000000000 : Int) = (723125575352913359283989572618192527034702597082110858848819243675912315300224020923798967333480379113312683855089782857274357021970537672628464780291819932683258511 : Int) * 3571720556927738182382169577538549150213895419061254525531160912424710283704534088095631772222333416653501683259133334723340143787535835779959713955840 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G007082F00LogY * q11EdgeS003G007082F00LogH0)) + ((2 : Rat) * ((q11EdgeS003G007082F00LogY * q11EdgeS003G007082F00LogP6) / ((1 : Rat) - (q11EdgeS003G007082F00LogY ^ 2))))) + ((q11EdgeS003G007082F00LogUp - q11EdgeS003G007082F00LogDown) / q11EdgeS003G007082F00LogDown)) + ((q11EdgeS003G007082F00LogK : Rat) * L2.hi)) = N3.frac (723125575352913359283989572618192527034702597082110858848819243675912315300224020923798967333480379113312683855089782857274357021970537672628464780291819932683258511) (340625816052221124876229245904784121533765355974317028573146907083960560198262604531825234625085202851629417730248769256910337809327682092662784000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (340625816052221124876229245904784121533765355974317028573146907083960560198262604531825234625085202851629417730248769256910337809327682092662784000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (2334188839992 : Int) * 340625816052221124876229245904784121533765355974317028573146907083960560198262604531825234625085202851629417730248769256910337809327682092662784000000000000000000000 ≤ (723125575352616746474057101595799210214384253916182471868434705214926204176918236456394978351640798530844152124612504153785065850976256087961937745147719027518551409 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 149783726844714256816831700392332831317080442295872876721719328019226047496322036203993044692041987071490953998565944338813228714565169109285865520410197747128336384 rfl
  have hInt114 : (723125575352616746474057101595799210214384253916182471868434705214926204176918236456394978351640798530844152124612504153785065850976256087961937745147719027518551409 : Int) * 1099511627776 < ((2334188839992 : Int)+1) * 340625816052221124876229245904784121533765355974317028573146907083960560198262604531825234625085202851629417730248769256910337809327682092662784000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 190842089207506868059397545512451290216684913678444151851427579064734512701940568327832189933043215780138463731682824918097109094762512983376918479589802252871663615 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G007082F00LogY * q11EdgeS003G007082F00LogH0)) - ((2 : Rat) * ((q11EdgeS003G007082F00LogY * q11EdgeS003G007082F00LogP6) / ((1 : Rat) - (q11EdgeS003G007082F00LogY ^ 2))))) + ((q11EdgeS003G007082F00LogK : Rat) * L2.lo))) = N3.frac (2334188839992) 1099511627776 := root129_rdn_cert (2334188839992 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (340625816052221124876229245904784121533765355974317028573146907083960560198262604531825234625085202851629417730248769256910337809327682092662784000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((2334188839994 : Int)-1) * 340625816052221124876229245904784121533765355974317028573146907083960560198262604531825234625085202851629417730248769256910337809327682092662784000000000000000000000 < (723125575352913359283989572618192527034702597082110858848819243675912315300224020923798967333480379113312683855089782857274357021970537672628464780291819932683258511 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 135287144260557646410229178899450714664601117370205113809889332249228417250036570090173959202054315493640352924646561486250592449631389568624626482052308853416001535 rfl
  have hInt118 : (723125575352913359283989572618192527034702597082110858848819243675912315300224020923798967333480379113312683855089782857274357021970537672628464780291819932683258511 : Int) * 1099511627776 ≤ (2334188839994 : Int) * 340625816052221124876229245904784121533765355974317028573146907083960560198262604531825234625085202851629417730248769256910337809327682092662784000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 205338671791663478466000067005333406869164238604111914763257574834732142948226034441651275423030887357989064805602207770659745359696292524038157517947691146583998464 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G007082F00LogY * q11EdgeS003G007082F00LogH0)) + ((2 : Rat) * ((q11EdgeS003G007082F00LogY * q11EdgeS003G007082F00LogP6) / ((1 : Rat) - (q11EdgeS003G007082F00LogY ^ 2))))) + ((q11EdgeS003G007082F00LogUp - q11EdgeS003G007082F00LogDown) / q11EdgeS003G007082F00LogDown)) + ((q11EdgeS003G007082F00LogK : Rat) * L2.hi))) = N3.frac (2334188839994) 1099511627776 := root129_rup_cert (2334188839994 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G007082F00LogPositive.lo = N3.frac (291773604999) (137438953472) := rfl
  have hBridge121 : q11EdgeS003G007082F00LogPositive.hi = N3.frac (1167094419997) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (2334188839992 : Int) * 137438953472 = (291773604999 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G007082F00LogY * q11EdgeS003G007082F00LogH0)) - ((2 : Rat) * ((q11EdgeS003G007082F00LogY * q11EdgeS003G007082F00LogP6) / ((1 : Rat) - (q11EdgeS003G007082F00LogY ^ 2))))) + ((q11EdgeS003G007082F00LogK : Rat) * L2.lo))) = q11EdgeS003G007082F00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (2334188839994 : Int) * 549755813888 = (1167094419997 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G007082F00LogY * q11EdgeS003G007082F00LogH0)) + ((2 : Rat) * ((q11EdgeS003G007082F00LogY * q11EdgeS003G007082F00LogP6) / ((1 : Rat) - (q11EdgeS003G007082F00LogY ^ 2))))) + ((q11EdgeS003G007082F00LogUp - q11EdgeS003G007082F00LogDown) / q11EdgeS003G007082F00LogDown)) + ((q11EdgeS003G007082F00LogK : Rat) * L2.hi))) = q11EdgeS003G007082F00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G007082F00LogValue : QI := ⟨((291773604999 : Rat) / 137438953472), ((1167094419997 : Rat) / 549755813888)⟩
theorem q11EdgeS003G007082F00LogValue_exact : logI q11EdgeS003G007082F00LogArgument = q11EdgeS003G007082F00LogValue := by
  refine q11LogI082_exact q11EdgeS003G007082F00LogArgument q11EdgeS003G007082F00LogK q11EdgeS003G007082F00LogPositive q11EdgeS003G007082F00LogValue q11EdgeS003G007082F00LogK_exact q11EdgeS003G007082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G007082F00LogArgument = N3.frac (212930333068095970357239433351593038413992681) (25483537475869766202967303309095342025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25483537475869766202967303309095342025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25483537475869766202967303309095342024999999 rfl
  have hInt7 : (0 : Int) * 25483537475869766202967303309095342025000000 < (212930333068095970357239433351593038413992681 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 212930333068095970357239433351593038413992680 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G007082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G007082F00LogPositive.lo = N3.frac (291773604999) (137438953472) := rfl
  have hBridge10 : q11EdgeS003G007082F00LogPositive.hi = N3.frac (1167094419997) (549755813888) := rfl
  have hBridge11 : q11EdgeS003G007082F00LogValue.lo = N3.frac (291773604999) (137438953472) := rfl
  have hBridge12 : q11EdgeS003G007082F00LogValue.hi = N3.frac (1167094419997) (549755813888) := rfl
  have hInt13 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (291773604999 : Int) * 137438953472 = (291773604999 : Int) * 137438953472 := rfl
  have hBridge16 : q11EdgeS003G007082F00LogPositive.lo = q11EdgeS003G007082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1167094419997 : Int) * 549755813888 = (1167094419997 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS003G007082F00LogPositive.hi = q11EdgeS003G007082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G007082F00AtanMagnitude : Rat := ((4849611045398772616847 : Rat) / 374431041450000000000)
def q11EdgeS003G007082F00AtanReduced : Rat := ((374431041450000000000 : Rat) / 4849611045398772616847)
def q11EdgeS003G007082F00AtanRatio : Rat := ((374431041450000000000 : Rat) / 4849611045398772616847)
def q11EdgeS003G007082F00AtanDown : Rat := ((21222902209 : Rat) / 274877906944)
def q11EdgeS003G007082F00AtanUp : Rat := ((84891608837 : Rat) / 1099511627776)
def q11EdgeS003G007082F00AtanIndex : Nat := 0
theorem q11EdgeS003G007082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G007082F00AtanArgument = q11EdgeS003G007082F00AtanMagnitude := by
  have hBridge1 : q11EdgeS003G007082F00AtanArgument = N3.frac (4849611045398772616847) (374431041450000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (374431041450000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 374431041449999999999 rfl
  have hInt5 : (0 : Int) * 374431041450000000000 ≤ (4849611045398772616847 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4849611045398772616847 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G007082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G007082F00AtanMagnitude = N3.frac (4849611045398772616847) (374431041450000000000) := rfl
  have hInt8 : (374431041450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (374431041450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (4849611045398772616847 : Int) * 374431041450000000000 = (4849611045398772616847 : Int) * 374431041450000000000 := rfl
  have hBridge11 : q11EdgeS003G007082F00AtanArgument = q11EdgeS003G007082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G007082F00AtanReduced_exact : q11AtanPArg082 q11EdgeS003G007082F00AtanMagnitude = q11EdgeS003G007082F00AtanReduced := by
  have hBridge1 : q11EdgeS003G007082F00AtanMagnitude = N3.frac (4849611045398772616847) (374431041450000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (374431041450000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 374431041449999999999 rfl
  have hInt5 : (1 : Int) * 374431041450000000000 < (4849611045398772616847 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4475180003948772616846 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G007082F00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (374431041450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4849611045398772616847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (4849611045398772616847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 374431041450000000000 * (4849611045398772616847 : Int) = (374431041450000000000 : Int) * 1 * (4849611045398772616847 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G007082F00AtanMagnitude) = N3.frac (374431041450000000000) (4849611045398772616847) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G007082F00AtanReduced = N3.frac (374431041450000000000) (4849611045398772616847) := rfl
  have hInt14 : (4849611045398772616847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4849611045398772616847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (374431041450000000000 : Int) * 4849611045398772616847 = (374431041450000000000 : Int) * 4849611045398772616847 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G007082F00AtanMagnitude) = q11EdgeS003G007082F00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G007082F00AtanIndex_exact : atIdx q11EdgeS003G007082F00AtanReduced = q11EdgeS003G007082F00AtanIndex := by
  have hBridge1 : q11EdgeS003G007082F00AtanReduced = N3.frac (374431041450000000000) (4849611045398772616847) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (4849611045398772616847 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4849611045398772616846 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (374431041450000000000 : Int) * 8 < (1 : Int) * 4849611045398772616847 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1854162713798772616846 rfl
  have hBridge13 : q11EdgeS003G007082F00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS003G007082F00AtanIndex]
theorem q11EdgeS003G007082F00AtanRatio_exact : (q11EdgeS003G007082F00AtanReduced - (q11EdgeS003G007082F00AtanIndex : Rat) / 4) / (1 + q11EdgeS003G007082F00AtanReduced * ((q11EdgeS003G007082F00AtanIndex : Rat) / 4)) = q11EdgeS003G007082F00AtanRatio := by
  have hBridge1 : q11EdgeS003G007082F00AtanReduced = N3.frac (374431041450000000000) (4849611045398772616847) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS003G007082F00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS003G007082F00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS003G007082F00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G007082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (4849611045398772616847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4849611045398772616847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((374431041450000000000 : Int) * 1 - (0 : Int) * 4849611045398772616847) * (4849611045398772616847 : Int) = (374431041450000000000 : Int) * 4849611045398772616847 * 1 := rfl
  have hBridge16 : (q11EdgeS003G007082F00AtanReduced - ((q11EdgeS003G007082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (374431041450000000000) (4849611045398772616847) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (4849611045398772616847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (374431041450000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4849611045398772616847 * 1 := rfl
  have hBridge22 : (q11EdgeS003G007082F00AtanReduced * ((q11EdgeS003G007082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G007082F00AtanReduced * ((q11EdgeS003G007082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (4849611045398772616847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4849611045398772616847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (374431041450000000000 : Int) * 1 * (4849611045398772616847 : Int) = (374431041450000000000 : Int) * 4849611045398772616847 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G007082F00AtanReduced - ((q11EdgeS003G007082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G007082F00AtanReduced * ((q11EdgeS003G007082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (374431041450000000000) (4849611045398772616847) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G007082F00AtanRatio = N3.frac (374431041450000000000) (4849611045398772616847) := rfl
  have hInt35 : (4849611045398772616847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (4849611045398772616847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (374431041450000000000 : Int) * 4849611045398772616847 = (374431041450000000000 : Int) * 4849611045398772616847 := rfl
  have hBridge38 : ((q11EdgeS003G007082F00AtanReduced - ((q11EdgeS003G007082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G007082F00AtanReduced * ((q11EdgeS003G007082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G007082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G007082F00AtanDown_exact : rdn q11EdgeS003G007082F00AtanRatio = q11EdgeS003G007082F00AtanDown := by
  have hBridge1 : q11EdgeS003G007082F00AtanRatio = N3.frac (374431041450000000000) (4849611045398772616847) := rfl
  have hInt2 : 0 < (4849611045398772616847 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (84891608836 : Int) * 4849611045398772616847 ≤ (374431041450000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1814784691316372339908 rfl
  have hInt4 : (374431041450000000000 : Int) * 1099511627776 < ((84891608836 : Int)+1) * 4849611045398772616847 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3034826354082400276938 rfl
  have hBridge5 : (rdn q11EdgeS003G007082F00AtanRatio) = N3.frac (84891608836) 1099511627776 := root129_rdn_cert (84891608836 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G007082F00AtanDown = N3.frac (21222902209) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (84891608836 : Int) * 274877906944 = (21222902209 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G007082F00AtanRatio) = q11EdgeS003G007082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G007082F00AtanUp_exact : rup q11EdgeS003G007082F00AtanRatio = q11EdgeS003G007082F00AtanUp := by
  have hBridge1 : q11EdgeS003G007082F00AtanRatio = N3.frac (374431041450000000000) (4849611045398772616847) := rfl
  have hInt2 : 0 < (4849611045398772616847 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((84891608837 : Int)-1) * 4849611045398772616847 < (374431041450000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1814784691316372339907 rfl
  have hInt4 : (374431041450000000000 : Int) * 1099511627776 ≤ (84891608837 : Int) * 4849611045398772616847 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3034826354082400276939 rfl
  have hBridge5 : (rup q11EdgeS003G007082F00AtanRatio) = N3.frac (84891608837) 1099511627776 := root129_rup_cert (84891608837 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G007082F00AtanUp = N3.frac (84891608837) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (84891608837 : Int) * 1099511627776 = (84891608837 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G007082F00AtanRatio) = q11EdgeS003G007082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G007082F00AtanH0 : Rat := ((8516101869561866011892283900044867613874408316084356069320414950413377576740010193511243363367815365005299690554299973 : Rat) / (3465 * 2 ^ 380))
def q11EdgeS003G007082F00AtanH1 : Rat := ((37510353116039266751938065437028649372290844253877325675625541428976772592780448202860424674107 : Rat) / (3465 * 2 ^ 304))
def q11EdgeS003G007082F00AtanH2 : Rat := ((297664920528766795178550253771291065973411842031388967697113235657732933 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS003G007082F00AtanH3 : Rat := ((562582392637114737010005329130777221561343031615 : Rat) / (693 * 2 ^ 152))
def q11EdgeS003G007082F00AtanH4 : Rat := ((827082796781502563893367 : Rat) / (99 * 2 ^ 76))
def q11EdgeS003G007082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G007082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G007082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G007082F00AtanP1 : Rat := ((450411578172777079681 : Rat) / (1 * 2 ^ 76))
def q11EdgeS003G007082F00AtanP2 : Rat := ((202870589752091678232553812499094623061761 : Rat) / (1 * 2 ^ 152))
def q11EdgeS003G007082F00AtanP3 : Rat := ((91375262495081629643921419584036296054839368897958540481178241 : Rat) / (1 * 2 ^ 228))
def q11EdgeS003G007082F00AtanP4 : Rat := ((41156476186361485055715234298433034484109047680916714782442706735025295026020421121 : Rat) / (1 * 2 ^ 304))
def q11EdgeS003G007082F00AtanP5 : Rat := ((18537353391129394327808273907937747750141920622542467651194721728204825123960189689595402206356192342401 : Rat) / (1 * 2 ^ 380))
def q11EdgeS003G007082F00AtanP6 : Rat := ((8349438596045071485306392854687467264990205692964044325247965257048457742177621742801135685580673686671197767788779611854081 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS003G007082F00AtanH6_exact : hsum (-q11EdgeS003G007082F00AtanDown ^ 2) 6 0 = q11EdgeS003G007082F00AtanH6 := by
  have hBridge1 : q11EdgeS003G007082F00AtanDown = N3.frac (21222902209) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21222902209 : Int) * (21222902209 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (450411578172777079681 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G007082F00AtanDown * q11EdgeS003G007082F00AtanDown) = N3.frac (450411578172777079681) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082F00AtanDown ^ 2) = (q11EdgeS003G007082F00AtanDown * q11EdgeS003G007082F00AtanDown) := pow_two q11EdgeS003G007082F00AtanDown
  have hBridge8 : (q11EdgeS003G007082F00AtanDown ^ 2) = N3.frac (450411578172777079681) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G007082F00AtanDown ^ 2)) = N3.frac (-450411578172777079681) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (450411578172777079681) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G007082F00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G007082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G007082F00AtanH5_exact : hsum (-q11EdgeS003G007082F00AtanDown ^ 2) 5 1 = q11EdgeS003G007082F00AtanH5 := by
  have hBridge1 : q11EdgeS003G007082F00AtanDown = N3.frac (21222902209) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21222902209 : Int) * (21222902209 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (450411578172777079681 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G007082F00AtanDown * q11EdgeS003G007082F00AtanDown) = N3.frac (450411578172777079681) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082F00AtanDown ^ 2) = (q11EdgeS003G007082F00AtanDown * q11EdgeS003G007082F00AtanDown) := pow_two q11EdgeS003G007082F00AtanDown
  have hBridge8 : (q11EdgeS003G007082F00AtanDown ^ 2) = N3.frac (450411578172777079681) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G007082F00AtanDown ^ 2)) = N3.frac (-450411578172777079681) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (450411578172777079681) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G007082F00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G007082F00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-450411578172777079681 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G007082F00AtanDown ^ 2)) * q11EdgeS003G007082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G007082F00AtanDown ^ 2)) * q11EdgeS003G007082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G007082F00AtanDown ^ 2)) * q11EdgeS003G007082F00AtanH6)) = q11EdgeS003G007082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G007082F00AtanDown ^ 2) 5 0 q11EdgeS003G007082F00AtanH6 q11EdgeS003G007082F00AtanH5 q11EdgeS003G007082F00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_4bb371147201b32e : q11EdgeS003G007082F00AtanH4 = N3.frac (827082796781502563893367) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS003G007082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G007082F00AtanH4_exact : hsum (-q11EdgeS003G007082F00AtanDown ^ 2) 4 2 = q11EdgeS003G007082F00AtanH4 := by
  have hBridge1 : q11EdgeS003G007082F00AtanDown = N3.frac (21222902209) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21222902209 : Int) * (21222902209 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (450411578172777079681 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G007082F00AtanDown * q11EdgeS003G007082F00AtanDown) = N3.frac (450411578172777079681) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082F00AtanDown ^ 2) = (q11EdgeS003G007082F00AtanDown * q11EdgeS003G007082F00AtanDown) := pow_two q11EdgeS003G007082F00AtanDown
  have hBridge8 : (q11EdgeS003G007082F00AtanDown ^ 2) = N3.frac (450411578172777079681) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G007082F00AtanDown ^ 2)) = N3.frac (-450411578172777079681) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (450411578172777079681) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G007082F00AtanH4 = N3.frac (827082796781502563893367) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_4bb371147201b32e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G007082F00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-450411578172777079681 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-450411578172777079681 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G007082F00AtanDown ^ 2)) * q11EdgeS003G007082F00AtanH5) = N3.frac (-450411578172777079681) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-450411578172777079681 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (827082796781502563893367 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G007082F00AtanDown ^ 2)) * q11EdgeS003G007082F00AtanH5)) = N3.frac (827082796781502563893367) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (827082796781502563893367 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (827082796781502563893367 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G007082F00AtanDown ^ 2)) * q11EdgeS003G007082F00AtanH5)) = q11EdgeS003G007082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G007082F00AtanDown ^ 2) 4 1 q11EdgeS003G007082F00AtanH5 q11EdgeS003G007082F00AtanH4 q11EdgeS003G007082F00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_f2a4bc5900e1d334 : q11EdgeS003G007082F00AtanH3 = N3.frac (562582392637114737010005329130777221561343031615) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS003G007082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G007082F00AtanH3_exact : hsum (-q11EdgeS003G007082F00AtanDown ^ 2) 3 3 = q11EdgeS003G007082F00AtanH3 := by
  have hBridge1 : q11EdgeS003G007082F00AtanDown = N3.frac (21222902209) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21222902209 : Int) * (21222902209 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (450411578172777079681 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G007082F00AtanDown * q11EdgeS003G007082F00AtanDown) = N3.frac (450411578172777079681) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082F00AtanDown ^ 2) = (q11EdgeS003G007082F00AtanDown * q11EdgeS003G007082F00AtanDown) := pow_two q11EdgeS003G007082F00AtanDown
  have hBridge8 : (q11EdgeS003G007082F00AtanDown ^ 2) = N3.frac (450411578172777079681) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G007082F00AtanDown ^ 2)) = N3.frac (-450411578172777079681) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (450411578172777079681) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G007082F00AtanH3 = N3.frac (562582392637114737010005329130777221561343031615) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_f2a4bc5900e1d334
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G007082F00AtanH4 = N3.frac (827082796781502563893367) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_4bb371147201b32e
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-450411578172777079681 : Int) * (827082796781502563893367 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-372527667777910841296559253031836063746375927 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G007082F00AtanDown ^ 2)) * q11EdgeS003G007082F00AtanH4) = N3.frac (-372527667777910841296559253031836063746375927) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-372527667777910841296559253031836063746375927 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (562582392637114737010005329130777221561343031615 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G007082F00AtanDown ^ 2)) * q11EdgeS003G007082F00AtanH4)) = N3.frac (562582392637114737010005329130777221561343031615) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (562582392637114737010005329130777221561343031615 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (562582392637114737010005329130777221561343031615 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G007082F00AtanDown ^ 2)) * q11EdgeS003G007082F00AtanH4)) = q11EdgeS003G007082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G007082F00AtanDown ^ 2) 3 2 q11EdgeS003G007082F00AtanH4 q11EdgeS003G007082F00AtanH3 q11EdgeS003G007082F00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_db42e1350c5d98d7 : q11EdgeS003G007082F00AtanH2 = N3.frac (297664920528766795178550253771291065973411842031388967697113235657732933) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS003G007082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G007082F00AtanH2_exact : hsum (-q11EdgeS003G007082F00AtanDown ^ 2) 2 4 = q11EdgeS003G007082F00AtanH2 := by
  have hBridge1 : q11EdgeS003G007082F00AtanDown = N3.frac (21222902209) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21222902209 : Int) * (21222902209 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (450411578172777079681 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G007082F00AtanDown * q11EdgeS003G007082F00AtanDown) = N3.frac (450411578172777079681) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082F00AtanDown ^ 2) = (q11EdgeS003G007082F00AtanDown * q11EdgeS003G007082F00AtanDown) := pow_two q11EdgeS003G007082F00AtanDown
  have hBridge8 : (q11EdgeS003G007082F00AtanDown ^ 2) = N3.frac (450411578172777079681) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G007082F00AtanDown ^ 2)) = N3.frac (-450411578172777079681) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (450411578172777079681) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G007082F00AtanH2 = N3.frac (297664920528766795178550253771291065973411842031388967697113235657732933) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_db42e1350c5d98d7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G007082F00AtanH3 = N3.frac (562582392637114737010005329130777221561343031615) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_f2a4bc5900e1d334
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-450411578172777079681 : Int) * (562582392637114737010005329130777221561343031615 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-253393623319899772943521902716519787175363065148179994672718957114815 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G007082F00AtanDown ^ 2)) * q11EdgeS003G007082F00AtanH3) = N3.frac (-253393623319899772943521902716519787175363065148179994672718957114815) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-253393623319899772943521902716519787175363065148179994672718957114815 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (297664920528766795178550253771291065973411842031388967697113235657732933 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G007082F00AtanDown ^ 2)) * q11EdgeS003G007082F00AtanH3)) = N3.frac (297664920528766795178550253771291065973411842031388967697113235657732933) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (297664920528766795178550253771291065973411842031388967697113235657732933 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (297664920528766795178550253771291065973411842031388967697113235657732933 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G007082F00AtanDown ^ 2)) * q11EdgeS003G007082F00AtanH3)) = q11EdgeS003G007082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G007082F00AtanDown ^ 2) 2 3 q11EdgeS003G007082F00AtanH3 q11EdgeS003G007082F00AtanH2 q11EdgeS003G007082F00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_8db1f101d75aaa15 : q11EdgeS003G007082F00AtanH1 = N3.frac (37510353116039266751938065437028649372290844253877325675625541428976772592780448202860424674107) (((3465 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS003G007082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G007082F00AtanH1_exact : hsum (-q11EdgeS003G007082F00AtanDown ^ 2) 1 5 = q11EdgeS003G007082F00AtanH1 := by
  have hBridge1 : q11EdgeS003G007082F00AtanDown = N3.frac (21222902209) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21222902209 : Int) * (21222902209 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (450411578172777079681 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G007082F00AtanDown * q11EdgeS003G007082F00AtanDown) = N3.frac (450411578172777079681) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082F00AtanDown ^ 2) = (q11EdgeS003G007082F00AtanDown * q11EdgeS003G007082F00AtanDown) := pow_two q11EdgeS003G007082F00AtanDown
  have hBridge8 : (q11EdgeS003G007082F00AtanDown ^ 2) = N3.frac (450411578172777079681) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G007082F00AtanDown ^ 2)) = N3.frac (-450411578172777079681) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (450411578172777079681) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G007082F00AtanH1 = N3.frac (37510353116039266751938065437028649372290844253877325675625541428976772592780448202860424674107) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_8db1f101d75aaa15
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G007082F00AtanH2 = N3.frac (297664920528766795178550253771291065973411842031388967697113235657732933) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_db42e1350c5d98d7
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-450411578172777079681 : Int) * (297664920528766795178550253771291065973411842031388967697113235657732933 : Int) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (-134071726622036122302810884776659043940291661069176236130334075092193826846014127408758834373 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G007082F00AtanDown ^ 2)) * q11EdgeS003G007082F00AtanH2) = N3.frac (-134071726622036122302810884776659043940291661069176236130334075092193826846014127408758834373) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) + (-134071726622036122302810884776659043940291661069176236130334075092193826846014127408758834373 : Int) * 3) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (37510353116039266751938065437028649372290844253877325675625541428976772592780448202860424674107 : Int) * 3 * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G007082F00AtanDown ^ 2)) * q11EdgeS003G007082F00AtanH2)) = N3.frac (37510353116039266751938065437028649372290844253877325675625541428976772592780448202860424674107) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (37510353116039266751938065437028649372290844253877325675625541428976772592780448202860424674107 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) = (37510353116039266751938065437028649372290844253877325675625541428976772592780448202860424674107 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G007082F00AtanDown ^ 2)) * q11EdgeS003G007082F00AtanH2)) = q11EdgeS003G007082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G007082F00AtanDown ^ 2) 1 4 q11EdgeS003G007082F00AtanH2 q11EdgeS003G007082F00AtanH1 q11EdgeS003G007082F00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_2f4e32fc23ea3aef : q11EdgeS003G007082F00AtanH0 = N3.frac (8516101869561866011892283900044867613874408316084356069320414950413377576740010193511243363367815365005299690554299973) (((3465 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS003G007082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G007082F00AtanH0_exact : hsum (-q11EdgeS003G007082F00AtanDown ^ 2) 0 6 = q11EdgeS003G007082F00AtanH0 := by
  have hBridge1 : q11EdgeS003G007082F00AtanDown = N3.frac (21222902209) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21222902209 : Int) * (21222902209 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (450411578172777079681 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G007082F00AtanDown * q11EdgeS003G007082F00AtanDown) = N3.frac (450411578172777079681) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082F00AtanDown ^ 2) = (q11EdgeS003G007082F00AtanDown * q11EdgeS003G007082F00AtanDown) := pow_two q11EdgeS003G007082F00AtanDown
  have hBridge8 : (q11EdgeS003G007082F00AtanDown ^ 2) = N3.frac (450411578172777079681) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G007082F00AtanDown ^ 2)) = N3.frac (-450411578172777079681) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (450411578172777079681) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G007082F00AtanH0 = N3.frac (8516101869561866011892283900044867613874408316084356069320414950413377576740010193511243363367815365005299690554299973) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_2f4e32fc23ea3aef
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G007082F00AtanH1 = N3.frac (37510353116039266751938065437028649372290844253877325675625541428976772592780448202860424674107) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_8db1f101d75aaa15
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-450411578172777079681 : Int) * (37510353116039266751938065437028649372290844253877325675625541428976772592780448202860424674107 : Int) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (-16895097344813392516895721642483750788172719675817224707137339943586544399854479523158672455699178456885683596519867 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G007082F00AtanDown ^ 2)) * q11EdgeS003G007082F00AtanH1) = N3.frac (-16895097344813392516895721642483750788172719675817224707137339943586544399854479523158672455699178456885683596519867) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) + (-16895097344813392516895721642483750788172719675817224707137339943586544399854479523158672455699178456885683596519867 : Int) * 1) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (8516101869561866011892283900044867613874408316084356069320414950413377576740010193511243363367815365005299690554299973 : Int) * 1 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G007082F00AtanDown ^ 2)) * q11EdgeS003G007082F00AtanH1)) = N3.frac (8516101869561866011892283900044867613874408316084356069320414950413377576740010193511243363367815365005299690554299973) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8516101869561866011892283900044867613874408316084356069320414950413377576740010193511243363367815365005299690554299973 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) = (8516101869561866011892283900044867613874408316084356069320414950413377576740010193511243363367815365005299690554299973 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G007082F00AtanDown ^ 2)) * q11EdgeS003G007082F00AtanH1)) = q11EdgeS003G007082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G007082F00AtanDown ^ 2) 0 5 q11EdgeS003G007082F00AtanH1 q11EdgeS003G007082F00AtanH0 q11EdgeS003G007082F00AtanH1_exact hBridge33
theorem q11EdgeS003G007082F00AtanP0_exact : (q11EdgeS003G007082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G007082F00AtanP0 := by
  have hBridge1 : q11EdgeS003G007082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G007082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_82651668512bd762 : q11EdgeS003G007082F00AtanP1 = N3.frac (450411578172777079681) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS003G007082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G007082F00AtanP1_exact : (q11EdgeS003G007082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G007082F00AtanP1 := by
  have hBridge1 : q11EdgeS003G007082F00AtanP1 = N3.frac (450411578172777079681) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_82651668512bd762
  have hBridge2 : q11EdgeS003G007082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G007082F00AtanDown = N3.frac (21222902209) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21222902209 : Int) * (21222902209 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (450411578172777079681 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G007082F00AtanDown * q11EdgeS003G007082F00AtanDown) = N3.frac (450411578172777079681) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G007082F00AtanDown ^ 2) = (q11EdgeS003G007082F00AtanDown * q11EdgeS003G007082F00AtanDown) := pow_two q11EdgeS003G007082F00AtanDown
  have hBridge10 : (q11EdgeS003G007082F00AtanDown ^ 2) = N3.frac (450411578172777079681) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (450411578172777079681 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (450411578172777079681 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G007082F00AtanP0 * (q11EdgeS003G007082F00AtanDown ^ 2)) = N3.frac (450411578172777079681) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (450411578172777079681 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (450411578172777079681 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G007082F00AtanP0 * (q11EdgeS003G007082F00AtanDown ^ 2)) = q11EdgeS003G007082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G007082F00AtanDown ^ 2) 0 q11EdgeS003G007082F00AtanP0 q11EdgeS003G007082F00AtanP1 q11EdgeS003G007082F00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_ace8001f847dcddc : q11EdgeS003G007082F00AtanP2 = N3.frac (202870589752091678232553812499094623061761) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS003G007082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G007082F00AtanP2_exact : (q11EdgeS003G007082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G007082F00AtanP2 := by
  have hBridge1 : q11EdgeS003G007082F00AtanP2 = N3.frac (202870589752091678232553812499094623061761) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_ace8001f847dcddc
  have hBridge2 : q11EdgeS003G007082F00AtanP1 = N3.frac (450411578172777079681) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_82651668512bd762
  have hBridge3 : q11EdgeS003G007082F00AtanDown = N3.frac (21222902209) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21222902209 : Int) * (21222902209 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (450411578172777079681 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G007082F00AtanDown * q11EdgeS003G007082F00AtanDown) = N3.frac (450411578172777079681) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G007082F00AtanDown ^ 2) = (q11EdgeS003G007082F00AtanDown * q11EdgeS003G007082F00AtanDown) := pow_two q11EdgeS003G007082F00AtanDown
  have hBridge10 : (q11EdgeS003G007082F00AtanDown ^ 2) = N3.frac (450411578172777079681) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (450411578172777079681 : Int) * (450411578172777079681 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (202870589752091678232553812499094623061761 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G007082F00AtanP1 * (q11EdgeS003G007082F00AtanDown ^ 2)) = N3.frac (202870589752091678232553812499094623061761) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (202870589752091678232553812499094623061761 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (202870589752091678232553812499094623061761 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G007082F00AtanP1 * (q11EdgeS003G007082F00AtanDown ^ 2)) = q11EdgeS003G007082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G007082F00AtanDown ^ 2) 1 q11EdgeS003G007082F00AtanP1 q11EdgeS003G007082F00AtanP2 q11EdgeS003G007082F00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_1cb2d7810574a6ce : q11EdgeS003G007082F00AtanP3 = N3.frac (91375262495081629643921419584036296054839368897958540481178241) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS003G007082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G007082F00AtanP3_exact : (q11EdgeS003G007082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G007082F00AtanP3 := by
  have hBridge1 : q11EdgeS003G007082F00AtanP3 = N3.frac (91375262495081629643921419584036296054839368897958540481178241) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_1cb2d7810574a6ce
  have hBridge2 : q11EdgeS003G007082F00AtanP2 = N3.frac (202870589752091678232553812499094623061761) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_ace8001f847dcddc
  have hBridge3 : q11EdgeS003G007082F00AtanDown = N3.frac (21222902209) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21222902209 : Int) * (21222902209 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (450411578172777079681 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G007082F00AtanDown * q11EdgeS003G007082F00AtanDown) = N3.frac (450411578172777079681) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G007082F00AtanDown ^ 2) = (q11EdgeS003G007082F00AtanDown * q11EdgeS003G007082F00AtanDown) := pow_two q11EdgeS003G007082F00AtanDown
  have hBridge10 : (q11EdgeS003G007082F00AtanDown ^ 2) = N3.frac (450411578172777079681) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (202870589752091678232553812499094623061761 : Int) * (450411578172777079681 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (91375262495081629643921419584036296054839368897958540481178241 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G007082F00AtanP2 * (q11EdgeS003G007082F00AtanDown ^ 2)) = N3.frac (91375262495081629643921419584036296054839368897958540481178241) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (91375262495081629643921419584036296054839368897958540481178241 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (91375262495081629643921419584036296054839368897958540481178241 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G007082F00AtanP2 * (q11EdgeS003G007082F00AtanDown ^ 2)) = q11EdgeS003G007082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G007082F00AtanDown ^ 2) 2 q11EdgeS003G007082F00AtanP2 q11EdgeS003G007082F00AtanP3 q11EdgeS003G007082F00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_da2e1c7baaba2ea8 : q11EdgeS003G007082F00AtanP4 = N3.frac (41156476186361485055715234298433034484109047680916714782442706735025295026020421121) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS003G007082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G007082F00AtanP4_exact : (q11EdgeS003G007082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G007082F00AtanP4 := by
  have hBridge1 : q11EdgeS003G007082F00AtanP4 = N3.frac (41156476186361485055715234298433034484109047680916714782442706735025295026020421121) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_da2e1c7baaba2ea8
  have hBridge2 : q11EdgeS003G007082F00AtanP3 = N3.frac (91375262495081629643921419584036296054839368897958540481178241) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_1cb2d7810574a6ce
  have hBridge3 : q11EdgeS003G007082F00AtanDown = N3.frac (21222902209) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21222902209 : Int) * (21222902209 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (450411578172777079681 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G007082F00AtanDown * q11EdgeS003G007082F00AtanDown) = N3.frac (450411578172777079681) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G007082F00AtanDown ^ 2) = (q11EdgeS003G007082F00AtanDown * q11EdgeS003G007082F00AtanDown) := pow_two q11EdgeS003G007082F00AtanDown
  have hBridge10 : (q11EdgeS003G007082F00AtanDown ^ 2) = N3.frac (450411578172777079681) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (91375262495081629643921419584036296054839368897958540481178241 : Int) * (450411578172777079681 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (41156476186361485055715234298433034484109047680916714782442706735025295026020421121 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G007082F00AtanP3 * (q11EdgeS003G007082F00AtanDown ^ 2)) = N3.frac (41156476186361485055715234298433034484109047680916714782442706735025295026020421121) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (41156476186361485055715234298433034484109047680916714782442706735025295026020421121 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (41156476186361485055715234298433034484109047680916714782442706735025295026020421121 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G007082F00AtanP3 * (q11EdgeS003G007082F00AtanDown ^ 2)) = q11EdgeS003G007082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G007082F00AtanDown ^ 2) 3 q11EdgeS003G007082F00AtanP3 q11EdgeS003G007082F00AtanP4 q11EdgeS003G007082F00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_0c4b5bf40cb5fb06 : q11EdgeS003G007082F00AtanP5 = N3.frac (18537353391129394327808273907937747750141920622542467651194721728204825123960189689595402206356192342401) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS003G007082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G007082F00AtanP5_exact : (q11EdgeS003G007082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G007082F00AtanP5 := by
  have hBridge1 : q11EdgeS003G007082F00AtanP5 = N3.frac (18537353391129394327808273907937747750141920622542467651194721728204825123960189689595402206356192342401) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_0c4b5bf40cb5fb06
  have hBridge2 : q11EdgeS003G007082F00AtanP4 = N3.frac (41156476186361485055715234298433034484109047680916714782442706735025295026020421121) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_da2e1c7baaba2ea8
  have hBridge3 : q11EdgeS003G007082F00AtanDown = N3.frac (21222902209) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21222902209 : Int) * (21222902209 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (450411578172777079681 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G007082F00AtanDown * q11EdgeS003G007082F00AtanDown) = N3.frac (450411578172777079681) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G007082F00AtanDown ^ 2) = (q11EdgeS003G007082F00AtanDown * q11EdgeS003G007082F00AtanDown) := pow_two q11EdgeS003G007082F00AtanDown
  have hBridge10 : (q11EdgeS003G007082F00AtanDown ^ 2) = N3.frac (450411578172777079681) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (41156476186361485055715234298433034484109047680916714782442706735025295026020421121 : Int) * (450411578172777079681 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (18537353391129394327808273907937747750141920622542467651194721728204825123960189689595402206356192342401 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G007082F00AtanP4 * (q11EdgeS003G007082F00AtanDown ^ 2)) = N3.frac (18537353391129394327808273907937747750141920622542467651194721728204825123960189689595402206356192342401) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (18537353391129394327808273907937747750141920622542467651194721728204825123960189689595402206356192342401 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (18537353391129394327808273907937747750141920622542467651194721728204825123960189689595402206356192342401 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G007082F00AtanP4 * (q11EdgeS003G007082F00AtanDown ^ 2)) = q11EdgeS003G007082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G007082F00AtanDown ^ 2) 4 q11EdgeS003G007082F00AtanP4 q11EdgeS003G007082F00AtanP5 q11EdgeS003G007082F00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_2f95b7c1d8b3e6ec : q11EdgeS003G007082F00AtanP6 = N3.frac (8349438596045071485306392854687467264990205692964044325247965257048457742177621742801135685580673686671197767788779611854081) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS003G007082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G007082F00AtanP6_exact : (q11EdgeS003G007082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G007082F00AtanP6 := by
  have hBridge1 : q11EdgeS003G007082F00AtanP6 = N3.frac (8349438596045071485306392854687467264990205692964044325247965257048457742177621742801135685580673686671197767788779611854081) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_2f95b7c1d8b3e6ec
  have hBridge2 : q11EdgeS003G007082F00AtanP5 = N3.frac (18537353391129394327808273907937747750141920622542467651194721728204825123960189689595402206356192342401) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_0c4b5bf40cb5fb06
  have hBridge3 : q11EdgeS003G007082F00AtanDown = N3.frac (21222902209) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21222902209 : Int) * (21222902209 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (450411578172777079681 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G007082F00AtanDown * q11EdgeS003G007082F00AtanDown) = N3.frac (450411578172777079681) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G007082F00AtanDown ^ 2) = (q11EdgeS003G007082F00AtanDown * q11EdgeS003G007082F00AtanDown) := pow_two q11EdgeS003G007082F00AtanDown
  have hBridge10 : (q11EdgeS003G007082F00AtanDown ^ 2) = N3.frac (450411578172777079681) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (18537353391129394327808273907937747750141920622542467651194721728204825123960189689595402206356192342401 : Int) * (450411578172777079681 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (8349438596045071485306392854687467264990205692964044325247965257048457742177621742801135685580673686671197767788779611854081 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G007082F00AtanP5 * (q11EdgeS003G007082F00AtanDown ^ 2)) = N3.frac (8349438596045071485306392854687467264990205692964044325247965257048457742177621742801135685580673686671197767788779611854081) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8349438596045071485306392854687467264990205692964044325247965257048457742177621742801135685580673686671197767788779611854081 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (8349438596045071485306392854687467264990205692964044325247965257048457742177621742801135685580673686671197767788779611854081 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G007082F00AtanP5 * (q11EdgeS003G007082F00AtanDown ^ 2)) = q11EdgeS003G007082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G007082F00AtanDown ^ 2) 5 q11EdgeS003G007082F00AtanP5 q11EdgeS003G007082F00AtanP6 q11EdgeS003G007082F00AtanP5_exact hBridge19
def q11EdgeS003G007082F00AtanSeries : QI := ⟨((177528728889309311134475938011624032959713854838669476768491731825551603453534002311684617589634946907459155893931741872386578233290150772766062251851191 : Rat) / (45045 * 2 ^ 494)), ((177528728891405927947252706933858450847652811300129510210855605792150936320115226825539761171718179292061907888162148587670002247225076941827169986298441 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS003G007082F00AtanShifted : QI := ⟨((177528728889309311134475938011624032959713854838669476768491731825551603453534002311684617589634946907459155893931741872386578233290150772766062251851191 : Rat) / (45045 * 2 ^ 494)), ((177528728891405927947252706933858450847652811300129510210855605792150936320115226825539761171718179292061907888162148587670002247225076941827169986298441 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS003G007082F00AtanPositive : QI := ⟨((65640178661213812205524895499613000069571896855864219941312987952240857963967216613665674555900368106417300151329086254385534528128777751265197646815493469665899633563 : Rat) / (859165191650390625 * 2 ^ 494)), ((65640178661253801997858427657357887927456606054041509355530841837737237867126528822337894345986092012945701715144813426752048611968571252109724489531880693163062666341 : Rat) / (859165191650390625 * 2 ^ 494))⟩
def q11EdgeS003G007082F00AtanValue : QI := ⟨((410596325093 : Rat) / 274877906944), ((821192650187 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_01c6d96129519017 : q11EdgeS003G007082F00AtanSeries.lo = N3.frac (177528728889309311134475938011624032959713854838669476768491731825551603453534002311684617589634946907459155893931741872386578233290150772766062251851191) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G007082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_653e157f23abb7ec : q11EdgeS003G007082F00AtanSeries.hi = N3.frac (177528728891405927947252706933858450847652811300129510210855605792150936320115226825539761171718179292061907888162148587670002247225076941827169986298441) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G007082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G007082F00AtanSeries_exact : atser q11EdgeS003G007082F00AtanRatio = q11EdgeS003G007082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G007082F00AtanRatio q11EdgeS003G007082F00AtanDown q11EdgeS003G007082F00AtanUp q11EdgeS003G007082F00AtanH0 q11EdgeS003G007082F00AtanP6 q11EdgeS003G007082F00AtanSeries
    q11EdgeS003G007082F00AtanDown_exact q11EdgeS003G007082F00AtanUp_exact q11EdgeS003G007082F00AtanH0_exact q11EdgeS003G007082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G007082F00AtanDown = N3.frac (21222902209) (274877906944) := rfl
  have hBridge5 : q11EdgeS003G007082F00AtanUp = N3.frac (84891608837) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G007082F00AtanH0 = N3.frac (8516101869561866011892283900044867613874408316084356069320414950413377576740010193511243363367815365005299690554299973) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_2f4e32fc23ea3aef
  have hBridge7 : q11EdgeS003G007082F00AtanP6 = N3.frac (8349438596045071485306392854687467264990205692964044325247965257048457742177621742801135685580673686671197767788779611854081) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_2f95b7c1d8b3e6ec
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (21222902209 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21222902209 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G007082F00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (21222902209 : Int) * (8516101869561866011892283900044867613874408316084356069320414950413377576740010193511243363367815365005299690554299973 : Int) * (((3465 * 2 ^ 418 : Nat) : Int) : Int) = (180736397179593556045950772252317356081607739299994650653922791579924696436546629354552284242755398389475116099371869331430340357 : Int) * 274877906944 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G007082F00AtanDown * q11EdgeS003G007082F00AtanH0) = N3.frac (180736397179593556045950772252317356081607739299994650653922791579924696436546629354552284242755398389475116099371869331430340357) (((3465 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (21222902209 : Int) * (8349438596045071485306392854687467264990205692964044325247965257048457742177621742801135685580673686671197767788779611854081 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (177199318823914806289071955957568465022775824764570992067878956326568966636504600955660652389218809032562336962680359869832138240564929 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G007082F00AtanDown * q11EdgeS003G007082F00AtanP6) = N3.frac (177199318823914806289071955957568465022775824764570992067878956326568966636504600955660652389218809032562336962680359869832138240564929) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (177199318823914806289071955957568465022775824764570992067878956326568966636504600955660652389218809032562336962680359869832138240564929 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (177199318823914806289071955957568465022775824764570992067878956326568966636504600955660652389218809032562336962680359869832138240564929 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G007082F00AtanDown * q11EdgeS003G007082F00AtanP6) / (13 : Rat)) = N3.frac (177199318823914806289071955957568465022775824764570992067878956326568966636504600955660652389218809032562336962680359869832138240564929) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((180736397179593556045950772252317356081607739299994650653922791579924696436546629354552284242755398389475116099371869331430340357 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (177199318823914806289071955957568465022775824764570992067878956326568966636504600955660652389218809032562336962680359869832138240564929 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (177528728889309311134475938011624032959713854838669476768491731825551603453534002311684617589634946907459155893931741872386578233290150772766062251851191 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G007082F00AtanDown * q11EdgeS003G007082F00AtanH0) - ((q11EdgeS003G007082F00AtanDown * q11EdgeS003G007082F00AtanP6) / (13 : Rat))) = N3.frac (177528728889309311134475938011624032959713854838669476768491731825551603453534002311684617589634946907459155893931741872386578233290150772766062251851191) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((180736397179593556045950772252317356081607739299994650653922791579924696436546629354552284242755398389475116099371869331430340357 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (177199318823914806289071955957568465022775824764570992067878956326568966636504600955660652389218809032562336962680359869832138240564929 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (177528728889310539125755387741231616228368640788132084604957350302526633854701345434623408566519569635780213180278337529381729608184048709484069366809161 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G007082F00AtanDown * q11EdgeS003G007082F00AtanH0) + ((q11EdgeS003G007082F00AtanDown * q11EdgeS003G007082F00AtanP6) / (13 : Rat))) = N3.frac (177528728889310539125755387741231616228368640788132084604957350302526633854701345434623408566519569635780213180278337529381729608184048709484069366809161) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((84891608837 : Int) * 274877906944 - (21222902209 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS003G007082F00AtanUp - q11EdgeS003G007082F00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((177528728889310539125755387741231616228368640788132084604957350302526633854701345434623408566519569635780213180278337529381729608184048709484069366809161 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 494 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (177528728891405927947252706933858450847652811300129510210855605792150936320115226825539761171718179292061907888162148587670002247225076941827169986298441 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G007082F00AtanDown * q11EdgeS003G007082F00AtanH0) + ((q11EdgeS003G007082F00AtanDown * q11EdgeS003G007082F00AtanP6) / (13 : Rat))) + (q11EdgeS003G007082F00AtanUp - q11EdgeS003G007082F00AtanDown)) = N3.frac (177528728891405927947252706933858450847652811300129510210855605792150936320115226825539761171718179292061907888162148587670002247225076941827169986298441) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G007082F00AtanSeries.lo = N3.frac (177528728889309311134475938011624032959713854838669476768491731825551603453534002311684617589634946907459155893931741872386578233290150772766062251851191) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_01c6d96129519017
  have hBridge52 : q11EdgeS003G007082F00AtanSeries.hi = N3.frac (177528728891405927947252706933858450847652811300129510210855605792150936320115226825539761171718179292061907888162148587670002247225076941827169986298441) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_653e157f23abb7ec
  have hInt53 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (177528728889309311134475938011624032959713854838669476768491731825551603453534002311684617589634946907459155893931741872386578233290150772766062251851191 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (177528728889309311134475938011624032959713854838669476768491731825551603453534002311684617589634946907459155893931741872386578233290150772766062251851191 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G007082F00AtanDown * q11EdgeS003G007082F00AtanH0) - ((q11EdgeS003G007082F00AtanDown * q11EdgeS003G007082F00AtanP6) / (13 : Rat))) = q11EdgeS003G007082F00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (177528728891405927947252706933858450847652811300129510210855605792150936320115226825539761171718179292061907888162148587670002247225076941827169986298441 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (177528728891405927947252706933858450847652811300129510210855605792150936320115226825539761171718179292061907888162148587670002247225076941827169986298441 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G007082F00AtanDown * q11EdgeS003G007082F00AtanH0) + ((q11EdgeS003G007082F00AtanDown * q11EdgeS003G007082F00AtanP6) / (13 : Rat))) + (q11EdgeS003G007082F00AtanUp - q11EdgeS003G007082F00AtanDown)) = q11EdgeS003G007082F00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_cdbb6d594419d3fd : q11EdgeS003G007082F00AtanShifted.lo = N3.frac (177528728889309311134475938011624032959713854838669476768491731825551603453534002311684617589634946907459155893931741872386578233290150772766062251851191) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G007082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_167d539ab686a4e7 : q11EdgeS003G007082F00AtanShifted.hi = N3.frac (177528728891405927947252706933858450847652811300129510210855605792150936320115226825539761171718179292061907888162148587670002247225076941827169986298441) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G007082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G007082F00AtanShifted_exact : atanS q11EdgeS003G007082F00AtanReduced = q11EdgeS003G007082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G007082F00AtanReduced q11EdgeS003G007082F00AtanRatio q11EdgeS003G007082F00AtanIndex q11EdgeS003G007082F00AtanSeries q11EdgeS003G007082F00AtanShifted
    q11EdgeS003G007082F00AtanIndex_exact q11EdgeS003G007082F00AtanRatio_exact q11EdgeS003G007082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G007082F00AtanSeries.lo = N3.frac (177528728889309311134475938011624032959713854838669476768491731825551603453534002311684617589634946907459155893931741872386578233290150772766062251851191) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_01c6d96129519017
  have hBridge5 : q11EdgeS003G007082F00AtanSeries.hi = N3.frac (177528728891405927947252706933858450847652811300129510210855605792150936320115226825539761171718179292061907888162148587670002247225076941827169986298441) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_653e157f23abb7ec
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (177528728889309311134475938011624032959713854838669476768491731825551603453534002311684617589634946907459155893931741872386578233290150772766062251851191 : Int) * 1) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (177528728889309311134475938011624032959713854838669476768491731825551603453534002311684617589634946907459155893931741872386578233290150772766062251851191 : Int) * 1 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS003G007082F00AtanSeries.lo) = N3.frac (177528728889309311134475938011624032959713854838669476768491731825551603453534002311684617589634946907459155893931741872386578233290150772766062251851191) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (177528728891405927947252706933858450847652811300129510210855605792150936320115226825539761171718179292061907888162148587670002247225076941827169986298441 : Int) * 1) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (177528728891405927947252706933858450847652811300129510210855605792150936320115226825539761171718179292061907888162148587670002247225076941827169986298441 : Int) * 1 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS003G007082F00AtanSeries.hi) = N3.frac (177528728891405927947252706933858450847652811300129510210855605792150936320115226825539761171718179292061907888162148587670002247225076941827169986298441) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS003G007082F00AtanShifted.lo = N3.frac (177528728889309311134475938011624032959713854838669476768491731825551603453534002311684617589634946907459155893931741872386578233290150772766062251851191) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_cdbb6d594419d3fd
  have hBridge17 : q11EdgeS003G007082F00AtanShifted.hi = N3.frac (177528728891405927947252706933858450847652811300129510210855605792150936320115226825539761171718179292061907888162148587670002247225076941827169986298441) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_167d539ab686a4e7
  have hInt18 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (177528728889309311134475938011624032959713854838669476768491731825551603453534002311684617589634946907459155893931741872386578233290150772766062251851191 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (177528728889309311134475938011624032959713854838669476768491731825551603453534002311684617589634946907459155893931741872386578233290150772766062251851191 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS003G007082F00AtanSeries.lo) = q11EdgeS003G007082F00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (177528728891405927947252706933858450847652811300129510210855605792150936320115226825539761171718179292061907888162148587670002247225076941827169986298441 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (177528728891405927947252706933858450847652811300129510210855605792150936320115226825539761171718179292061907888162148587670002247225076941827169986298441 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS003G007082F00AtanSeries.hi) = q11EdgeS003G007082F00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS003G007082F00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_79cb6de9eb536ab5 : q11EdgeS003G007082F00AtanPositive.lo = N3.frac (65640178661213812205524895499613000069571896855864219941312987952240857963967216613665674555900368106417300151329086254385534528128777751265197646815493469665899633563) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G007082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ed97f465041a5505 : q11EdgeS003G007082F00AtanPositive.hi = N3.frac (65640178661253801997858427657357887927456606054041509355530841837737237867126528822337894345986092012945701715144813426752048611968571252109724489531880693163062666341) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G007082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G007082F00AtanPositive_exact : atanP q11EdgeS003G007082F00AtanMagnitude = q11EdgeS003G007082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G007082F00AtanMagnitude q11EdgeS003G007082F00AtanReduced q11EdgeS003G007082F00AtanShifted q11EdgeS003G007082F00AtanPositive
    q11EdgeS003G007082F00AtanReduced_exact q11EdgeS003G007082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G007082F00AtanMagnitude = N3.frac (4849611045398772616847) (374431041450000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (374431041450000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 374431041449999999999 rfl
  have hInt7 : (1 : Int) * 374431041450000000000 < (4849611045398772616847 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4475180003948772616846 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G007082F00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G007082F00AtanShifted.lo = N3.frac (177528728889309311134475938011624032959713854838669476768491731825551603453534002311684617589634946907459155893931741872386578233290150772766062251851191) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_cdbb6d594419d3fd
  have hBridge24 : q11EdgeS003G007082F00AtanShifted.hi = N3.frac (177528728891405927947252706933858450847652811300129510210855605792150936320115226825539761171718179292061907888162148587670002247225076941827169986298441) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_167d539ab686a4e7
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) - (177528728891405927947252706933858450847652811300129510210855605792150936320115226825539761171718179292061907888162148587670002247225076941827169986298441 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (65640178661213812205524895499613000069571896855864219941312987952240857963967216613665674555900368106417300151329086254385534528128777751265197646815493469665899633563 : Int) * 100000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G007082F00AtanShifted.hi) = N3.frac (65640178661213812205524895499613000069571896855864219941312987952240857963967216613665674555900368106417300151329086254385534528128777751265197646815493469665899633563) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) - (177528728889309311134475938011624032959713854838669476768491731825551603453534002311684617589634946907459155893931741872386578233290150772766062251851191 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (65640178661253801997858427657357887927456606054041509355530841837737237867126528822337894345986092012945701715144813426752048611968571252109724489531880693163062666341 : Int) * 200000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G007082F00AtanShifted.lo) = N3.frac (65640178661253801997858427657357887927456606054041509355530841837737237867126528822337894345986092012945701715144813426752048611968571252109724489531880693163062666341) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G007082F00AtanPositive.lo = N3.frac (65640178661213812205524895499613000069571896855864219941312987952240857963967216613665674555900368106417300151329086254385534528128777751265197646815493469665899633563) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_79cb6de9eb536ab5
  have hBridge46 : q11EdgeS003G007082F00AtanPositive.hi = N3.frac (65640178661253801997858427657357887927456606054041509355530841837737237867126528822337894345986092012945701715144813426752048611968571252109724489531880693163062666341) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_ed97f465041a5505
  have hInt47 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (65640178661213812205524895499613000069571896855864219941312987952240857963967216613665674555900368106417300151329086254385534528128777751265197646815493469665899633563 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (65640178661213812205524895499613000069571896855864219941312987952240857963967216613665674555900368106417300151329086254385534528128777751265197646815493469665899633563 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G007082F00AtanShifted.hi) = q11EdgeS003G007082F00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (65640178661253801997858427657357887927456606054041509355530841837737237867126528822337894345986092012945701715144813426752048611968571252109724489531880693163062666341 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (65640178661253801997858427657357887927456606054041509355530841837737237867126528822337894345986092012945701715144813426752048611968571252109724489531880693163062666341 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G007082F00AtanShifted.lo) = q11EdgeS003G007082F00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G007082F00AtanValue_exact : atanI q11EdgeS003G007082F00AtanArgument = q11EdgeS003G007082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G007082F00AtanArgument q11EdgeS003G007082F00AtanMagnitude q11EdgeS003G007082F00AtanPositive q11EdgeS003G007082F00AtanValue
    q11EdgeS003G007082F00AtanMagnitude_exact q11EdgeS003G007082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G007082F00AtanArgument = N3.frac (4849611045398772616847) (374431041450000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (374431041450000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 374431041449999999999 rfl
  have hInt7 : (0 : Int) * 374431041450000000000 ≤ (4849611045398772616847 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4849611045398772616847 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G007082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G007082F00AtanPositive.lo = N3.frac (65640178661213812205524895499613000069571896855864219941312987952240857963967216613665674555900368106417300151329086254385534528128777751265197646815493469665899633563) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_79cb6de9eb536ab5
  have hBridge10 : q11EdgeS003G007082F00AtanPositive.hi = N3.frac (65640178661253801997858427657357887927456606054041509355530841837737237867126528822337894345986092012945701715144813426752048611968571252109724489531880693163062666341) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_ed97f465041a5505
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1642385300372 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) ≤ (65640178661213812205524895499613000069571896855864219941312987952240857963967216613665674555900368106417300151329086254385534528128777751265197646815493469665899633563 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 42803803158517378334261941650098643382904076615338136136586667023861926147321634119187272560028412409230948617421329736454303411074694671981273885851384978296052645888 rfl
  have hInt13 : (65640178661213812205524895499613000069571896855864219941312987952240857963967216613665674555900368106417300151329086254385534528128777751265197646815493469665899633563 : Int) * 1099511627776 < ((1642385300372 : Int)+1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1139685419290081060295573104911724192860174427269246829179184615614595719908472867787473818876273791048552667692345678647400984073286831650551419748615021703947354111 rfl
  have hBridge14 : (rdn q11EdgeS003G007082F00AtanPositive.lo) = N3.frac (1642385300372) 1099511627776 := root129_rdn_cert (1642385300372 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1642385300374 : Int)-1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) < (65640178661253801997858427657357887927456606054041509355530841837737237867126528822337894345986092012945701715144813426752048611968571252109724489531880693163062666341 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 42829556243776067209427680860482642435451081634856796694271800462374015889873692160607845227484202815365572330127280718873287533198052703970294197546226466087675887615 rfl
  have hInt17 : (65640178661253801997858427657357887927456606054041509355530841837737237867126528822337894345986092012945701715144813426752048611968571252109724489531880693163062666341 : Int) * 1099511627776 ≤ (1642385300374 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1113932334031392185129833894527725140313169407750586271494051177102505977356414826366901151420483384913928954986394696228416861949928799661531108053773533912324112384 rfl
  have hBridge18 : (rup q11EdgeS003G007082F00AtanPositive.hi) = N3.frac (1642385300374) 1099511627776 := root129_rup_cert (1642385300374 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G007082F00AtanValue.lo = N3.frac (410596325093) (274877906944) := rfl
  have hBridge20 : q11EdgeS003G007082F00AtanValue.hi = N3.frac (821192650187) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1642385300372 : Int) * 274877906944 = (410596325093 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G007082F00AtanPositive.lo) = q11EdgeS003G007082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1642385300374 : Int) * 549755813888 = (821192650187 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G007082F00AtanPositive.hi) = q11EdgeS003G007082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G007082F00 : EV := ⟨⟨((560234238649 : Rat) / 1099511627776), ((560234238653 : Rat) / 1099511627776)⟩, ⟨((291773604999 : Rat) / 274877906944), ((1167094419997 : Rat) / 1099511627776)⟩, ⟨((410596325093 : Rat) / 274877906944), ((821192650187 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS003G007082F00AtU_exact : edge q11EdgeS003G007082F00U q11EdgeS003G007082Y = q11EdgeS003G007082F00 := by
  refine q11Edge082_exact q11EdgeS003G007082F00U q11EdgeS003G007082Y q11EdgeS003G007082F00LogArgument q11EdgeS003G007082F00AtanArgument q11EdgeS003G007082F00LogValue q11EdgeS003G007082F00AtanValue q11EdgeS003G007082F00
    q11EdgeS003G007082F00LogArgument_exact q11EdgeS003G007082F00AtanArgument_exact q11EdgeS003G007082F00LogValue_exact q11EdgeS003G007082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G007082F00U = N3.frac (14548833136196317850541) (5048122173231326045000) := rfl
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
  have hInt18 : (0 : Int) * 5048122173231326045000 ≤ (14548833136196317850541 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14548833136196317850541 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G007082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1009624434646265209 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1009624434646265208 rfl
  have hInt22 : (0 : Int) * 1009624434646265209 ≤ (224658624870000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 224658624870000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G007082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G007082F00LogValue.lo = N3.frac (291773604999) (137438953472) := rfl
  have hBridge25 : q11EdgeS003G007082F00LogValue.hi = N3.frac (1167094419997) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (291773604999 : Int) * (274877906944 : Int) = (291773604999 : Int) * 2 * 137438953472 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G007082F00LogValue.lo) = N3.frac (291773604999) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1167094419997 : Int) * (1099511627776 : Int) = (1167094419997 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G007082F00LogValue.hi) = N3.frac (1167094419997) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G007082F00AtanValue.lo = N3.frac (410596325093) (274877906944) := rfl
  have hBridge37 : q11EdgeS003G007082F00AtanValue.hi = N3.frac (821192650187) (549755813888) := rfl
  have hInt38 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((291773604999 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (16895698055 : Int) * 274877906944 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G007082F00LogValue.lo) - (1 : Rat)) = N3.frac (16895698055) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5048122173231326045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (277523451395084697676646711296000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (14548833136196317850541 : Int) * (16895698055 : Int) * (277523451395084697676646711296000 : Int) = (49162538344350335521109470879551 : Int) * 5048122173231326045000 * 274877906944 := rfl
  have hBridge47 : (q11EdgeS003G007082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G007082F00LogValue.lo) - (1 : Rat))) = N3.frac (49162538344350335521109470879551) (277523451395084697676646711296000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1009624434646265209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2168151964024099200598802432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (224658624870000000 : Int) * (410596325093 : Int) * (2168151964024099200598802432 : Int) = (720656295094287928616484375 : Int) * 1009624434646265209 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS003G007082Y * q11EdgeS003G007082F00AtanValue.lo) = N3.frac (720656295094287928616484375) (2168151964024099200598802432) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (277523451395084697676646711296000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2168151964024099200598802432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (277523451395084697676646711296000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((49162538344350335521109470879551 : Int) * 2168151964024099200598802432 + (720656295094287928616484375 : Int) * 277523451395084697676646711296000) * (277523451395084697676646711296000 : Int) = (141406544116419190384019470879551 : Int) * 277523451395084697676646711296000 * 2168151964024099200598802432 := rfl
  have hBridge57 : ((q11EdgeS003G007082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G007082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS003G007082Y * q11EdgeS003G007082F00AtanValue.lo)) = N3.frac (141406544116419190384019470879551) (277523451395084697676646711296000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1167094419997 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (67582792221 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G007082F00LogValue.hi) - (1 : Rat)) = N3.frac (67582792221) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5048122173231326045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5550469027901693953532934225920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (14548833136196317850541 : Int) * (67582792221 : Int) * (5550469027901693953532934225920000 : Int) = (983250766901555543558385735441561 : Int) * 5048122173231326045000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS003G007082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G007082F00LogValue.hi) - (1 : Rat))) = N3.frac (983250766901555543558385735441561) (5550469027901693953532934225920000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1009624434646265209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4336303928048198401197604864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (224658624870000000 : Int) * (821192650187 : Int) * (4336303928048198401197604864 : Int) = (1441312590190331002739765625 : Int) * 1009624434646265209 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS003G007082Y * q11EdgeS003G007082F00AtanValue.hi) = N3.frac (1441312590190331002739765625) (4336303928048198401197604864) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5550469027901693953532934225920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4336303928048198401197604864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5550469027901693953532934225920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((983250766901555543558385735441561 : Int) * 4336303928048198401197604864 + (1441312590190331002739765625 : Int) * 5550469027901693953532934225920000) * (5550469027901693953532934225920000 : Int) = (2828130882345179227065285735441561 : Int) * 5550469027901693953532934225920000 * 4336303928048198401197604864 := rfl
  have hBridge77 : ((q11EdgeS003G007082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G007082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS003G007082Y * q11EdgeS003G007082F00AtanValue.hi)) = N3.frac (2828130882345179227065285735441561) (5550469027901693953532934225920000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (277523451395084697676646711296000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (560234238649 : Int) * 277523451395084697676646711296000 ≤ (141406544116419190384019470879551 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 54787163750785474189082362904576 rfl
  have hInt80 : (141406544116419190384019470879551 : Int) * 1099511627776 < ((560234238649 : Int)+1) * 277523451395084697676646711296000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 222736287644299223487564348391423 rfl
  have hBridge81 : (rdn ((q11EdgeS003G007082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G007082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS003G007082Y * q11EdgeS003G007082F00AtanValue.lo))) = N3.frac (560234238649) 1099511627776 := root129_rdn_cert (560234238649 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5550469027901693953532934225920000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((560234238653 : Int)-1) * 5550469027901693953532934225920000 < (2828130882345179227065285735441561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2911095098378562732019864972558335 rfl
  have hInt84 : (2828130882345179227065285735441561 : Int) * 1099511627776 ≤ (560234238653 : Int) * 5550469027901693953532934225920000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2639373929523131221513069253361664 rfl
  have hBridge85 : (rup ((q11EdgeS003G007082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G007082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS003G007082Y * q11EdgeS003G007082F00AtanValue.hi))) = N3.frac (560234238653) 1099511627776 := root129_rup_cert (560234238653 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G007082F00.g.lo = N3.frac (560234238649) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (560234238649 : Int) * 1099511627776 = (560234238649 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G007082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G007082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS003G007082Y * q11EdgeS003G007082F00AtanValue.lo))) = q11EdgeS003G007082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G007082F00.g.hi = N3.frac (560234238653) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (560234238653 : Int) * 1099511627776 = (560234238653 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G007082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G007082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS003G007082Y * q11EdgeS003G007082F00AtanValue.hi))) = q11EdgeS003G007082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G007082F00.l.lo = N3.frac (291773604999) (274877906944) := rfl
  have hInt97 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (291773604999 : Int) * 274877906944 = (291773604999 : Int) * 274877906944 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G007082F00LogValue.lo) = q11EdgeS003G007082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G007082F00.l.hi = N3.frac (1167094419997) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1167094419997 : Int) * 1099511627776 = (1167094419997 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G007082F00LogValue.hi) = q11EdgeS003G007082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G007082F00.a.lo = N3.frac (410596325093) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (410596325093 : Int) * 274877906944 = (410596325093 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS003G007082F00AtanValue.lo = q11EdgeS003G007082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G007082F00.a.hi = N3.frac (821192650187) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (821192650187 : Int) * 549755813888 = (821192650187 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS003G007082F00AtanValue.hi = q11EdgeS003G007082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G007082F00_exact : edge (q11EdgeS003G007082X + frequencyEdge 0) q11EdgeS003G007082Y = q11EdgeS003G007082F00 := by
  rw [q11EdgeS003G007082F00U_exact]
  exact q11EdgeS003G007082F00AtU_exact

end Li2Lean.P0.Q11Data
end
