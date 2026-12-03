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
def q11EdgeS003G007082F02U : Rat := ((24645077482658969940541 : Rat) / 5048122173231326045000)
def q11EdgeS003G007082F02LogArgument : Rat := ((608641631569476175373240497378060609075372681 : Rat) / 25483537475869766202967303309095342025000000)
def q11EdgeS003G007082F02AtanArgument : Rat := ((24645077482658969940541 : Rat) / 1123293124350000000000)
theorem q11EdgeS003G007082F02U_exact : q11EdgeS003G007082X + frequencyEdge 2 = q11EdgeS003G007082F02U := by
  have hBridge1 : q11EdgeS003G007082X = N3.frac (12024772049580654828041) (5048122173231326045000) := rfl
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5048122173231326045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5048122173231326045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12024772049580654828041 : Int) * 2 + (5 : Int) * 5048122173231326045000) * (5048122173231326045000 : Int) = (24645077482658969940541 : Int) * 5048122173231326045000 * 2 := rfl
  have hBridge7 : (q11EdgeS003G007082X + frequencyEdge 2) = N3.frac (24645077482658969940541) (5048122173231326045000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G007082F02U = N3.frac (24645077482658969940541) (5048122173231326045000) := rfl
  have hInt9 : (5048122173231326045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5048122173231326045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (24645077482658969940541 : Int) * 5048122173231326045000 = (24645077482658969940541 : Int) * 5048122173231326045000 := rfl
  have hBridge12 : (q11EdgeS003G007082X + frequencyEdge 2) = q11EdgeS003G007082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G007082F02LogArgument_exact : q11EdgeS003G007082F02U ^ 2 + q11EdgeS003G007082Y ^ 2 = q11EdgeS003G007082F02LogArgument := by
  have hBridge1 : q11EdgeS003G007082F02U = N3.frac (24645077482658969940541) (5048122173231326045000) := rfl
  have hInt2 : (5048122173231326045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5048122173231326045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25483537475869766202967303309095342025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (24645077482658969940541 : Int) * (24645077482658969940541 : Int) * (25483537475869766202967303309095342025000000 : Int) = (607379844126264190810317997378060609075372681 : Int) * 5048122173231326045000 * 5048122173231326045000 := rfl
  have hBridge6 : (q11EdgeS003G007082F02U * q11EdgeS003G007082F02U) = N3.frac (607379844126264190810317997378060609075372681) (25483537475869766202967303309095342025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082F02U ^ 2) = (q11EdgeS003G007082F02U * q11EdgeS003G007082F02U) := pow_two q11EdgeS003G007082F02U
  have hBridge8 : (q11EdgeS003G007082F02U ^ 2) = N3.frac (607379844126264190810317997378060609075372681) (25483537475869766202967303309095342025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((607379844126264190810317997378060609075372681 : Int) * 1019341499034790648118692132363813681 + (50471497728479382516900000000000000 : Int) * 25483537475869766202967303309095342025000000) * (25483537475869766202967303309095342025000000 : Int) = (608641631569476175373240497378060609075372681 : Int) * 25483537475869766202967303309095342025000000 * 1019341499034790648118692132363813681 := rfl
  have hBridge21 : ((q11EdgeS003G007082F02U ^ 2) + (q11EdgeS003G007082Y ^ 2)) = N3.frac (608641631569476175373240497378060609075372681) (25483537475869766202967303309095342025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G007082F02LogArgument = N3.frac (608641631569476175373240497378060609075372681) (25483537475869766202967303309095342025000000) := rfl
  have hInt23 : (25483537475869766202967303309095342025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25483537475869766202967303309095342025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (608641631569476175373240497378060609075372681 : Int) * 25483537475869766202967303309095342025000000 = (608641631569476175373240497378060609075372681 : Int) * 25483537475869766202967303309095342025000000 := rfl
  have hBridge26 : ((q11EdgeS003G007082F02U ^ 2) + (q11EdgeS003G007082Y ^ 2)) = q11EdgeS003G007082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G007082F02AtanArgument_exact : q11EdgeS003G007082F02U / q11EdgeS003G007082Y = q11EdgeS003G007082F02AtanArgument := by
  have hBridge1 : q11EdgeS003G007082F02U = N3.frac (24645077482658969940541) (5048122173231326045000) := rfl
  have hBridge2 : q11EdgeS003G007082Y = N3.frac (224658624870000000) (1009624434646265209) := rfl
  have hInt3 : (5048122173231326045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1009624434646265209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1123293124350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (224658624870000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (24645077482658969940541 : Int) * 1009624434646265209 * (1123293124350000000000 : Int) = (24645077482658969940541 : Int) * 5048122173231326045000 * (224658624870000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G007082F02U / q11EdgeS003G007082Y) = N3.frac (24645077482658969940541) (1123293124350000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G007082F02AtanArgument = N3.frac (24645077482658969940541) (1123293124350000000000) := rfl
  have hInt10 : (1123293124350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1123293124350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (24645077482658969940541 : Int) * 1123293124350000000000 = (24645077482658969940541 : Int) * 1123293124350000000000 := rfl
  have hBridge13 : (q11EdgeS003G007082F02U / q11EdgeS003G007082Y) = q11EdgeS003G007082F02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G007082F02LogK : Int := 5
def q11EdgeS003G007082F02LogDown : Rat := ((102579789209 : Rat) / 137438953472)
def q11EdgeS003G007082F02LogUp : Rat := ((820638313673 : Rat) / 1099511627776)
def q11EdgeS003G007082F02LogY : Rat := ((-34859164263 : Rat) / 240018742681)
theorem q11EdgeS003G007082F02LogK_exact : logRed q11EdgeS003G007082F02LogArgument = q11EdgeS003G007082F02LogK := by
  have hBridge1 : q11EdgeS003G007082F02LogArgument = N3.frac (608641631569476175373240497378060609075372681) (25483537475869766202967303309095342025000000) := rfl
  have hInt2 : (25483537475869766202967303309095342025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (10991286808004287405759604473924791404137721 : Int) * 608641631569476175373240497378060609075372681 + (-262512798398035771742633154009657113695065661 : Int) * 25483537475869766202967303309095342025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G007082F02LogArgument.num = (608641631569476175373240497378060609075372681 : Int) ∧ q11EdgeS003G007082F02LogArgument.den = (25483537475869766202967303309095342025000000 : Nat) := N3.canonical hInt2 (10991286808004287405759604473924791404137721) (-262512798398035771742633154009657113695065661) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 148 ≤ 608641631569476175373240497378060609075372681 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (608641631569476175373240497378060609075372681 : Nat) < 2 ^ (148 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 608641631569476175373240497378060609075372681 = 148 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25483537475869766202967303309095342025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25483537475869766202967303309095342025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25483537475869766202967303309095342025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (25483537475869766202967303309095342025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (407736599613916259247476852945525472400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (608641631569476175373240497378060609075372681 : Int) * 1 * (407736599613916259247476852945525472400000000 : Int) = (608641631569476175373240497378060609075372681 : Int) * 25483537475869766202967303309095342025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS003G007082F02LogArgument / pow2z (4 : Int)) = N3.frac (608641631569476175373240497378060609075372681) (407736599613916259247476852945525472400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt40 : 0 < (407736599613916259247476852945525472400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 407736599613916259247476852945525472399999999 rfl
  have hInt41 : (4 : Int) * 407736599613916259247476852945525472400000000 < (608641631569476175373240497378060609075372681 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 194978496252763489129814080352079937626118042 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS003G007082F02LogArgument / pow2z (4 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (148 : Int) - 144 = 4 := rfl
  have he : (Nat.log2 q11EdgeS003G007082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G007082F02LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 608641631569476175373240497378060609075372681 : Int) - (Nat.log2 25483537475869766202967303309095342025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS003G007082F02LogArgument (4) he hBridge42
theorem q11EdgeS003G007082F02LogDown_exact : rdn (q11EdgeS003G007082F02LogArgument / pow2z q11EdgeS003G007082F02LogK) = q11EdgeS003G007082F02LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G007082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS003G007082F02LogK]
  have hBridge8 : pow2z q11EdgeS003G007082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G007082F02LogArgument = N3.frac (608641631569476175373240497378060609075372681) (25483537475869766202967303309095342025000000) := rfl
  have hInt10 : (25483537475869766202967303309095342025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (815473199227832518494953705891050944800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (608641631569476175373240497378060609075372681 : Int) * 1 * (815473199227832518494953705891050944800000000 : Int) = (608641631569476175373240497378060609075372681 : Int) * 25483537475869766202967303309095342025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS003G007082F02LogArgument / pow2z q11EdgeS003G007082F02LogK) = N3.frac (608641631569476175373240497378060609075372681) (815473199227832518494953705891050944800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (815473199227832518494953705891050944800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (820638313672 : Int) * 815473199227832518494953705891050944800000000 ≤ (608641631569476175373240497378060609075372681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 155848714938942979936180857934657454551187456 rfl
  have hInt18 : (608641631569476175373240497378060609075372681 : Int) * 1099511627776 < ((820638313672 : Int)+1) * 815473199227832518494953705891050944800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 659624484288889538558772847956393490248812543 rfl
  have hBridge19 : (rdn (q11EdgeS003G007082F02LogArgument / pow2z q11EdgeS003G007082F02LogK)) = N3.frac (820638313672) 1099511627776 := root129_rdn_cert (820638313672 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G007082F02LogDown = N3.frac (102579789209) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (820638313672 : Int) * 137438953472 = (102579789209 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G007082F02LogArgument / pow2z q11EdgeS003G007082F02LogK)) = q11EdgeS003G007082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G007082F02LogUp_exact : rup (q11EdgeS003G007082F02LogArgument / pow2z q11EdgeS003G007082F02LogK) = q11EdgeS003G007082F02LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G007082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS003G007082F02LogK]
  have hBridge8 : pow2z q11EdgeS003G007082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G007082F02LogArgument = N3.frac (608641631569476175373240497378060609075372681) (25483537475869766202967303309095342025000000) := rfl
  have hInt10 : (25483537475869766202967303309095342025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (815473199227832518494953705891050944800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (608641631569476175373240497378060609075372681 : Int) * 1 * (815473199227832518494953705891050944800000000 : Int) = (608641631569476175373240497378060609075372681 : Int) * 25483537475869766202967303309095342025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS003G007082F02LogArgument / pow2z q11EdgeS003G007082F02LogK) = N3.frac (608641631569476175373240497378060609075372681) (815473199227832518494953705891050944800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (815473199227832518494953705891050944800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((820638313673 : Int)-1) * 815473199227832518494953705891050944800000000 < (608641631569476175373240497378060609075372681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 155848714938942979936180857934657454551187455 rfl
  have hInt18 : (608641631569476175373240497378060609075372681 : Int) * 1099511627776 ≤ (820638313673 : Int) * 815473199227832518494953705891050944800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 659624484288889538558772847956393490248812544 rfl
  have hBridge19 : (rup (q11EdgeS003G007082F02LogArgument / pow2z q11EdgeS003G007082F02LogK)) = N3.frac (820638313673) 1099511627776 := root129_rup_cert (820638313673 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G007082F02LogUp = N3.frac (820638313673) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (820638313673 : Int) * 1099511627776 = (820638313673 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G007082F02LogArgument / pow2z q11EdgeS003G007082F02LogK)) = q11EdgeS003G007082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G007082F02LogY_exact : logCoordinate q11EdgeS003G007082F02LogDown = q11EdgeS003G007082F02LogY := by
  have hBridge1 : q11EdgeS003G007082F02LogDown = N3.frac (102579789209) (137438953472) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((102579789209 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-34859164263 : Int) * 137438953472 * 1 := rfl
  have hBridge7 : (q11EdgeS003G007082F02LogDown - (1 : Rat)) = N3.frac (-34859164263) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((102579789209 : Int) * 1 + (1 : Int) * 137438953472) * (137438953472 : Int) = (240018742681 : Int) * 137438953472 * 1 := rfl
  have hBridge13 : (q11EdgeS003G007082F02LogDown + (1 : Rat)) = N3.frac (240018742681) (137438953472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (240018742681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (240018742681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-34859164263 : Int) * 137438953472 * (240018742681 : Int) = (-34859164263 : Int) * 137438953472 * (240018742681 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G007082F02LogDown - (1 : Rat)) / (q11EdgeS003G007082F02LogDown + (1 : Rat))) = N3.frac (-34859164263) (240018742681) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G007082F02LogDown = ((q11EdgeS003G007082F02LogDown - (1 : Rat)) / (q11EdgeS003G007082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G007082F02LogDown = N3.frac (-34859164263) (240018742681) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G007082F02LogY = N3.frac (-34859164263) (240018742681) := rfl
  have hInt23 : (240018742681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (240018742681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-34859164263 : Int) * 240018742681 = (-34859164263 : Int) * 240018742681 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G007082F02LogDown = q11EdgeS003G007082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G007082F02LogH0 : Rat := ((3195239431558416155033192290122765128831727389145668412760429725330610974748306657812116916924004774590532327424636 : Rat) / 3172645646282808893053145520506038694953212442437413667664578236054586653645933215051709177945792843837461108374005)
def q11EdgeS003G007082F02LogH1 : Rat := ((55779717457827769209004011316461348822046963211181247705924819437473313926885151394006250597 : Rat) / 165216154788906885413966120372715205292745718704122369750980412477216689556962982586732609615)
def q11EdgeS003G007082F02LogH2 : Rat := ((194121236481282167692286484169015306825514261821079185931798747225056 : Rat) / 955962690185485474755000463080782666851303336870824426475571320160405)
def q11EdgeS003G007082F02LogH3 : Rat := ((3374183912969925297545583711197834534787293285 : Rat) / 23231575616900427796784150680605479231654871847)
def q11EdgeS003G007082F02LogH4 : Rat := ((58603219747080213522172 : Rat) / 518480971543512819609849)
def q11EdgeS003G007082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G007082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G007082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G007082F02LogP1 : Rat := ((1215161333114816333169 : Rat) / 57608996838168091067761)
def q11EdgeS003G007082F02LogP2 : Rat := ((1476617065497377625940811098916374809582561 : Rat) / 3318796516700061113826307240086497033093553121)
def q11EdgeS003G007082F02LogP3 : Rat := ((1794327961809881460897789398256243293347241503320523257588265809 : Rat) / 191192538037097094951000092616156533370260667374164885295114264032081)
def q11EdgeS003G007082F02LogP4 : Rat := ((2180397958118086805674161199989161509321928874651169649600813063761430931551075318721 : Rat) / 11014410319260459027597741358181013686183047913608157983398694165147779303797532172448840641)
def q11EdgeS003G007082F02LogP5 : Rat := ((2649535289507597832593019250360856537212495424495562706367736853588262345353156536049560512827483198956849 : Rat) / 634529129256561778610629104101207738990642488487482733532915647210917330729186643010341835589158568767492221674801)
def q11EdgeS003G007082F02LogP6 : Rat := ((3219612834532803422424771341467021546213962771939230352063677314655988097147157754695491866640484382016335649510896488038424481 : Rat) / 36554586601066819473593581144839571404665367263920457886954609211657058856036341027193186567305619341716855329992876186566817407797190561)
theorem q11EdgeS003G007082F02LogH6_exact : hsum (q11EdgeS003G007082F02LogY ^ 2) 6 0 = q11EdgeS003G007082F02LogH6 := by
  have hBridge1 : q11EdgeS003G007082F02LogY = N3.frac (-34859164263) (240018742681) := rfl
  have hInt2 : (240018742681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (240018742681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (57608996838168091067761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-34859164263 : Int) * (-34859164263 : Int) * (57608996838168091067761 : Int) = (1215161333114816333169 : Int) * 240018742681 * 240018742681 := rfl
  have hBridge6 : (q11EdgeS003G007082F02LogY * q11EdgeS003G007082F02LogY) = N3.frac (1215161333114816333169) (57608996838168091067761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082F02LogY ^ 2) = (q11EdgeS003G007082F02LogY * q11EdgeS003G007082F02LogY) := pow_two q11EdgeS003G007082F02LogY
  have hBridge8 : (q11EdgeS003G007082F02LogY ^ 2) = N3.frac (1215161333114816333169) (57608996838168091067761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G007082F02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G007082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G007082F02LogH5_exact : hsum (q11EdgeS003G007082F02LogY ^ 2) 5 1 = q11EdgeS003G007082F02LogH5 := by
  have hBridge1 : q11EdgeS003G007082F02LogY = N3.frac (-34859164263) (240018742681) := rfl
  have hInt2 : (240018742681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (240018742681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (57608996838168091067761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-34859164263 : Int) * (-34859164263 : Int) * (57608996838168091067761 : Int) = (1215161333114816333169 : Int) * 240018742681 * 240018742681 := rfl
  have hBridge6 : (q11EdgeS003G007082F02LogY * q11EdgeS003G007082F02LogY) = N3.frac (1215161333114816333169) (57608996838168091067761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082F02LogY ^ 2) = (q11EdgeS003G007082F02LogY * q11EdgeS003G007082F02LogY) := pow_two q11EdgeS003G007082F02LogY
  have hBridge8 : (q11EdgeS003G007082F02LogY ^ 2) = N3.frac (1215161333114816333169) (57608996838168091067761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G007082F02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G007082F02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (57608996838168091067761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1215161333114816333169 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 57608996838168091067761 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G007082F02LogY ^ 2) * q11EdgeS003G007082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G007082F02LogY ^ 2) * q11EdgeS003G007082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G007082F02LogY ^ 2) * q11EdgeS003G007082F02LogH6)) = q11EdgeS003G007082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G007082F02LogY ^ 2) 5 0 q11EdgeS003G007082F02LogH6 q11EdgeS003G007082F02LogH5 q11EdgeS003G007082F02LogH6_exact hBridge32
theorem q11EdgeS003G007082F02LogH4_exact : hsum (q11EdgeS003G007082F02LogY ^ 2) 4 2 = q11EdgeS003G007082F02LogH4 := by
  have hBridge1 : q11EdgeS003G007082F02LogY = N3.frac (-34859164263) (240018742681) := rfl
  have hInt2 : (240018742681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (240018742681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (57608996838168091067761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-34859164263 : Int) * (-34859164263 : Int) * (57608996838168091067761 : Int) = (1215161333114816333169 : Int) * 240018742681 * 240018742681 := rfl
  have hBridge6 : (q11EdgeS003G007082F02LogY * q11EdgeS003G007082F02LogY) = N3.frac (1215161333114816333169) (57608996838168091067761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082F02LogY ^ 2) = (q11EdgeS003G007082F02LogY * q11EdgeS003G007082F02LogY) := pow_two q11EdgeS003G007082F02LogY
  have hBridge8 : (q11EdgeS003G007082F02LogY ^ 2) = N3.frac (1215161333114816333169) (57608996838168091067761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G007082F02LogH4 = N3.frac (58603219747080213522172) (518480971543512819609849) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G007082F02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (57608996838168091067761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (57608996838168091067761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1215161333114816333169 : Int) * (1 : Int) * (57608996838168091067761 : Int) = (110469212101346939379 : Int) * 57608996838168091067761 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G007082F02LogY ^ 2) * q11EdgeS003G007082F02LogH5) = N3.frac (110469212101346939379) (57608996838168091067761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (57608996838168091067761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (518480971543512819609849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 57608996838168091067761 + (110469212101346939379 : Int) * 9) * (518480971543512819609849 : Int) = (58603219747080213522172 : Int) * 9 * 57608996838168091067761 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G007082F02LogY ^ 2) * q11EdgeS003G007082F02LogH5)) = N3.frac (58603219747080213522172) (518480971543512819609849) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (518480971543512819609849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (518480971543512819609849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (58603219747080213522172 : Int) * 518480971543512819609849 = (58603219747080213522172 : Int) * 518480971543512819609849 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G007082F02LogY ^ 2) * q11EdgeS003G007082F02LogH5)) = q11EdgeS003G007082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G007082F02LogY ^ 2) 4 1 q11EdgeS003G007082F02LogH5 q11EdgeS003G007082F02LogH4 q11EdgeS003G007082F02LogH5_exact hBridge32
theorem q11EdgeS003G007082F02LogH3_exact : hsum (q11EdgeS003G007082F02LogY ^ 2) 3 3 = q11EdgeS003G007082F02LogH3 := by
  have hBridge1 : q11EdgeS003G007082F02LogY = N3.frac (-34859164263) (240018742681) := rfl
  have hInt2 : (240018742681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (240018742681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (57608996838168091067761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-34859164263 : Int) * (-34859164263 : Int) * (57608996838168091067761 : Int) = (1215161333114816333169 : Int) * 240018742681 * 240018742681 := rfl
  have hBridge6 : (q11EdgeS003G007082F02LogY * q11EdgeS003G007082F02LogY) = N3.frac (1215161333114816333169) (57608996838168091067761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082F02LogY ^ 2) = (q11EdgeS003G007082F02LogY * q11EdgeS003G007082F02LogY) := pow_two q11EdgeS003G007082F02LogY
  have hBridge8 : (q11EdgeS003G007082F02LogY ^ 2) = N3.frac (1215161333114816333169) (57608996838168091067761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G007082F02LogH3 = N3.frac (3374183912969925297545583711197834534787293285) (23231575616900427796784150680605479231654871847) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G007082F02LogH4 = N3.frac (58603219747080213522172) (518480971543512819609849) := rfl
  have hInt19 : (57608996838168091067761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (518480971543512819609849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3318796516700061113826307240086497033093553121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1215161333114816333169 : Int) * (58603219747080213522172 : Int) * (3318796516700061113826307240086497033093553121 : Int) = (7912485181409169102753781587333928813391452 : Int) * 57608996838168091067761 * 518480971543512819609849 := rfl
  have hBridge23 : ((q11EdgeS003G007082F02LogY ^ 2) * q11EdgeS003G007082F02LogH4) = N3.frac (7912485181409169102753781587333928813391452) (3318796516700061113826307240086497033093553121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3318796516700061113826307240086497033093553121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (23231575616900427796784150680605479231654871847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3318796516700061113826307240086497033093553121 + (7912485181409169102753781587333928813391452 : Int) * 7) * (23231575616900427796784150680605479231654871847 : Int) = (3374183912969925297545583711197834534787293285 : Int) * 7 * 3318796516700061113826307240086497033093553121 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G007082F02LogY ^ 2) * q11EdgeS003G007082F02LogH4)) = N3.frac (3374183912969925297545583711197834534787293285) (23231575616900427796784150680605479231654871847) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (23231575616900427796784150680605479231654871847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (23231575616900427796784150680605479231654871847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3374183912969925297545583711197834534787293285 : Int) * 23231575616900427796784150680605479231654871847 = (3374183912969925297545583711197834534787293285 : Int) * 23231575616900427796784150680605479231654871847 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G007082F02LogY ^ 2) * q11EdgeS003G007082F02LogH4)) = q11EdgeS003G007082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G007082F02LogY ^ 2) 3 2 q11EdgeS003G007082F02LogH4 q11EdgeS003G007082F02LogH3 q11EdgeS003G007082F02LogH4_exact hBridge32
theorem q11EdgeS003G007082F02LogH2_exact : hsum (q11EdgeS003G007082F02LogY ^ 2) 2 4 = q11EdgeS003G007082F02LogH2 := by
  have hBridge1 : q11EdgeS003G007082F02LogY = N3.frac (-34859164263) (240018742681) := rfl
  have hInt2 : (240018742681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (240018742681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (57608996838168091067761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-34859164263 : Int) * (-34859164263 : Int) * (57608996838168091067761 : Int) = (1215161333114816333169 : Int) * 240018742681 * 240018742681 := rfl
  have hBridge6 : (q11EdgeS003G007082F02LogY * q11EdgeS003G007082F02LogY) = N3.frac (1215161333114816333169) (57608996838168091067761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082F02LogY ^ 2) = (q11EdgeS003G007082F02LogY * q11EdgeS003G007082F02LogY) := pow_two q11EdgeS003G007082F02LogY
  have hBridge8 : (q11EdgeS003G007082F02LogY ^ 2) = N3.frac (1215161333114816333169) (57608996838168091067761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G007082F02LogH2 = N3.frac (194121236481282167692286484169015306825514261821079185931798747225056) (955962690185485474755000463080782666851303336870824426475571320160405) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G007082F02LogH3 = N3.frac (3374183912969925297545583711197834534787293285) (23231575616900427796784150680605479231654871847) := rfl
  have hInt19 : (57608996838168091067761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (23231575616900427796784150680605479231654871847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (191192538037097094951000092616156533370260667374164885295114264032081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1215161333114816333169 : Int) * (3374183912969925297545583711197834534787293285 : Int) * (191192538037097094951000092616156533370260667374164885295114264032081 : Int) = (585739688837014548257278310571754691050718889382860127336896638595 : Int) * 57608996838168091067761 * 23231575616900427796784150680605479231654871847 := rfl
  have hBridge23 : ((q11EdgeS003G007082F02LogY ^ 2) * q11EdgeS003G007082F02LogH3) = N3.frac (585739688837014548257278310571754691050718889382860127336896638595) (191192538037097094951000092616156533370260667374164885295114264032081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (191192538037097094951000092616156533370260667374164885295114264032081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (955962690185485474755000463080782666851303336870824426475571320160405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 191192538037097094951000092616156533370260667374164885295114264032081 + (585739688837014548257278310571754691050718889382860127336896638595 : Int) * 5) * (955962690185485474755000463080782666851303336870824426475571320160405 : Int) = (194121236481282167692286484169015306825514261821079185931798747225056 : Int) * 5 * 191192538037097094951000092616156533370260667374164885295114264032081 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G007082F02LogY ^ 2) * q11EdgeS003G007082F02LogH3)) = N3.frac (194121236481282167692286484169015306825514261821079185931798747225056) (955962690185485474755000463080782666851303336870824426475571320160405) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (955962690185485474755000463080782666851303336870824426475571320160405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (955962690185485474755000463080782666851303336870824426475571320160405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (194121236481282167692286484169015306825514261821079185931798747225056 : Int) * 955962690185485474755000463080782666851303336870824426475571320160405 = (194121236481282167692286484169015306825514261821079185931798747225056 : Int) * 955962690185485474755000463080782666851303336870824426475571320160405 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G007082F02LogY ^ 2) * q11EdgeS003G007082F02LogH3)) = q11EdgeS003G007082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G007082F02LogY ^ 2) 2 3 q11EdgeS003G007082F02LogH3 q11EdgeS003G007082F02LogH2 q11EdgeS003G007082F02LogH3_exact hBridge32
theorem q11EdgeS003G007082F02LogH1_exact : hsum (q11EdgeS003G007082F02LogY ^ 2) 1 5 = q11EdgeS003G007082F02LogH1 := by
  have hBridge1 : q11EdgeS003G007082F02LogY = N3.frac (-34859164263) (240018742681) := rfl
  have hInt2 : (240018742681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (240018742681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (57608996838168091067761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-34859164263 : Int) * (-34859164263 : Int) * (57608996838168091067761 : Int) = (1215161333114816333169 : Int) * 240018742681 * 240018742681 := rfl
  have hBridge6 : (q11EdgeS003G007082F02LogY * q11EdgeS003G007082F02LogY) = N3.frac (1215161333114816333169) (57608996838168091067761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082F02LogY ^ 2) = (q11EdgeS003G007082F02LogY * q11EdgeS003G007082F02LogY) := pow_two q11EdgeS003G007082F02LogY
  have hBridge8 : (q11EdgeS003G007082F02LogY ^ 2) = N3.frac (1215161333114816333169) (57608996838168091067761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G007082F02LogH1 = N3.frac (55779717457827769209004011316461348822046963211181247705924819437473313926885151394006250597) (165216154788906885413966120372715205292745718704122369750980412477216689556962982586732609615) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G007082F02LogH2 = N3.frac (194121236481282167692286484169015306825514261821079185931798747225056) (955962690185485474755000463080782666851303336870824426475571320160405) := rfl
  have hInt19 : (57608996838168091067761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (955962690185485474755000463080782666851303336870824426475571320160405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (55072051596302295137988706790905068430915239568040789916993470825738896518987660862244203205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1215161333114816333169 : Int) * (194121236481282167692286484169015306825514261821079185931798747225056 : Int) * (55072051596302295137988706790905068430915239568040789916993470825738896518987660862244203205 : Int) = (235888620508491357005101508518760130377241214380152596310449537244805802632496843920682464 : Int) * 57608996838168091067761 * 955962690185485474755000463080782666851303336870824426475571320160405 := rfl
  have hBridge23 : ((q11EdgeS003G007082F02LogY ^ 2) * q11EdgeS003G007082F02LogH2) = N3.frac (235888620508491357005101508518760130377241214380152596310449537244805802632496843920682464) (55072051596302295137988706790905068430915239568040789916993470825738896518987660862244203205) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (55072051596302295137988706790905068430915239568040789916993470825738896518987660862244203205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (165216154788906885413966120372715205292745718704122369750980412477216689556962982586732609615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 55072051596302295137988706790905068430915239568040789916993470825738896518987660862244203205 + (235888620508491357005101508518760130377241214380152596310449537244805802632496843920682464 : Int) * 3) * (165216154788906885413966120372715205292745718704122369750980412477216689556962982586732609615 : Int) = (55779717457827769209004011316461348822046963211181247705924819437473313926885151394006250597 : Int) * 3 * 55072051596302295137988706790905068430915239568040789916993470825738896518987660862244203205 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G007082F02LogY ^ 2) * q11EdgeS003G007082F02LogH2)) = N3.frac (55779717457827769209004011316461348822046963211181247705924819437473313926885151394006250597) (165216154788906885413966120372715205292745718704122369750980412477216689556962982586732609615) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (165216154788906885413966120372715205292745718704122369750980412477216689556962982586732609615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (165216154788906885413966120372715205292745718704122369750980412477216689556962982586732609615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (55779717457827769209004011316461348822046963211181247705924819437473313926885151394006250597 : Int) * 165216154788906885413966120372715205292745718704122369750980412477216689556962982586732609615 = (55779717457827769209004011316461348822046963211181247705924819437473313926885151394006250597 : Int) * 165216154788906885413966120372715205292745718704122369750980412477216689556962982586732609615 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G007082F02LogY ^ 2) * q11EdgeS003G007082F02LogH2)) = q11EdgeS003G007082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G007082F02LogY ^ 2) 1 4 q11EdgeS003G007082F02LogH2 q11EdgeS003G007082F02LogH1 q11EdgeS003G007082F02LogH2_exact hBridge32
theorem q11EdgeS003G007082F02LogH0_exact : hsum (q11EdgeS003G007082F02LogY ^ 2) 0 6 = q11EdgeS003G007082F02LogH0 := by
  have hBridge1 : q11EdgeS003G007082F02LogY = N3.frac (-34859164263) (240018742681) := rfl
  have hInt2 : (240018742681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (240018742681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (57608996838168091067761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-34859164263 : Int) * (-34859164263 : Int) * (57608996838168091067761 : Int) = (1215161333114816333169 : Int) * 240018742681 * 240018742681 := rfl
  have hBridge6 : (q11EdgeS003G007082F02LogY * q11EdgeS003G007082F02LogY) = N3.frac (1215161333114816333169) (57608996838168091067761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082F02LogY ^ 2) = (q11EdgeS003G007082F02LogY * q11EdgeS003G007082F02LogY) := pow_two q11EdgeS003G007082F02LogY
  have hBridge8 : (q11EdgeS003G007082F02LogY ^ 2) = N3.frac (1215161333114816333169) (57608996838168091067761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G007082F02LogH0 = N3.frac (3195239431558416155033192290122765128831727389145668412760429725330610974748306657812116916924004774590532327424636) (3172645646282808893053145520506038694953212442437413667664578236054586653645933215051709177945792843837461108374005) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G007082F02LogH1 = N3.frac (55779717457827769209004011316461348822046963211181247705924819437473313926885151394006250597) (165216154788906885413966120372715205292745718704122369750980412477216689556962982586732609615) := rfl
  have hInt19 : (57608996838168091067761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (165216154788906885413966120372715205292745718704122369750980412477216689556962982586732609615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3172645646282808893053145520506038694953212442437413667664578236054586653645933215051709177945792843837461108374005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1215161333114816333169 : Int) * (55779717457827769209004011316461348822046963211181247705924819437473313926885151394006250597 : Int) * (3172645646282808893053145520506038694953212442437413667664578236054586653645933215051709177945792843837461108374005 : Int) = (22593785275607261980046769616726433878514946708254745095851489276024321102373442760407738978211930753071219050631 : Int) * 57608996838168091067761 * 165216154788906885413966120372715205292745718704122369750980412477216689556962982586732609615 := rfl
  have hBridge23 : ((q11EdgeS003G007082F02LogY ^ 2) * q11EdgeS003G007082F02LogH1) = N3.frac (22593785275607261980046769616726433878514946708254745095851489276024321102373442760407738978211930753071219050631) (3172645646282808893053145520506038694953212442437413667664578236054586653645933215051709177945792843837461108374005) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3172645646282808893053145520506038694953212442437413667664578236054586653645933215051709177945792843837461108374005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3172645646282808893053145520506038694953212442437413667664578236054586653645933215051709177945792843837461108374005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3172645646282808893053145520506038694953212442437413667664578236054586653645933215051709177945792843837461108374005 + (22593785275607261980046769616726433878514946708254745095851489276024321102373442760407738978211930753071219050631 : Int) * 1) * (3172645646282808893053145520506038694953212442437413667664578236054586653645933215051709177945792843837461108374005 : Int) = (3195239431558416155033192290122765128831727389145668412760429725330610974748306657812116916924004774590532327424636 : Int) * 1 * 3172645646282808893053145520506038694953212442437413667664578236054586653645933215051709177945792843837461108374005 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G007082F02LogY ^ 2) * q11EdgeS003G007082F02LogH1)) = N3.frac (3195239431558416155033192290122765128831727389145668412760429725330610974748306657812116916924004774590532327424636) (3172645646282808893053145520506038694953212442437413667664578236054586653645933215051709177945792843837461108374005) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3172645646282808893053145520506038694953212442437413667664578236054586653645933215051709177945792843837461108374005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3172645646282808893053145520506038694953212442437413667664578236054586653645933215051709177945792843837461108374005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3195239431558416155033192290122765128831727389145668412760429725330610974748306657812116916924004774590532327424636 : Int) * 3172645646282808893053145520506038694953212442437413667664578236054586653645933215051709177945792843837461108374005 = (3195239431558416155033192290122765128831727389145668412760429725330610974748306657812116916924004774590532327424636 : Int) * 3172645646282808893053145520506038694953212442437413667664578236054586653645933215051709177945792843837461108374005 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G007082F02LogY ^ 2) * q11EdgeS003G007082F02LogH1)) = q11EdgeS003G007082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G007082F02LogY ^ 2) 0 5 q11EdgeS003G007082F02LogH1 q11EdgeS003G007082F02LogH0 q11EdgeS003G007082F02LogH1_exact hBridge32
theorem q11EdgeS003G007082F02LogP0_exact : (q11EdgeS003G007082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G007082F02LogP0 := by
  have hBridge1 : q11EdgeS003G007082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G007082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G007082F02LogP1_exact : (q11EdgeS003G007082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G007082F02LogP1 := by
  have hBridge1 : q11EdgeS003G007082F02LogP1 = N3.frac (1215161333114816333169) (57608996838168091067761) := rfl
  have hBridge2 : q11EdgeS003G007082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G007082F02LogY = N3.frac (-34859164263) (240018742681) := rfl
  have hInt4 : (240018742681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (240018742681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (57608996838168091067761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-34859164263 : Int) * (-34859164263 : Int) * (57608996838168091067761 : Int) = (1215161333114816333169 : Int) * 240018742681 * 240018742681 := rfl
  have hBridge8 : (q11EdgeS003G007082F02LogY * q11EdgeS003G007082F02LogY) = N3.frac (1215161333114816333169) (57608996838168091067761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G007082F02LogY ^ 2) = (q11EdgeS003G007082F02LogY * q11EdgeS003G007082F02LogY) := pow_two q11EdgeS003G007082F02LogY
  have hBridge10 : (q11EdgeS003G007082F02LogY ^ 2) = N3.frac (1215161333114816333169) (57608996838168091067761) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (57608996838168091067761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (57608996838168091067761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (1215161333114816333169 : Int) * (57608996838168091067761 : Int) = (1215161333114816333169 : Int) * 1 * 57608996838168091067761 := rfl
  have hBridge15 : (q11EdgeS003G007082F02LogP0 * (q11EdgeS003G007082F02LogY ^ 2)) = N3.frac (1215161333114816333169) (57608996838168091067761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (57608996838168091067761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (57608996838168091067761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1215161333114816333169 : Int) * 57608996838168091067761 = (1215161333114816333169 : Int) * 57608996838168091067761 := rfl
  have hBridge19 : (q11EdgeS003G007082F02LogP0 * (q11EdgeS003G007082F02LogY ^ 2)) = q11EdgeS003G007082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G007082F02LogY ^ 2) 0 q11EdgeS003G007082F02LogP0 q11EdgeS003G007082F02LogP1 q11EdgeS003G007082F02LogP0_exact hBridge19
theorem q11EdgeS003G007082F02LogP2_exact : (q11EdgeS003G007082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G007082F02LogP2 := by
  have hBridge1 : q11EdgeS003G007082F02LogP2 = N3.frac (1476617065497377625940811098916374809582561) (3318796516700061113826307240086497033093553121) := rfl
  have hBridge2 : q11EdgeS003G007082F02LogP1 = N3.frac (1215161333114816333169) (57608996838168091067761) := rfl
  have hBridge3 : q11EdgeS003G007082F02LogY = N3.frac (-34859164263) (240018742681) := rfl
  have hInt4 : (240018742681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (240018742681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (57608996838168091067761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-34859164263 : Int) * (-34859164263 : Int) * (57608996838168091067761 : Int) = (1215161333114816333169 : Int) * 240018742681 * 240018742681 := rfl
  have hBridge8 : (q11EdgeS003G007082F02LogY * q11EdgeS003G007082F02LogY) = N3.frac (1215161333114816333169) (57608996838168091067761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G007082F02LogY ^ 2) = (q11EdgeS003G007082F02LogY * q11EdgeS003G007082F02LogY) := pow_two q11EdgeS003G007082F02LogY
  have hBridge10 : (q11EdgeS003G007082F02LogY ^ 2) = N3.frac (1215161333114816333169) (57608996838168091067761) := hBridge9.trans hBridge8
  have hInt11 : (57608996838168091067761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (57608996838168091067761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3318796516700061113826307240086497033093553121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1215161333114816333169 : Int) * (1215161333114816333169 : Int) * (3318796516700061113826307240086497033093553121 : Int) = (1476617065497377625940811098916374809582561 : Int) * 57608996838168091067761 * 57608996838168091067761 := rfl
  have hBridge15 : (q11EdgeS003G007082F02LogP1 * (q11EdgeS003G007082F02LogY ^ 2)) = N3.frac (1476617065497377625940811098916374809582561) (3318796516700061113826307240086497033093553121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3318796516700061113826307240086497033093553121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3318796516700061113826307240086497033093553121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1476617065497377625940811098916374809582561 : Int) * 3318796516700061113826307240086497033093553121 = (1476617065497377625940811098916374809582561 : Int) * 3318796516700061113826307240086497033093553121 := rfl
  have hBridge19 : (q11EdgeS003G007082F02LogP1 * (q11EdgeS003G007082F02LogY ^ 2)) = q11EdgeS003G007082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G007082F02LogY ^ 2) 1 q11EdgeS003G007082F02LogP1 q11EdgeS003G007082F02LogP2 q11EdgeS003G007082F02LogP1_exact hBridge19
theorem q11EdgeS003G007082F02LogP3_exact : (q11EdgeS003G007082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G007082F02LogP3 := by
  have hBridge1 : q11EdgeS003G007082F02LogP3 = N3.frac (1794327961809881460897789398256243293347241503320523257588265809) (191192538037097094951000092616156533370260667374164885295114264032081) := rfl
  have hBridge2 : q11EdgeS003G007082F02LogP2 = N3.frac (1476617065497377625940811098916374809582561) (3318796516700061113826307240086497033093553121) := rfl
  have hBridge3 : q11EdgeS003G007082F02LogY = N3.frac (-34859164263) (240018742681) := rfl
  have hInt4 : (240018742681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (240018742681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (57608996838168091067761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-34859164263 : Int) * (-34859164263 : Int) * (57608996838168091067761 : Int) = (1215161333114816333169 : Int) * 240018742681 * 240018742681 := rfl
  have hBridge8 : (q11EdgeS003G007082F02LogY * q11EdgeS003G007082F02LogY) = N3.frac (1215161333114816333169) (57608996838168091067761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G007082F02LogY ^ 2) = (q11EdgeS003G007082F02LogY * q11EdgeS003G007082F02LogY) := pow_two q11EdgeS003G007082F02LogY
  have hBridge10 : (q11EdgeS003G007082F02LogY ^ 2) = N3.frac (1215161333114816333169) (57608996838168091067761) := hBridge9.trans hBridge8
  have hInt11 : (3318796516700061113826307240086497033093553121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (57608996838168091067761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (191192538037097094951000092616156533370260667374164885295114264032081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1476617065497377625940811098916374809582561 : Int) * (1215161333114816333169 : Int) * (191192538037097094951000092616156533370260667374164885295114264032081 : Int) = (1794327961809881460897789398256243293347241503320523257588265809 : Int) * 3318796516700061113826307240086497033093553121 * 57608996838168091067761 := rfl
  have hBridge15 : (q11EdgeS003G007082F02LogP2 * (q11EdgeS003G007082F02LogY ^ 2)) = N3.frac (1794327961809881460897789398256243293347241503320523257588265809) (191192538037097094951000092616156533370260667374164885295114264032081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (191192538037097094951000092616156533370260667374164885295114264032081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (191192538037097094951000092616156533370260667374164885295114264032081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1794327961809881460897789398256243293347241503320523257588265809 : Int) * 191192538037097094951000092616156533370260667374164885295114264032081 = (1794327961809881460897789398256243293347241503320523257588265809 : Int) * 191192538037097094951000092616156533370260667374164885295114264032081 := rfl
  have hBridge19 : (q11EdgeS003G007082F02LogP2 * (q11EdgeS003G007082F02LogY ^ 2)) = q11EdgeS003G007082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G007082F02LogY ^ 2) 2 q11EdgeS003G007082F02LogP2 q11EdgeS003G007082F02LogP3 q11EdgeS003G007082F02LogP2_exact hBridge19
theorem q11EdgeS003G007082F02LogP4_exact : (q11EdgeS003G007082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G007082F02LogP4 := by
  have hBridge1 : q11EdgeS003G007082F02LogP4 = N3.frac (2180397958118086805674161199989161509321928874651169649600813063761430931551075318721) (11014410319260459027597741358181013686183047913608157983398694165147779303797532172448840641) := rfl
  have hBridge2 : q11EdgeS003G007082F02LogP3 = N3.frac (1794327961809881460897789398256243293347241503320523257588265809) (191192538037097094951000092616156533370260667374164885295114264032081) := rfl
  have hBridge3 : q11EdgeS003G007082F02LogY = N3.frac (-34859164263) (240018742681) := rfl
  have hInt4 : (240018742681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (240018742681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (57608996838168091067761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-34859164263 : Int) * (-34859164263 : Int) * (57608996838168091067761 : Int) = (1215161333114816333169 : Int) * 240018742681 * 240018742681 := rfl
  have hBridge8 : (q11EdgeS003G007082F02LogY * q11EdgeS003G007082F02LogY) = N3.frac (1215161333114816333169) (57608996838168091067761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G007082F02LogY ^ 2) = (q11EdgeS003G007082F02LogY * q11EdgeS003G007082F02LogY) := pow_two q11EdgeS003G007082F02LogY
  have hBridge10 : (q11EdgeS003G007082F02LogY ^ 2) = N3.frac (1215161333114816333169) (57608996838168091067761) := hBridge9.trans hBridge8
  have hInt11 : (191192538037097094951000092616156533370260667374164885295114264032081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (57608996838168091067761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11014410319260459027597741358181013686183047913608157983398694165147779303797532172448840641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1794327961809881460897789398256243293347241503320523257588265809 : Int) * (1215161333114816333169 : Int) * (11014410319260459027597741358181013686183047913608157983398694165147779303797532172448840641 : Int) = (2180397958118086805674161199989161509321928874651169649600813063761430931551075318721 : Int) * 191192538037097094951000092616156533370260667374164885295114264032081 * 57608996838168091067761 := rfl
  have hBridge15 : (q11EdgeS003G007082F02LogP3 * (q11EdgeS003G007082F02LogY ^ 2)) = N3.frac (2180397958118086805674161199989161509321928874651169649600813063761430931551075318721) (11014410319260459027597741358181013686183047913608157983398694165147779303797532172448840641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11014410319260459027597741358181013686183047913608157983398694165147779303797532172448840641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11014410319260459027597741358181013686183047913608157983398694165147779303797532172448840641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2180397958118086805674161199989161509321928874651169649600813063761430931551075318721 : Int) * 11014410319260459027597741358181013686183047913608157983398694165147779303797532172448840641 = (2180397958118086805674161199989161509321928874651169649600813063761430931551075318721 : Int) * 11014410319260459027597741358181013686183047913608157983398694165147779303797532172448840641 := rfl
  have hBridge19 : (q11EdgeS003G007082F02LogP3 * (q11EdgeS003G007082F02LogY ^ 2)) = q11EdgeS003G007082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G007082F02LogY ^ 2) 3 q11EdgeS003G007082F02LogP3 q11EdgeS003G007082F02LogP4 q11EdgeS003G007082F02LogP3_exact hBridge19
theorem q11EdgeS003G007082F02LogP5_exact : (q11EdgeS003G007082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G007082F02LogP5 := by
  have hBridge1 : q11EdgeS003G007082F02LogP5 = N3.frac (2649535289507597832593019250360856537212495424495562706367736853588262345353156536049560512827483198956849) (634529129256561778610629104101207738990642488487482733532915647210917330729186643010341835589158568767492221674801) := rfl
  have hBridge2 : q11EdgeS003G007082F02LogP4 = N3.frac (2180397958118086805674161199989161509321928874651169649600813063761430931551075318721) (11014410319260459027597741358181013686183047913608157983398694165147779303797532172448840641) := rfl
  have hBridge3 : q11EdgeS003G007082F02LogY = N3.frac (-34859164263) (240018742681) := rfl
  have hInt4 : (240018742681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (240018742681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (57608996838168091067761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-34859164263 : Int) * (-34859164263 : Int) * (57608996838168091067761 : Int) = (1215161333114816333169 : Int) * 240018742681 * 240018742681 := rfl
  have hBridge8 : (q11EdgeS003G007082F02LogY * q11EdgeS003G007082F02LogY) = N3.frac (1215161333114816333169) (57608996838168091067761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G007082F02LogY ^ 2) = (q11EdgeS003G007082F02LogY * q11EdgeS003G007082F02LogY) := pow_two q11EdgeS003G007082F02LogY
  have hBridge10 : (q11EdgeS003G007082F02LogY ^ 2) = N3.frac (1215161333114816333169) (57608996838168091067761) := hBridge9.trans hBridge8
  have hInt11 : (11014410319260459027597741358181013686183047913608157983398694165147779303797532172448840641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (57608996838168091067761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (634529129256561778610629104101207738990642488487482733532915647210917330729186643010341835589158568767492221674801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2180397958118086805674161199989161509321928874651169649600813063761430931551075318721 : Int) * (1215161333114816333169 : Int) * (634529129256561778610629104101207738990642488487482733532915647210917330729186643010341835589158568767492221674801 : Int) = (2649535289507597832593019250360856537212495424495562706367736853588262345353156536049560512827483198956849 : Int) * 11014410319260459027597741358181013686183047913608157983398694165147779303797532172448840641 * 57608996838168091067761 := rfl
  have hBridge15 : (q11EdgeS003G007082F02LogP4 * (q11EdgeS003G007082F02LogY ^ 2)) = N3.frac (2649535289507597832593019250360856537212495424495562706367736853588262345353156536049560512827483198956849) (634529129256561778610629104101207738990642488487482733532915647210917330729186643010341835589158568767492221674801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (634529129256561778610629104101207738990642488487482733532915647210917330729186643010341835589158568767492221674801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (634529129256561778610629104101207738990642488487482733532915647210917330729186643010341835589158568767492221674801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2649535289507597832593019250360856537212495424495562706367736853588262345353156536049560512827483198956849 : Int) * 634529129256561778610629104101207738990642488487482733532915647210917330729186643010341835589158568767492221674801 = (2649535289507597832593019250360856537212495424495562706367736853588262345353156536049560512827483198956849 : Int) * 634529129256561778610629104101207738990642488487482733532915647210917330729186643010341835589158568767492221674801 := rfl
  have hBridge19 : (q11EdgeS003G007082F02LogP4 * (q11EdgeS003G007082F02LogY ^ 2)) = q11EdgeS003G007082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G007082F02LogY ^ 2) 4 q11EdgeS003G007082F02LogP4 q11EdgeS003G007082F02LogP5 q11EdgeS003G007082F02LogP4_exact hBridge19
theorem q11EdgeS003G007082F02LogP6_exact : (q11EdgeS003G007082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G007082F02LogP6 := by
  have hBridge1 : q11EdgeS003G007082F02LogP6 = N3.frac (3219612834532803422424771341467021546213962771939230352063677314655988097147157754695491866640484382016335649510896488038424481) (36554586601066819473593581144839571404665367263920457886954609211657058856036341027193186567305619341716855329992876186566817407797190561) := rfl
  have hBridge2 : q11EdgeS003G007082F02LogP5 = N3.frac (2649535289507597832593019250360856537212495424495562706367736853588262345353156536049560512827483198956849) (634529129256561778610629104101207738990642488487482733532915647210917330729186643010341835589158568767492221674801) := rfl
  have hBridge3 : q11EdgeS003G007082F02LogY = N3.frac (-34859164263) (240018742681) := rfl
  have hInt4 : (240018742681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (240018742681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (57608996838168091067761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-34859164263 : Int) * (-34859164263 : Int) * (57608996838168091067761 : Int) = (1215161333114816333169 : Int) * 240018742681 * 240018742681 := rfl
  have hBridge8 : (q11EdgeS003G007082F02LogY * q11EdgeS003G007082F02LogY) = N3.frac (1215161333114816333169) (57608996838168091067761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G007082F02LogY ^ 2) = (q11EdgeS003G007082F02LogY * q11EdgeS003G007082F02LogY) := pow_two q11EdgeS003G007082F02LogY
  have hBridge10 : (q11EdgeS003G007082F02LogY ^ 2) = N3.frac (1215161333114816333169) (57608996838168091067761) := hBridge9.trans hBridge8
  have hInt11 : (634529129256561778610629104101207738990642488487482733532915647210917330729186643010341835589158568767492221674801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (57608996838168091067761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (36554586601066819473593581144839571404665367263920457886954609211657058856036341027193186567305619341716855329992876186566817407797190561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2649535289507597832593019250360856537212495424495562706367736853588262345353156536049560512827483198956849 : Int) * (1215161333114816333169 : Int) * (36554586601066819473593581144839571404665367263920457886954609211657058856036341027193186567305619341716855329992876186566817407797190561 : Int) = (3219612834532803422424771341467021546213962771939230352063677314655988097147157754695491866640484382016335649510896488038424481 : Int) * 634529129256561778610629104101207738990642488487482733532915647210917330729186643010341835589158568767492221674801 * 57608996838168091067761 := rfl
  have hBridge15 : (q11EdgeS003G007082F02LogP5 * (q11EdgeS003G007082F02LogY ^ 2)) = N3.frac (3219612834532803422424771341467021546213962771939230352063677314655988097147157754695491866640484382016335649510896488038424481) (36554586601066819473593581144839571404665367263920457886954609211657058856036341027193186567305619341716855329992876186566817407797190561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (36554586601066819473593581144839571404665367263920457886954609211657058856036341027193186567305619341716855329992876186566817407797190561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (36554586601066819473593581144839571404665367263920457886954609211657058856036341027193186567305619341716855329992876186566817407797190561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3219612834532803422424771341467021546213962771939230352063677314655988097147157754695491866640484382016335649510896488038424481 : Int) * 36554586601066819473593581144839571404665367263920457886954609211657058856036341027193186567305619341716855329992876186566817407797190561 = (3219612834532803422424771341467021546213962771939230352063677314655988097147157754695491866640484382016335649510896488038424481 : Int) * 36554586601066819473593581144839571404665367263920457886954609211657058856036341027193186567305619341716855329992876186566817407797190561 := rfl
  have hBridge19 : (q11EdgeS003G007082F02LogP5 * (q11EdgeS003G007082F02LogY ^ 2)) = q11EdgeS003G007082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G007082F02LogY ^ 2) 5 q11EdgeS003G007082F02LogP5 q11EdgeS003G007082F02LogP6 q11EdgeS003G007082F02LogP5_exact hBridge19
def q11EdgeS003G007082F02LogPositive : QI := ⟨((1744483491703 : Rat) / 549755813888), ((1744483491733 : Rat) / 549755813888)⟩
theorem q11EdgeS003G007082F02LogPositive_exact : logPos q11EdgeS003G007082F02LogArgument q11EdgeS003G007082F02LogK = q11EdgeS003G007082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G007082F02LogArgument q11EdgeS003G007082F02LogK q11EdgeS003G007082F02LogDown q11EdgeS003G007082F02LogUp q11EdgeS003G007082F02LogY q11EdgeS003G007082F02LogH0 q11EdgeS003G007082F02LogP6 q11EdgeS003G007082F02LogPositive
    q11EdgeS003G007082F02LogDown_exact q11EdgeS003G007082F02LogUp_exact q11EdgeS003G007082F02LogY_exact q11EdgeS003G007082F02LogH0_exact q11EdgeS003G007082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G007082F02LogDown = N3.frac (102579789209) (137438953472) := rfl
  have hBridge5 : q11EdgeS003G007082F02LogUp = N3.frac (820638313673) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G007082F02LogY = N3.frac (-34859164263) (240018742681) := rfl
  have hBridge7 : q11EdgeS003G007082F02LogH0 = N3.frac (3195239431558416155033192290122765128831727389145668412760429725330610974748306657812116916924004774590532327424636) (3172645646282808893053145520506038694953212442437413667664578236054586653645933215051709177945792843837461108374005) := rfl
  have hBridge8 : q11EdgeS003G007082F02LogP6 = N3.frac (3219612834532803422424771341467021546213962771939230352063677314655988097147157754695491866640484382016335649510896488038424481) (36554586601066819473593581144839571404665367263920457886954609211657058856036341027193186567305619341716855329992876186566817407797190561) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt11 : (0 : Int) * 137438953472 < (102579789209 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 102579789208 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G007082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (240018742681 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 240018742680 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-34859164263 : Int) * 1 < (0 : Int) * 240018742681 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34859164262 rfl
  have hBridge16 : q11EdgeS003G007082F02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G007082F02LogY) = N3.frac (34859164263) (240018742681) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-34859164263) (240018742681))
  have hInt18 : (240018742681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3172645646282808893053145520506038694953212442437413667664578236054586653645933215051709177945792843837461108374005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (761494418993148451855621383143986710430604150555713115546336853857978710691260114825607221290617292751554794359165360404407405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-34859164263 : Int) * (3195239431558416155033192290122765128831727389145668412760429725330610974748306657812116916924004774590532327424636 : Int) * (761494418993148451855621383143986710430604150555713115546336853857978710691260114825607221290617292751554794359165360404407405 : Int) = (-111383376204309574828414924258654622061713542344264978435346305061767739950901766865769115798815007125247654966307086076983268 : Int) * 240018742681 * 3172645646282808893053145520506038694953212442437413667664578236054586653645933215051709177945792843837461108374005 := rfl
  have hBridge22 : (q11EdgeS003G007082F02LogY * q11EdgeS003G007082F02LogH0) = N3.frac (-111383376204309574828414924258654622061713542344264978435346305061767739950901766865769115798815007125247654966307086076983268) (761494418993148451855621383143986710430604150555713115546336853857978710691260114825607221290617292751554794359165360404407405) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (761494418993148451855621383143986710430604150555713115546336853857978710691260114825607221290617292751554794359165360404407405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (761494418993148451855621383143986710430604150555713115546336853857978710691260114825607221290617292751554794359165360404407405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-111383376204309574828414924258654622061713542344264978435346305061767739950901766865769115798815007125247654966307086076983268 : Int) * (761494418993148451855621383143986710430604150555713115546336853857978710691260114825607221290617292751554794359165360404407405 : Int) = (-222766752408619149656829848517309244123427084688529956870692610123535479901803533731538231597630014250495309932614172153966536 : Int) * 1 * 761494418993148451855621383143986710430604150555713115546336853857978710691260114825607221290617292751554794359165360404407405 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G007082F02LogY * q11EdgeS003G007082F02LogH0)) = N3.frac (-222766752408619149656829848517309244123427084688529956870692610123535479901803533731538231597630014250495309932614172153966536) (761494418993148451855621383143986710430604150555713115546336853857978710691260114825607221290617292751554794359165360404407405) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (240018742681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (36554586601066819473593581144839571404665367263920457886954609211657058856036341027193186567305619341716855329992876186566817407797190561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8773785915211787343319537627176542480002702508231285396820655335099627875184258760590644670374553136264874508210063490986673496215185324295381034041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (34859164263 : Int) * (3219612834532803422424771341467021546213962771939230352063677314655988097147157754695491866640484382016335649510896488038424481 : Int) * (8773785915211787343319537627176542480002702508231285396820655335099627875184258760590644670374553136264874508210063490986673496215185324295381034041 : Int) = (112233012662242033364193681952413767476832774011196437896383048547419826415025573854504410524801135038593487555643136284921253638899522503 : Int) * 240018742681 * 36554586601066819473593581144839571404665367263920457886954609211657058856036341027193186567305619341716855329992876186566817407797190561 := rfl
  have hBridge32 : ((-q11EdgeS003G007082F02LogY) * q11EdgeS003G007082F02LogP6) = N3.frac (112233012662242033364193681952413767476832774011196437896383048547419826415025573854504410524801135038593487555643136284921253638899522503) (8773785915211787343319537627176542480002702508231285396820655335099627875184258760590644670374553136264874508210063490986673496215185324295381034041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (240018742681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (240018742681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (57608996838168091067761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-34859164263 : Int) * (-34859164263 : Int) * (57608996838168091067761 : Int) = (1215161333114816333169 : Int) * 240018742681 * 240018742681 := rfl
  have hBridge37 : (q11EdgeS003G007082F02LogY * q11EdgeS003G007082F02LogY) = N3.frac (1215161333114816333169) (57608996838168091067761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G007082F02LogY ^ 2) = (q11EdgeS003G007082F02LogY * q11EdgeS003G007082F02LogY) := pow_two q11EdgeS003G007082F02LogY
  have hBridge39 : (q11EdgeS003G007082F02LogY ^ 2) = N3.frac (1215161333114816333169) (57608996838168091067761) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (57608996838168091067761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (57608996838168091067761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 57608996838168091067761 - (1215161333114816333169 : Int) * 1) * (57608996838168091067761 : Int) = (56393835505053274734592 : Int) * 1 * 57608996838168091067761 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G007082F02LogY ^ 2)) = N3.frac (56393835505053274734592) (57608996838168091067761) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (8773785915211787343319537627176542480002702508231285396820655335099627875184258760590644670374553136264874508210063490986673496215185324295381034041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (57608996838168091067761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (8588718200543145985811294703644326039403958803745621074049249593465220113496403972743273726934915015283821230811211574161004229574419871057682890752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (56393835505053274734592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (112233012662242033364193681952413767476832774011196437896383048547419826415025573854504410524801135038593487555643136284921253638899522503 : Int) * 57608996838168091067761 * (8588718200543145985811294703644326039403958803745621074049249593465220113496403972743273726934915015283821230811211574161004229574419871057682890752 : Int) = (112233012662242033364193681952413767476832774011196437896383048547419826415025573854504410524801135038593487555643136284921253638899522503 : Int) * 8773785915211787343319537627176542480002702508231285396820655335099627875184258760590644670374553136264874508210063490986673496215185324295381034041 * (56393835505053274734592 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G007082F02LogY) * q11EdgeS003G007082F02LogP6) / ((1 : Rat) - (q11EdgeS003G007082F02LogY ^ 2))) = N3.frac (112233012662242033364193681952413767476832774011196437896383048547419826415025573854504410524801135038593487555643136284921253638899522503) (8588718200543145985811294703644326039403958803745621074049249593465220113496403972743273726934915015283821230811211574161004229574419871057682890752) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (8588718200543145985811294703644326039403958803745621074049249593465220113496403972743273726934915015283821230811211574161004229574419871057682890752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (4294359100271572992905647351822163019701979401872810537024624796732610056748201986371636863467457507641910615405605787080502114787209935528841445376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (112233012662242033364193681952413767476832774011196437896383048547419826415025573854504410524801135038593487555643136284921253638899522503 : Int) * (4294359100271572992905647351822163019701979401872810537024624796732610056748201986371636863467457507641910615405605787080502114787209935528841445376 : Int) = (112233012662242033364193681952413767476832774011196437896383048547419826415025573854504410524801135038593487555643136284921253638899522503 : Int) * 1 * 8588718200543145985811294703644326039403958803745621074049249593465220113496403972743273726934915015283821230811211574161004229574419871057682890752 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G007082F02LogY) * q11EdgeS003G007082F02LogP6) / ((1 : Rat) - (q11EdgeS003G007082F02LogY ^ 2)))) = N3.frac (112233012662242033364193681952413767476832774011196437896383048547419826415025573854504410524801135038593487555643136284921253638899522503) (4294359100271572992905647351822163019701979401872810537024624796732610056748201986371636863467457507641910615405605787080502114787209935528841445376) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge61 : (q11EdgeS003G007082F02LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS003G007082F02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G007082F02LogK : Rat) = N3.frac (5) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G007082F02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((820638313673 : Int) * 137438953472 - (102579789209 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge71 : (q11EdgeS003G007082F02LogUp - q11EdgeS003G007082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (820638313672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (102579789209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 137438953472 * (820638313672 : Int) = (1 : Int) * 1099511627776 * (102579789209 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G007082F02LogUp - q11EdgeS003G007082F02LogDown) / q11EdgeS003G007082F02LogDown) = N3.frac (1) (820638313672) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (761494418993148451855621383143986710430604150555713115546336853857978710691260114825607221290617292751554794359165360404407405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (4294359100271572992905647351822163019701979401872810537024624796732610056748201986371636863467457507641910615405605787080502114787209935528841445376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (21471795501357864964528236759110815098509897009364052685123123983663050283741009931858184317337287538209553077028028935402510573936049677644207226880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-222766752408619149656829848517309244123427084688529956870692610123535479901803533731538231597630014250495309932614172153966536 : Int) * 4294359100271572992905647351822163019701979401872810537024624796732610056748201986371636863467457507641910615405605787080502114787209935528841445376 - (112233012662242033364193681952413767476832774011196437896383048547419826415025573854504410524801135038593487555643136284921253638899522503 : Int) * 761494418993148451855621383143986710430604150555713115546336853857978710691260114825607221290617292751554794359165360404407405) * (21471795501357864964528236759110815098509897009364052685123123983663050283741009931858184317337287538209553077028028935402510573936049677644207226880 : Int) = (-6281335796224464418086575486316159407948217910126827000884396865064257711877643691629402767681029947704757245322589725040086264367056790277222419171 : Int) * 761494418993148451855621383143986710430604150555713115546336853857978710691260114825607221290617292751554794359165360404407405 * 4294359100271572992905647351822163019701979401872810537024624796732610056748201986371636863467457507641910615405605787080502114787209935528841445376 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G007082F02LogY * q11EdgeS003G007082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G007082F02LogY) * q11EdgeS003G007082F02LogP6) / ((1 : Rat) - (q11EdgeS003G007082F02LogY ^ 2))))) = N3.frac (-6281335796224464418086575486316159407948217910126827000884396865064257711877643691629402767681029947704757245322589725040086264367056790277222419171) (21471795501357864964528236759110815098509897009364052685123123983663050283741009931858184317337287538209553077028028935402510573936049677644207226880) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G007082F02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (21471795501357864964528236759110815098509897009364052685123123983663050283741009931858184317337287538209553077028028935402510573936049677644207226880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (409541997935445117273869261915413190813253345668107083990538100884686475443668554913676916453119040264311849155960634906816684225769990494617600000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-6281335796224464418086575486316159407948217910126827000884396865064257711877643691629402767681029947704757245322589725040086264367056790277222419171 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 21471795501357864964528236759110815098509897009364052685123123983663050283741009931858184317337287538209553077028028935402510573936049677644207226880) * (409541997935445117273869261915413190813253345668107083990538100884686475443668554913676916453119040264311849155960634906816684225769990494617600000000000000000000 : Int) = (1299557433517554146109829958333591096206441153166957943766860904333297268273507355737018729832912548041666689250185918848646088923085295210340727914091198128985321 : Int) * 21471795501357864964528236759110815098509897009364052685123123983663050283741009931858184317337287538209553077028028935402510573936049677644207226880 * 200000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G007082F02LogY * q11EdgeS003G007082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G007082F02LogY) * q11EdgeS003G007082F02LogP6) / ((1 : Rat) - (q11EdgeS003G007082F02LogY ^ 2))))) + ((q11EdgeS003G007082F02LogK : Rat) * L2.lo)) = N3.frac (1299557433517554146109829958333591096206441153166957943766860904333297268273507355737018729832912548041666689250185918848646088923085295210340727914091198128985321) (409541997935445117273869261915413190813253345668107083990538100884686475443668554913676916453119040264311849155960634906816684225769990494617600000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (761494418993148451855621383143986710430604150555713115546336853857978710691260114825607221290617292751554794359165360404407405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (4294359100271572992905647351822163019701979401872810537024624796732610056748201986371636863467457507641910615405605787080502114787209935528841445376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (21471795501357864964528236759110815098509897009364052685123123983663050283741009931858184317337287538209553077028028935402510573936049677644207226880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-222766752408619149656829848517309244123427084688529956870692610123535479901803533731538231597630014250495309932614172153966536 : Int) * 4294359100271572992905647351822163019701979401872810537024624796732610056748201986371636863467457507641910615405605787080502114787209935528841445376 + (112233012662242033364193681952413767476832774011196437896383048547419826415025573854504410524801135038593487555643136284921253638899522503 : Int) * 761494418993148451855621383143986710430604150555713115546336853857978710691260114825607221290617292751554794359165360404407405) * (21471795501357864964528236759110815098509897009364052685123123983663050283741009931858184317337287538209553077028028935402510573936049677644207226880 : Int) = (-6281335795102134291464155152674222588424080235358499260772432486100427226403445427479147029135985842456745894936654849483654901517844253888227194141 : Int) * 761494418993148451855621383143986710430604150555713115546336853857978710691260114825607221290617292751554794359165360404407405 * 4294359100271572992905647351822163019701979401872810537024624796732610056748201986371636863467457507641910615405605787080502114787209935528841445376 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G007082F02LogY * q11EdgeS003G007082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G007082F02LogY) * q11EdgeS003G007082F02LogP6) / ((1 : Rat) - (q11EdgeS003G007082F02LogY ^ 2))))) = N3.frac (-6281335795102134291464155152674222588424080235358499260772432486100427226403445427479147029135985842456745894936654849483654901517844253888227194141) (21471795501357864964528236759110815098509897009364052685123123983663050283741009931858184317337287538209553077028028935402510573936049677644207226880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (21471795501357864964528236759110815098509897009364052685123123983663050283741009931858184317337287538209553077028028935402510573936049677644207226880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (820638313672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (21471795501357864964528236759110815098509897009364052685123123983663050283741009931858184317337287538209553077028028935402510573936049677644207226880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-6281335795102134291464155152674222588424080235358499260772432486100427226403445427479147029135985842456745894936654849483654901517844253888227194141 : Int) * 820638313672 + (1 : Int) * 21471795501357864964528236759110815098509897009364052685123123983663050283741009931858184317337287538209553077028028935402510573936049677644207226880) * (21471795501357864964528236759110815098509897009364052685123123983663050283741009931858184317337287538209553077028028935402510573936049677644207226880 : Int) = (-6281335795075969542458858401883879193589186566715634725539163301642588938724089027550481367166344340386468805464494963924257937511500388778345379101 : Int) * 21471795501357864964528236759110815098509897009364052685123123983663050283741009931858184317337287538209553077028028935402510573936049677644207226880 * 820638313672 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G007082F02LogY * q11EdgeS003G007082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G007082F02LogY) * q11EdgeS003G007082F02LogP6) / ((1 : Rat) - (q11EdgeS003G007082F02LogY ^ 2))))) + ((q11EdgeS003G007082F02LogUp - q11EdgeS003G007082F02LogDown) / q11EdgeS003G007082F02LogDown)) = N3.frac (-6281335795075969542458858401883879193589186566715634725539163301642588938724089027550481367166344340386468805464494963924257937511500388778345379101) (21471795501357864964528236759110815098509897009364052685123123983663050283741009931858184317337287538209553077028028935402510573936049677644207226880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G007082F02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (21471795501357864964528236759110815098509897009364052685123123983663050283741009931858184317337287538209553077028028935402510573936049677644207226880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (409541997935445117273869261915413190813253345668107083990538100884686475443668554913676916453119040264311849155960634906816684225769990494617600000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-6281335795075969542458858401883879193589186566715634725539163301642588938724089027550481367166344340386468805464494963924257937511500388778345379101 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 21471795501357864964528236759110815098509897009364052685123123983663050283741009931858184317337287538209553077028028935402510573936049677644207226880) * (409541997935445117273869261915413190813253345668107083990538100884686475443668554913676916453119040264311849155960634906816684225769990494617600000000000000000000 : Int) = (1299557433539459947420084552410492904738806428115206737384830093947945878132576613167996296588844224085703160835360120791221087630679147180553465816535660874427159 : Int) * 21471795501357864964528236759110815098509897009364052685123123983663050283741009931858184317337287538209553077028028935402510573936049677644207226880 * 100000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G007082F02LogY * q11EdgeS003G007082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G007082F02LogY) * q11EdgeS003G007082F02LogP6) / ((1 : Rat) - (q11EdgeS003G007082F02LogY ^ 2))))) + ((q11EdgeS003G007082F02LogUp - q11EdgeS003G007082F02LogDown) / q11EdgeS003G007082F02LogDown)) + ((q11EdgeS003G007082F02LogK : Rat) * L2.hi)) = N3.frac (1299557433539459947420084552410492904738806428115206737384830093947945878132576613167996296588844224085703160835360120791221087630679147180553465816535660874427159) (409541997935445117273869261915413190813253345668107083990538100884686475443668554913676916453119040264311849155960634906816684225769990494617600000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (409541997935445117273869261915413190813253345668107083990538100884686475443668554913676916453119040264311849155960634906816684225769990494617600000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (3488966983406 : Int) * 409541997935445117273869261915413190813253345668107083990538100884686475443668554913676916453119040264311849155960634906816684225769990494617600000000000000000000 ≤ (1299557433517554146109829958333591096206441153166957943766860904333297268273507355737018729832912548041666689250185918848646088923085295210340727914091198128985321 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 390629920553334467290120721746733534063915756588311478926419387915660363848345890851021265550777301374996948988390336141567417203968304895588742514775899919876096 rfl
  have hInt115 : (1299557433517554146109829958333591096206441153166957943766860904333297268273507355737018729832912548041666689250185918848646088923085295210340727914091198128985321 : Int) * 1099511627776 < ((3488966983406 : Int)+1) * 409541997935445117273869261915413190813253345668107083990538100884686475443668554913676916453119040264311849155960634906816684225769990494617600000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18912077382110649983748540168679656749337589079795605064118712969026111595322664062655650902341738889314900167570298765249267021801685599028857485224100080123903 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G007082F02LogY * q11EdgeS003G007082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G007082F02LogY) * q11EdgeS003G007082F02LogP6) / ((1 : Rat) - (q11EdgeS003G007082F02LogY ^ 2))))) + ((q11EdgeS003G007082F02LogK : Rat) * L2.lo))) = N3.frac (3488966983406) 1099511627776 := root129_rdn_cert (3488966983406 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (409541997935445117273869261915413190813253345668107083990538100884686475443668554913676916453119040264311849155960634906816684225769990494617600000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((3488966983466 : Int)-1) * 409541997935445117273869261915413190813253345668107083990538100884686475443668554913676916453119040264311849155960634906816684225769990494617600000000000000000000 < (1299557433539459947420084552410492904738806428115206737384830093947945878132576613167996296588844224085703160835360120791221087630679147180553465816535660874427159 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 313335298737734882608269891076584313848793593691577480102558636119959506925629541698224025435199055907055655189090982586995479942130981839513465193321123633168383 rfl
  have hInt119 : (1299557433539459947420084552410492904738806428115206737384830093947945878132576613167996296588844224085703160835360120791221087630679147180553465816535660874427159 : Int) * 1099511627776 ≤ (3488966983466 : Int) * 409541997935445117273869261915413190813253345668107083990538100884686475443668554913676916453119040264311849155960634906816684225769990494617600000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 96206699197710234665599370838828876964459751976529603887979464764726968518039013215452891017919984357256193966869652319821204283639008655104134806678876366831616 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G007082F02LogY * q11EdgeS003G007082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G007082F02LogY) * q11EdgeS003G007082F02LogP6) / ((1 : Rat) - (q11EdgeS003G007082F02LogY ^ 2))))) + ((q11EdgeS003G007082F02LogUp - q11EdgeS003G007082F02LogDown) / q11EdgeS003G007082F02LogDown)) + ((q11EdgeS003G007082F02LogK : Rat) * L2.hi))) = N3.frac (3488966983466) 1099511627776 := root129_rup_cert (3488966983466 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G007082F02LogPositive.lo = N3.frac (1744483491703) (549755813888) := rfl
  have hBridge122 : q11EdgeS003G007082F02LogPositive.hi = N3.frac (1744483491733) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (3488966983406 : Int) * 549755813888 = (1744483491703 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G007082F02LogY * q11EdgeS003G007082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G007082F02LogY) * q11EdgeS003G007082F02LogP6) / ((1 : Rat) - (q11EdgeS003G007082F02LogY ^ 2))))) + ((q11EdgeS003G007082F02LogK : Rat) * L2.lo))) = q11EdgeS003G007082F02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (3488966983466 : Int) * 549755813888 = (1744483491733 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G007082F02LogY * q11EdgeS003G007082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G007082F02LogY) * q11EdgeS003G007082F02LogP6) / ((1 : Rat) - (q11EdgeS003G007082F02LogY ^ 2))))) + ((q11EdgeS003G007082F02LogUp - q11EdgeS003G007082F02LogDown) / q11EdgeS003G007082F02LogDown)) + ((q11EdgeS003G007082F02LogK : Rat) * L2.hi))) = q11EdgeS003G007082F02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G007082F02LogValue : QI := ⟨((1744483491703 : Rat) / 549755813888), ((1744483491733 : Rat) / 549755813888)⟩
theorem q11EdgeS003G007082F02LogValue_exact : logI q11EdgeS003G007082F02LogArgument = q11EdgeS003G007082F02LogValue := by
  refine q11LogI082_exact q11EdgeS003G007082F02LogArgument q11EdgeS003G007082F02LogK q11EdgeS003G007082F02LogPositive q11EdgeS003G007082F02LogValue q11EdgeS003G007082F02LogK_exact q11EdgeS003G007082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G007082F02LogArgument = N3.frac (608641631569476175373240497378060609075372681) (25483537475869766202967303309095342025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25483537475869766202967303309095342025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25483537475869766202967303309095342024999999 rfl
  have hInt7 : (0 : Int) * 25483537475869766202967303309095342025000000 < (608641631569476175373240497378060609075372681 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 608641631569476175373240497378060609075372680 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G007082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G007082F02LogPositive.lo = N3.frac (1744483491703) (549755813888) := rfl
  have hBridge10 : q11EdgeS003G007082F02LogPositive.hi = N3.frac (1744483491733) (549755813888) := rfl
  have hBridge11 : q11EdgeS003G007082F02LogValue.lo = N3.frac (1744483491703) (549755813888) := rfl
  have hBridge12 : q11EdgeS003G007082F02LogValue.hi = N3.frac (1744483491733) (549755813888) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1744483491703 : Int) * 549755813888 = (1744483491703 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS003G007082F02LogPositive.lo = q11EdgeS003G007082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1744483491733 : Int) * 549755813888 = (1744483491733 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS003G007082F02LogPositive.hi = q11EdgeS003G007082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G007082F02AtanMagnitude : Rat := ((24645077482658969940541 : Rat) / 1123293124350000000000)
def q11EdgeS003G007082F02AtanReduced : Rat := ((1123293124350000000000 : Rat) / 24645077482658969940541)
def q11EdgeS003G007082F02AtanRatio : Rat := ((1123293124350000000000 : Rat) / 24645077482658969940541)
def q11EdgeS003G007082F02AtanDown : Rat := ((50114423559 : Rat) / 1099511627776)
def q11EdgeS003G007082F02AtanUp : Rat := ((6264302945 : Rat) / 137438953472)
def q11EdgeS003G007082F02AtanIndex : Nat := 0
theorem q11EdgeS003G007082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G007082F02AtanArgument = q11EdgeS003G007082F02AtanMagnitude := by
  have hBridge1 : q11EdgeS003G007082F02AtanArgument = N3.frac (24645077482658969940541) (1123293124350000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1123293124350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1123293124349999999999 rfl
  have hInt5 : (0 : Int) * 1123293124350000000000 ≤ (24645077482658969940541 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24645077482658969940541 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G007082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G007082F02AtanMagnitude = N3.frac (24645077482658969940541) (1123293124350000000000) := rfl
  have hInt8 : (1123293124350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1123293124350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (24645077482658969940541 : Int) * 1123293124350000000000 = (24645077482658969940541 : Int) * 1123293124350000000000 := rfl
  have hBridge11 : q11EdgeS003G007082F02AtanArgument = q11EdgeS003G007082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G007082F02AtanReduced_exact : q11AtanPArg082 q11EdgeS003G007082F02AtanMagnitude = q11EdgeS003G007082F02AtanReduced := by
  have hBridge1 : q11EdgeS003G007082F02AtanMagnitude = N3.frac (24645077482658969940541) (1123293124350000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1123293124350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1123293124349999999999 rfl
  have hInt5 : (1 : Int) * 1123293124350000000000 < (24645077482658969940541 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23521784358308969940540 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G007082F02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1123293124350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (24645077482658969940541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (24645077482658969940541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1123293124350000000000 * (24645077482658969940541 : Int) = (1123293124350000000000 : Int) * 1 * (24645077482658969940541 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G007082F02AtanMagnitude) = N3.frac (1123293124350000000000) (24645077482658969940541) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G007082F02AtanReduced = N3.frac (1123293124350000000000) (24645077482658969940541) := rfl
  have hInt14 : (24645077482658969940541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (24645077482658969940541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1123293124350000000000 : Int) * 24645077482658969940541 = (1123293124350000000000 : Int) * 24645077482658969940541 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G007082F02AtanMagnitude) = q11EdgeS003G007082F02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G007082F02AtanIndex_exact : atIdx q11EdgeS003G007082F02AtanReduced = q11EdgeS003G007082F02AtanIndex := by
  have hBridge1 : q11EdgeS003G007082F02AtanReduced = N3.frac (1123293124350000000000) (24645077482658969940541) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (24645077482658969940541 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24645077482658969940540 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (1123293124350000000000 : Int) * 8 < (1 : Int) * 24645077482658969940541 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15658732487858969940540 rfl
  have hBridge13 : q11EdgeS003G007082F02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS003G007082F02AtanIndex]
theorem q11EdgeS003G007082F02AtanRatio_exact : (q11EdgeS003G007082F02AtanReduced - (q11EdgeS003G007082F02AtanIndex : Rat) / 4) / (1 + q11EdgeS003G007082F02AtanReduced * ((q11EdgeS003G007082F02AtanIndex : Rat) / 4)) = q11EdgeS003G007082F02AtanRatio := by
  have hBridge1 : q11EdgeS003G007082F02AtanReduced = N3.frac (1123293124350000000000) (24645077482658969940541) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS003G007082F02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS003G007082F02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS003G007082F02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G007082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (24645077482658969940541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (24645077482658969940541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1123293124350000000000 : Int) * 1 - (0 : Int) * 24645077482658969940541) * (24645077482658969940541 : Int) = (1123293124350000000000 : Int) * 24645077482658969940541 * 1 := rfl
  have hBridge16 : (q11EdgeS003G007082F02AtanReduced - ((q11EdgeS003G007082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (1123293124350000000000) (24645077482658969940541) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (24645077482658969940541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1123293124350000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 24645077482658969940541 * 1 := rfl
  have hBridge22 : (q11EdgeS003G007082F02AtanReduced * ((q11EdgeS003G007082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G007082F02AtanReduced * ((q11EdgeS003G007082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (24645077482658969940541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (24645077482658969940541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1123293124350000000000 : Int) * 1 * (24645077482658969940541 : Int) = (1123293124350000000000 : Int) * 24645077482658969940541 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G007082F02AtanReduced - ((q11EdgeS003G007082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G007082F02AtanReduced * ((q11EdgeS003G007082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1123293124350000000000) (24645077482658969940541) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G007082F02AtanRatio = N3.frac (1123293124350000000000) (24645077482658969940541) := rfl
  have hInt35 : (24645077482658969940541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (24645077482658969940541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (1123293124350000000000 : Int) * 24645077482658969940541 = (1123293124350000000000 : Int) * 24645077482658969940541 := rfl
  have hBridge38 : ((q11EdgeS003G007082F02AtanReduced - ((q11EdgeS003G007082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G007082F02AtanReduced * ((q11EdgeS003G007082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G007082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G007082F02AtanDown_exact : rdn q11EdgeS003G007082F02AtanRatio = q11EdgeS003G007082F02AtanDown := by
  have hBridge1 : q11EdgeS003G007082F02AtanRatio = N3.frac (1123293124350000000000) (24645077482658969940541) := rfl
  have hInt2 : 0 < (24645077482658969940541 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (50114423559 : Int) * 24645077482658969940541 ≤ (1123293124350000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13312184794679280394581 rfl
  have hInt4 : (1123293124350000000000 : Int) * 1099511627776 < ((50114423559 : Int)+1) * 24645077482658969940541 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11332892687979689545959 rfl
  have hBridge5 : (rdn q11EdgeS003G007082F02AtanRatio) = N3.frac (50114423559) 1099511627776 := root129_rdn_cert (50114423559 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G007082F02AtanDown = N3.frac (50114423559) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (50114423559 : Int) * 1099511627776 = (50114423559 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G007082F02AtanRatio) = q11EdgeS003G007082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G007082F02AtanUp_exact : rup q11EdgeS003G007082F02AtanRatio = q11EdgeS003G007082F02AtanUp := by
  have hBridge1 : q11EdgeS003G007082F02AtanRatio = N3.frac (1123293124350000000000) (24645077482658969940541) := rfl
  have hInt2 : 0 < (24645077482658969940541 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((50114423560 : Int)-1) * 24645077482658969940541 < (1123293124350000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13312184794679280394580 rfl
  have hInt4 : (1123293124350000000000 : Int) * 1099511627776 ≤ (50114423560 : Int) * 24645077482658969940541 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11332892687979689545960 rfl
  have hBridge5 : (rup q11EdgeS003G007082F02AtanRatio) = N3.frac (50114423560) 1099511627776 := root129_rup_cert (50114423560 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G007082F02AtanUp = N3.frac (6264302945) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (50114423560 : Int) * 137438953472 = (6264302945 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G007082F02AtanRatio) = q11EdgeS003G007082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G007082F02AtanH0 : Rat := ((993478623908387374490666358980146110341936773190726546518330016668946747488281709444870767552420817017891741558102518164237 : Rat) / (385 * 2 ^ 400))
def q11EdgeS003G007082F02AtanH1 : Rat := ((821331497767716126303936993207950076198425100611112567302387013007983812114289225295891066270539049 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS003G007082F02AtanH2 : Rat := ((135845672328381306035697547419315469938016904632169306524178286503864959277 : Rat) / (385 * 2 ^ 240))
def q11EdgeS003G007082F02AtanH3 : Rat := ((16050586098396469202918347711945633650758718877095 : Rat) / (77 * 2 ^ 160))
def q11EdgeS003G007082F02AtanH4 : Rat := ((13275580916723063233729607 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G007082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G007082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G007082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G007082F02AtanP1 : Rat := ((2511455448650854226481 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G007082F02AtanP2 : Rat := ((6307408470558063490322677861104180841643361 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G007082F02AtanP3 : Rat := ((15840775370249599614305560267610335798703949434723657276524042641 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G007082F02AtanP4 : Rat := ((39783401614467609671629477607651117152717317611539371773267952552427161061507115376321 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G007082F02AtanP5 : Rat := ((99914240750519869013918625246586842715644033581194243807782876456765697843152097514407962089141025678556401 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G007082F02AtanP6 : Rat := ((250930164330706339745368337449886316600869520367267740871527537740179396411571609103946063373923367498913825104462432521586254881 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G007082F02AtanH6_exact : hsum (-q11EdgeS003G007082F02AtanDown ^ 2) 6 0 = q11EdgeS003G007082F02AtanH6 := by
  have hBridge1 : q11EdgeS003G007082F02AtanDown = N3.frac (50114423559) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (50114423559 : Int) * (50114423559 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2511455448650854226481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G007082F02AtanDown * q11EdgeS003G007082F02AtanDown) = N3.frac (2511455448650854226481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082F02AtanDown ^ 2) = (q11EdgeS003G007082F02AtanDown * q11EdgeS003G007082F02AtanDown) := pow_two q11EdgeS003G007082F02AtanDown
  have hBridge8 : (q11EdgeS003G007082F02AtanDown ^ 2) = N3.frac (2511455448650854226481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G007082F02AtanDown ^ 2)) = N3.frac (-2511455448650854226481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2511455448650854226481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G007082F02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G007082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G007082F02AtanH5_exact : hsum (-q11EdgeS003G007082F02AtanDown ^ 2) 5 1 = q11EdgeS003G007082F02AtanH5 := by
  have hBridge1 : q11EdgeS003G007082F02AtanDown = N3.frac (50114423559) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (50114423559 : Int) * (50114423559 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2511455448650854226481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G007082F02AtanDown * q11EdgeS003G007082F02AtanDown) = N3.frac (2511455448650854226481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082F02AtanDown ^ 2) = (q11EdgeS003G007082F02AtanDown * q11EdgeS003G007082F02AtanDown) := pow_two q11EdgeS003G007082F02AtanDown
  have hBridge8 : (q11EdgeS003G007082F02AtanDown ^ 2) = N3.frac (2511455448650854226481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G007082F02AtanDown ^ 2)) = N3.frac (-2511455448650854226481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2511455448650854226481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G007082F02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G007082F02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-2511455448650854226481 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G007082F02AtanDown ^ 2)) * q11EdgeS003G007082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G007082F02AtanDown ^ 2)) * q11EdgeS003G007082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G007082F02AtanDown ^ 2)) * q11EdgeS003G007082F02AtanH6)) = q11EdgeS003G007082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G007082F02AtanDown ^ 2) 5 0 q11EdgeS003G007082F02AtanH6 q11EdgeS003G007082F02AtanH5 q11EdgeS003G007082F02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_e11a1a1c70426e2d : q11EdgeS003G007082F02AtanH4 = N3.frac (13275580916723063233729607) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G007082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G007082F02AtanH4_exact : hsum (-q11EdgeS003G007082F02AtanDown ^ 2) 4 2 = q11EdgeS003G007082F02AtanH4 := by
  have hBridge1 : q11EdgeS003G007082F02AtanDown = N3.frac (50114423559) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (50114423559 : Int) * (50114423559 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2511455448650854226481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G007082F02AtanDown * q11EdgeS003G007082F02AtanDown) = N3.frac (2511455448650854226481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082F02AtanDown ^ 2) = (q11EdgeS003G007082F02AtanDown * q11EdgeS003G007082F02AtanDown) := pow_two q11EdgeS003G007082F02AtanDown
  have hBridge8 : (q11EdgeS003G007082F02AtanDown ^ 2) = N3.frac (2511455448650854226481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G007082F02AtanDown ^ 2)) = N3.frac (-2511455448650854226481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2511455448650854226481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G007082F02AtanH4 = N3.frac (13275580916723063233729607) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e11a1a1c70426e2d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G007082F02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2511455448650854226481 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-2511455448650854226481 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G007082F02AtanDown ^ 2)) * q11EdgeS003G007082F02AtanH5) = N3.frac (-2511455448650854226481) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-2511455448650854226481 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13275580916723063233729607 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G007082F02AtanDown ^ 2)) * q11EdgeS003G007082F02AtanH5)) = N3.frac (13275580916723063233729607) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13275580916723063233729607 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13275580916723063233729607 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G007082F02AtanDown ^ 2)) * q11EdgeS003G007082F02AtanH5)) = q11EdgeS003G007082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G007082F02AtanDown ^ 2) 4 1 q11EdgeS003G007082F02AtanH5 q11EdgeS003G007082F02AtanH4 q11EdgeS003G007082F02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_c3727093eafc57c9 : q11EdgeS003G007082F02AtanH3 = N3.frac (16050586098396469202918347711945633650758718877095) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G007082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G007082F02AtanH3_exact : hsum (-q11EdgeS003G007082F02AtanDown ^ 2) 3 3 = q11EdgeS003G007082F02AtanH3 := by
  have hBridge1 : q11EdgeS003G007082F02AtanDown = N3.frac (50114423559) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (50114423559 : Int) * (50114423559 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2511455448650854226481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G007082F02AtanDown * q11EdgeS003G007082F02AtanDown) = N3.frac (2511455448650854226481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082F02AtanDown ^ 2) = (q11EdgeS003G007082F02AtanDown * q11EdgeS003G007082F02AtanDown) := pow_two q11EdgeS003G007082F02AtanDown
  have hBridge8 : (q11EdgeS003G007082F02AtanDown ^ 2) = N3.frac (2511455448650854226481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G007082F02AtanDown ^ 2)) = N3.frac (-2511455448650854226481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2511455448650854226481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G007082F02AtanH3 = N3.frac (16050586098396469202918347711945633650758718877095) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c3727093eafc57c9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G007082F02AtanH4 = N3.frac (13275580916723063233729607) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e11a1a1c70426e2d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2511455448650854226481 : Int) * (13275580916723063233729607 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-3704558891923271046026492561925652208077013663 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G007082F02AtanDown ^ 2)) * q11EdgeS003G007082F02AtanH4) = N3.frac (-3704558891923271046026492561925652208077013663) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-3704558891923271046026492561925652208077013663 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16050586098396469202918347711945633650758718877095 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G007082F02AtanDown ^ 2)) * q11EdgeS003G007082F02AtanH4)) = N3.frac (16050586098396469202918347711945633650758718877095) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16050586098396469202918347711945633650758718877095 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16050586098396469202918347711945633650758718877095 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G007082F02AtanDown ^ 2)) * q11EdgeS003G007082F02AtanH4)) = q11EdgeS003G007082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G007082F02AtanDown ^ 2) 3 2 q11EdgeS003G007082F02AtanH4 q11EdgeS003G007082F02AtanH3 q11EdgeS003G007082F02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_6e1d61aa7aa6a98c : q11EdgeS003G007082F02AtanH2 = N3.frac (135845672328381306035697547419315469938016904632169306524178286503864959277) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G007082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G007082F02AtanH2_exact : hsum (-q11EdgeS003G007082F02AtanDown ^ 2) 2 4 = q11EdgeS003G007082F02AtanH2 := by
  have hBridge1 : q11EdgeS003G007082F02AtanDown = N3.frac (50114423559) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (50114423559 : Int) * (50114423559 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2511455448650854226481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G007082F02AtanDown * q11EdgeS003G007082F02AtanDown) = N3.frac (2511455448650854226481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082F02AtanDown ^ 2) = (q11EdgeS003G007082F02AtanDown * q11EdgeS003G007082F02AtanDown) := pow_two q11EdgeS003G007082F02AtanDown
  have hBridge8 : (q11EdgeS003G007082F02AtanDown ^ 2) = N3.frac (2511455448650854226481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G007082F02AtanDown ^ 2)) = N3.frac (-2511455448650854226481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2511455448650854226481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G007082F02AtanH2 = N3.frac (135845672328381306035697547419315469938016904632169306524178286503864959277) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_6e1d61aa7aa6a98c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G007082F02AtanH3 = N3.frac (16050586098396469202918347711945633650758718877095) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c3727093eafc57c9
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-2511455448650854226481 : Int) * (16050586098396469202918347711945633650758718877095 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-40310331910857468443272027577851156139871085450670650237078199133352695 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G007082F02AtanDown ^ 2)) * q11EdgeS003G007082F02AtanH3) = N3.frac (-40310331910857468443272027577851156139871085450670650237078199133352695) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-40310331910857468443272027577851156139871085450670650237078199133352695 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135845672328381306035697547419315469938016904632169306524178286503864959277 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G007082F02AtanDown ^ 2)) * q11EdgeS003G007082F02AtanH3)) = N3.frac (135845672328381306035697547419315469938016904632169306524178286503864959277) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135845672328381306035697547419315469938016904632169306524178286503864959277 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135845672328381306035697547419315469938016904632169306524178286503864959277 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G007082F02AtanDown ^ 2)) * q11EdgeS003G007082F02AtanH3)) = q11EdgeS003G007082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G007082F02AtanDown ^ 2) 2 3 q11EdgeS003G007082F02AtanH3 q11EdgeS003G007082F02AtanH2 q11EdgeS003G007082F02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_74a8f7643c86d139 : q11EdgeS003G007082F02AtanH1 = N3.frac (821331497767716126303936993207950076198425100611112567302387013007983812114289225295891066270539049) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G007082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G007082F02AtanH1_exact : hsum (-q11EdgeS003G007082F02AtanDown ^ 2) 1 5 = q11EdgeS003G007082F02AtanH1 := by
  have hBridge1 : q11EdgeS003G007082F02AtanDown = N3.frac (50114423559) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (50114423559 : Int) * (50114423559 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2511455448650854226481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G007082F02AtanDown * q11EdgeS003G007082F02AtanDown) = N3.frac (2511455448650854226481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082F02AtanDown ^ 2) = (q11EdgeS003G007082F02AtanDown * q11EdgeS003G007082F02AtanDown) := pow_two q11EdgeS003G007082F02AtanDown
  have hBridge8 : (q11EdgeS003G007082F02AtanDown ^ 2) = N3.frac (2511455448650854226481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G007082F02AtanDown ^ 2)) = N3.frac (-2511455448650854226481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2511455448650854226481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G007082F02AtanH1 = N3.frac (821331497767716126303936993207950076198425100611112567302387013007983812114289225295891066270539049) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_74a8f7643c86d139
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G007082F02AtanH2 = N3.frac (135845672328381306035697547419315469938016904632169306524178286503864959277) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_6e1d61aa7aa6a98c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-2511455448650854226481 : Int) * (135845672328381306035697547419315469938016904632169306524178286503864959277 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-341170353944751806048787889109162641205380165399583042408002001190260770419128820983112400014237 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G007082F02AtanDown ^ 2)) * q11EdgeS003G007082F02AtanH2) = N3.frac (-341170353944751806048787889109162641205380165399583042408002001190260770419128820983112400014237) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-341170353944751806048787889109162641205380165399583042408002001190260770419128820983112400014237 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (821331497767716126303936993207950076198425100611112567302387013007983812114289225295891066270539049 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G007082F02AtanDown ^ 2)) * q11EdgeS003G007082F02AtanH2)) = N3.frac (821331497767716126303936993207950076198425100611112567302387013007983812114289225295891066270539049) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (821331497767716126303936993207950076198425100611112567302387013007983812114289225295891066270539049 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (821331497767716126303936993207950076198425100611112567302387013007983812114289225295891066270539049 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G007082F02AtanDown ^ 2)) * q11EdgeS003G007082F02AtanH2)) = q11EdgeS003G007082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G007082F02AtanDown ^ 2) 1 4 q11EdgeS003G007082F02AtanH2 q11EdgeS003G007082F02AtanH1 q11EdgeS003G007082F02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_c80a55c684e789e3 : q11EdgeS003G007082F02AtanH0 = N3.frac (993478623908387374490666358980146110341936773190726546518330016668946747488281709444870767552420817017891741558102518164237) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G007082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G007082F02AtanH0_exact : hsum (-q11EdgeS003G007082F02AtanDown ^ 2) 0 6 = q11EdgeS003G007082F02AtanH0 := by
  have hBridge1 : q11EdgeS003G007082F02AtanDown = N3.frac (50114423559) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (50114423559 : Int) * (50114423559 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2511455448650854226481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G007082F02AtanDown * q11EdgeS003G007082F02AtanDown) = N3.frac (2511455448650854226481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082F02AtanDown ^ 2) = (q11EdgeS003G007082F02AtanDown * q11EdgeS003G007082F02AtanDown) := pow_two q11EdgeS003G007082F02AtanDown
  have hBridge8 : (q11EdgeS003G007082F02AtanDown ^ 2) = N3.frac (2511455448650854226481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G007082F02AtanDown ^ 2)) = N3.frac (-2511455448650854226481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2511455448650854226481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G007082F02AtanH0 = N3.frac (993478623908387374490666358980146110341936773190726546518330016668946747488281709444870767552420817017891741558102518164237) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c80a55c684e789e3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G007082F02AtanH1 = N3.frac (821331497767716126303936993207950076198425100611112567302387013007983812114289225295891066270539049) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_74a8f7643c86d139
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-2511455448650854226481 : Int) * (821331497767716126303936993207950076198425100611112567302387013007983812114289225295891066270539049 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-687579155072432526862522241013461274999957048524505921473835599202586988202150487542693460432248084930979651405266785523 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G007082F02AtanDown ^ 2)) * q11EdgeS003G007082F02AtanH1) = N3.frac (-687579155072432526862522241013461274999957048524505921473835599202586988202150487542693460432248084930979651405266785523) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-687579155072432526862522241013461274999957048524505921473835599202586988202150487542693460432248084930979651405266785523 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (993478623908387374490666358980146110341936773190726546518330016668946747488281709444870767552420817017891741558102518164237 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G007082F02AtanDown ^ 2)) * q11EdgeS003G007082F02AtanH1)) = N3.frac (993478623908387374490666358980146110341936773190726546518330016668946747488281709444870767552420817017891741558102518164237) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (993478623908387374490666358980146110341936773190726546518330016668946747488281709444870767552420817017891741558102518164237 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (993478623908387374490666358980146110341936773190726546518330016668946747488281709444870767552420817017891741558102518164237 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G007082F02AtanDown ^ 2)) * q11EdgeS003G007082F02AtanH1)) = q11EdgeS003G007082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G007082F02AtanDown ^ 2) 0 5 q11EdgeS003G007082F02AtanH1 q11EdgeS003G007082F02AtanH0 q11EdgeS003G007082F02AtanH1_exact hBridge33
theorem q11EdgeS003G007082F02AtanP0_exact : (q11EdgeS003G007082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G007082F02AtanP0 := by
  have hBridge1 : q11EdgeS003G007082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G007082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_2323518959fe6b3b : q11EdgeS003G007082F02AtanP1 = N3.frac (2511455448650854226481) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G007082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G007082F02AtanP1_exact : (q11EdgeS003G007082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G007082F02AtanP1 := by
  have hBridge1 : q11EdgeS003G007082F02AtanP1 = N3.frac (2511455448650854226481) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_2323518959fe6b3b
  have hBridge2 : q11EdgeS003G007082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G007082F02AtanDown = N3.frac (50114423559) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (50114423559 : Int) * (50114423559 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2511455448650854226481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G007082F02AtanDown * q11EdgeS003G007082F02AtanDown) = N3.frac (2511455448650854226481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G007082F02AtanDown ^ 2) = (q11EdgeS003G007082F02AtanDown * q11EdgeS003G007082F02AtanDown) := pow_two q11EdgeS003G007082F02AtanDown
  have hBridge10 : (q11EdgeS003G007082F02AtanDown ^ 2) = N3.frac (2511455448650854226481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2511455448650854226481 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2511455448650854226481 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G007082F02AtanP0 * (q11EdgeS003G007082F02AtanDown ^ 2)) = N3.frac (2511455448650854226481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2511455448650854226481 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (2511455448650854226481 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G007082F02AtanP0 * (q11EdgeS003G007082F02AtanDown ^ 2)) = q11EdgeS003G007082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G007082F02AtanDown ^ 2) 0 q11EdgeS003G007082F02AtanP0 q11EdgeS003G007082F02AtanP1 q11EdgeS003G007082F02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_0c54823445cffab4 : q11EdgeS003G007082F02AtanP2 = N3.frac (6307408470558063490322677861104180841643361) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G007082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G007082F02AtanP2_exact : (q11EdgeS003G007082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G007082F02AtanP2 := by
  have hBridge1 : q11EdgeS003G007082F02AtanP2 = N3.frac (6307408470558063490322677861104180841643361) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_0c54823445cffab4
  have hBridge2 : q11EdgeS003G007082F02AtanP1 = N3.frac (2511455448650854226481) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_2323518959fe6b3b
  have hBridge3 : q11EdgeS003G007082F02AtanDown = N3.frac (50114423559) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (50114423559 : Int) * (50114423559 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2511455448650854226481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G007082F02AtanDown * q11EdgeS003G007082F02AtanDown) = N3.frac (2511455448650854226481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G007082F02AtanDown ^ 2) = (q11EdgeS003G007082F02AtanDown * q11EdgeS003G007082F02AtanDown) := pow_two q11EdgeS003G007082F02AtanDown
  have hBridge10 : (q11EdgeS003G007082F02AtanDown ^ 2) = N3.frac (2511455448650854226481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2511455448650854226481 : Int) * (2511455448650854226481 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (6307408470558063490322677861104180841643361 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G007082F02AtanP1 * (q11EdgeS003G007082F02AtanDown ^ 2)) = N3.frac (6307408470558063490322677861104180841643361) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6307408470558063490322677861104180841643361 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (6307408470558063490322677861104180841643361 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G007082F02AtanP1 * (q11EdgeS003G007082F02AtanDown ^ 2)) = q11EdgeS003G007082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G007082F02AtanDown ^ 2) 1 q11EdgeS003G007082F02AtanP1 q11EdgeS003G007082F02AtanP2 q11EdgeS003G007082F02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_6caea6f0d33dc424 : q11EdgeS003G007082F02AtanP3 = N3.frac (15840775370249599614305560267610335798703949434723657276524042641) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G007082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G007082F02AtanP3_exact : (q11EdgeS003G007082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G007082F02AtanP3 := by
  have hBridge1 : q11EdgeS003G007082F02AtanP3 = N3.frac (15840775370249599614305560267610335798703949434723657276524042641) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_6caea6f0d33dc424
  have hBridge2 : q11EdgeS003G007082F02AtanP2 = N3.frac (6307408470558063490322677861104180841643361) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_0c54823445cffab4
  have hBridge3 : q11EdgeS003G007082F02AtanDown = N3.frac (50114423559) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (50114423559 : Int) * (50114423559 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2511455448650854226481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G007082F02AtanDown * q11EdgeS003G007082F02AtanDown) = N3.frac (2511455448650854226481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G007082F02AtanDown ^ 2) = (q11EdgeS003G007082F02AtanDown * q11EdgeS003G007082F02AtanDown) := pow_two q11EdgeS003G007082F02AtanDown
  have hBridge10 : (q11EdgeS003G007082F02AtanDown ^ 2) = N3.frac (2511455448650854226481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6307408470558063490322677861104180841643361 : Int) * (2511455448650854226481 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (15840775370249599614305560267610335798703949434723657276524042641 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G007082F02AtanP2 * (q11EdgeS003G007082F02AtanDown ^ 2)) = N3.frac (15840775370249599614305560267610335798703949434723657276524042641) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15840775370249599614305560267610335798703949434723657276524042641 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (15840775370249599614305560267610335798703949434723657276524042641 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G007082F02AtanP2 * (q11EdgeS003G007082F02AtanDown ^ 2)) = q11EdgeS003G007082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G007082F02AtanDown ^ 2) 2 q11EdgeS003G007082F02AtanP2 q11EdgeS003G007082F02AtanP3 q11EdgeS003G007082F02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_06d05a27a60633e3 : q11EdgeS003G007082F02AtanP4 = N3.frac (39783401614467609671629477607651117152717317611539371773267952552427161061507115376321) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G007082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G007082F02AtanP4_exact : (q11EdgeS003G007082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G007082F02AtanP4 := by
  have hBridge1 : q11EdgeS003G007082F02AtanP4 = N3.frac (39783401614467609671629477607651117152717317611539371773267952552427161061507115376321) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_06d05a27a60633e3
  have hBridge2 : q11EdgeS003G007082F02AtanP3 = N3.frac (15840775370249599614305560267610335798703949434723657276524042641) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_6caea6f0d33dc424
  have hBridge3 : q11EdgeS003G007082F02AtanDown = N3.frac (50114423559) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (50114423559 : Int) * (50114423559 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2511455448650854226481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G007082F02AtanDown * q11EdgeS003G007082F02AtanDown) = N3.frac (2511455448650854226481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G007082F02AtanDown ^ 2) = (q11EdgeS003G007082F02AtanDown * q11EdgeS003G007082F02AtanDown) := pow_two q11EdgeS003G007082F02AtanDown
  have hBridge10 : (q11EdgeS003G007082F02AtanDown ^ 2) = N3.frac (2511455448650854226481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (15840775370249599614305560267610335798703949434723657276524042641 : Int) * (2511455448650854226481 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (39783401614467609671629477607651117152717317611539371773267952552427161061507115376321 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G007082F02AtanP3 * (q11EdgeS003G007082F02AtanDown ^ 2)) = N3.frac (39783401614467609671629477607651117152717317611539371773267952552427161061507115376321) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (39783401614467609671629477607651117152717317611539371773267952552427161061507115376321 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (39783401614467609671629477607651117152717317611539371773267952552427161061507115376321 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G007082F02AtanP3 * (q11EdgeS003G007082F02AtanDown ^ 2)) = q11EdgeS003G007082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G007082F02AtanDown ^ 2) 3 q11EdgeS003G007082F02AtanP3 q11EdgeS003G007082F02AtanP4 q11EdgeS003G007082F02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_4e234735c46008bb : q11EdgeS003G007082F02AtanP5 = N3.frac (99914240750519869013918625246586842715644033581194243807782876456765697843152097514407962089141025678556401) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G007082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G007082F02AtanP5_exact : (q11EdgeS003G007082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G007082F02AtanP5 := by
  have hBridge1 : q11EdgeS003G007082F02AtanP5 = N3.frac (99914240750519869013918625246586842715644033581194243807782876456765697843152097514407962089141025678556401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_4e234735c46008bb
  have hBridge2 : q11EdgeS003G007082F02AtanP4 = N3.frac (39783401614467609671629477607651117152717317611539371773267952552427161061507115376321) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_06d05a27a60633e3
  have hBridge3 : q11EdgeS003G007082F02AtanDown = N3.frac (50114423559) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (50114423559 : Int) * (50114423559 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2511455448650854226481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G007082F02AtanDown * q11EdgeS003G007082F02AtanDown) = N3.frac (2511455448650854226481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G007082F02AtanDown ^ 2) = (q11EdgeS003G007082F02AtanDown * q11EdgeS003G007082F02AtanDown) := pow_two q11EdgeS003G007082F02AtanDown
  have hBridge10 : (q11EdgeS003G007082F02AtanDown ^ 2) = N3.frac (2511455448650854226481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (39783401614467609671629477607651117152717317611539371773267952552427161061507115376321 : Int) * (2511455448650854226481 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (99914240750519869013918625246586842715644033581194243807782876456765697843152097514407962089141025678556401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G007082F02AtanP4 * (q11EdgeS003G007082F02AtanDown ^ 2)) = N3.frac (99914240750519869013918625246586842715644033581194243807782876456765697843152097514407962089141025678556401) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (99914240750519869013918625246586842715644033581194243807782876456765697843152097514407962089141025678556401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (99914240750519869013918625246586842715644033581194243807782876456765697843152097514407962089141025678556401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G007082F02AtanP4 * (q11EdgeS003G007082F02AtanDown ^ 2)) = q11EdgeS003G007082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G007082F02AtanDown ^ 2) 4 q11EdgeS003G007082F02AtanP4 q11EdgeS003G007082F02AtanP5 q11EdgeS003G007082F02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_ec8e4e61ccd61b3f : q11EdgeS003G007082F02AtanP6 = N3.frac (250930164330706339745368337449886316600869520367267740871527537740179396411571609103946063373923367498913825104462432521586254881) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G007082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G007082F02AtanP6_exact : (q11EdgeS003G007082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G007082F02AtanP6 := by
  have hBridge1 : q11EdgeS003G007082F02AtanP6 = N3.frac (250930164330706339745368337449886316600869520367267740871527537740179396411571609103946063373923367498913825104462432521586254881) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_ec8e4e61ccd61b3f
  have hBridge2 : q11EdgeS003G007082F02AtanP5 = N3.frac (99914240750519869013918625246586842715644033581194243807782876456765697843152097514407962089141025678556401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_4e234735c46008bb
  have hBridge3 : q11EdgeS003G007082F02AtanDown = N3.frac (50114423559) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (50114423559 : Int) * (50114423559 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2511455448650854226481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G007082F02AtanDown * q11EdgeS003G007082F02AtanDown) = N3.frac (2511455448650854226481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G007082F02AtanDown ^ 2) = (q11EdgeS003G007082F02AtanDown * q11EdgeS003G007082F02AtanDown) := pow_two q11EdgeS003G007082F02AtanDown
  have hBridge10 : (q11EdgeS003G007082F02AtanDown ^ 2) = N3.frac (2511455448650854226481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (99914240750519869013918625246586842715644033581194243807782876456765697843152097514407962089141025678556401 : Int) * (2511455448650854226481 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (250930164330706339745368337449886316600869520367267740871527537740179396411571609103946063373923367498913825104462432521586254881 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G007082F02AtanP5 * (q11EdgeS003G007082F02AtanDown ^ 2)) = N3.frac (250930164330706339745368337449886316600869520367267740871527537740179396411571609103946063373923367498913825104462432521586254881) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (250930164330706339745368337449886316600869520367267740871527537740179396411571609103946063373923367498913825104462432521586254881 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (250930164330706339745368337449886316600869520367267740871527537740179396411571609103946063373923367498913825104462432521586254881 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G007082F02AtanP5 * (q11EdgeS003G007082F02AtanDown ^ 2)) = q11EdgeS003G007082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G007082F02AtanDown ^ 2) 5 q11EdgeS003G007082F02AtanP5 q11EdgeS003G007082F02AtanP6 q11EdgeS003G007082F02AtanP5_exact hBridge19
def q11EdgeS003G007082F02AtanSeries : QI := ⟨((782463831232690809743012410559855018098082375786713977176530451538942254525289724453672053498372772699290773871827525612563442731431585423970910749279509601689 : Rat) / (5005 * 2 ^ 520)), ((782463831248315170920263766706758182160574878149044211912016816510385595414660568832120113026212421515760329410300679927926148747949181122722839114640650871399 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS003G007082F02AtanShifted : QI := ⟨((782463831232690809743012410559855018098082375786713977176530451538942254525289724453672053498372772699290773871827525612563442731431585423970910749279509601689 : Rat) / (5005 * 2 ^ 520)), ((782463831248315170920263766706758182160574878149044211912016816510385595414660568832120113026212421515760329410300679927926148747949181122722839114640650871399 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS003G007082F02AtanPositive : QI := ⟨((499772864111555107434910629312653132299396081542276679815566255910952232555668792897050931474723093247059914123286230180298847112798686105159095967675771880381684688844781173 : Rat) / (95462799072265625 * 2 ^ 520)), ((499772864111853118475848952083139723984141937562457118188494306413051964951306668805168362516633318546297224209388708292224279816061081962682850416379682627440836005086857611 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS003G007082F02AtanValue : QI := ⟨((838514531225 : Rat) / 549755813888), ((419257265613 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_b17965c2ad7905c3 : q11EdgeS003G007082F02AtanSeries.lo = N3.frac (782463831232690809743012410559855018098082375786713977176530451538942254525289724453672053498372772699290773871827525612563442731431585423970910749279509601689) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G007082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b70bcfc90ea93b26 : q11EdgeS003G007082F02AtanSeries.hi = N3.frac (782463831248315170920263766706758182160574878149044211912016816510385595414660568832120113026212421515760329410300679927926148747949181122722839114640650871399) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G007082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G007082F02AtanSeries_exact : atser q11EdgeS003G007082F02AtanRatio = q11EdgeS003G007082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G007082F02AtanRatio q11EdgeS003G007082F02AtanDown q11EdgeS003G007082F02AtanUp q11EdgeS003G007082F02AtanH0 q11EdgeS003G007082F02AtanP6 q11EdgeS003G007082F02AtanSeries
    q11EdgeS003G007082F02AtanDown_exact q11EdgeS003G007082F02AtanUp_exact q11EdgeS003G007082F02AtanH0_exact q11EdgeS003G007082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G007082F02AtanDown = N3.frac (50114423559) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G007082F02AtanUp = N3.frac (6264302945) (137438953472) := rfl
  have hBridge6 : q11EdgeS003G007082F02AtanH0 = N3.frac (993478623908387374490666358980146110341936773190726546518330016668946747488281709444870767552420817017891741558102518164237) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c80a55c684e789e3
  have hBridge7 : q11EdgeS003G007082F02AtanP6 = N3.frac (250930164330706339745368337449886316600869520367267740871527537740179396411571609103946063373923367498913825104462432521586254881) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_ec8e4e61ccd61b3f
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (50114423559 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 50114423559 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G007082F02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (50114423559 : Int) * (993478623908387374490666358980146110341936773190726546518330016668946747488281709444870767552420817017891741558102518164237 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (49787608555357388897873205806083385445382169772077786043164907212691127586043168976232824405139450559843462017650912203627064144059483 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G007082F02AtanDown * q11EdgeS003G007082F02AtanH0) = N3.frac (49787608555357388897873205806083385445382169772077786043164907212691127586043168976232824405139450559843462017650912203627064144059483) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (50114423559 : Int) * (250930164330706339745368337449886316600869520367267740871527537740179396411571609103946063373923367498913825104462432521586254881 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (12575220538998491259645945071431244806534348291378432805592786829643707964414464307494333478211452234448181903725877764390229987658965141479 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G007082F02AtanDown * q11EdgeS003G007082F02AtanP6) = N3.frac (12575220538998491259645945071431244806534348291378432805592786829643707964414464307494333478211452234448181903725877764390229987658965141479) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (12575220538998491259645945071431244806534348291378432805592786829643707964414464307494333478211452234448181903725877764390229987658965141479 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (12575220538998491259645945071431244806534348291378432805592786829643707964414464307494333478211452234448181903725877764390229987658965141479 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G007082F02AtanDown * q11EdgeS003G007082F02AtanP6) / (13 : Rat)) = N3.frac (12575220538998491259645945071431244806534348291378432805592786829643707964414464307494333478211452234448181903725877764390229987658965141479) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((49787608555357388897873205806083385445382169772077786043164907212691127586043168976232824405139450559843462017650912203627064144059483 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (12575220538998491259645945071431244806534348291378432805592786829643707964414464307494333478211452234448181903725877764390229987658965141479 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (782463831232690809743012410559855018098082375786713977176530451538942254525289724453672053498372772699290773871827525612563442731431585423970910749279509601689 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G007082F02AtanDown * q11EdgeS003G007082F02AtanH0) - ((q11EdgeS003G007082F02AtanDown * q11EdgeS003G007082F02AtanP6) / (13 : Rat))) = N3.frac (782463831232690809743012410559855018098082375786713977176530451538942254525289724453672053498372772699290773871827525612563442731431585423970910749279509601689) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((49787608555357388897873205806083385445382169772077786043164907212691127586043168976232824405139450559843462017650912203627064144059483 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (12575220538998491259645945071431244806534348291378432805592786829643707964414464307494333478211452234448181903725877764390229987658965141479 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (782463831232690819425932225588693288025460080788772478207978635900335514831735583279327186097510289469927552094645746137663508600357464004448001246682668540519 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G007082F02AtanDown * q11EdgeS003G007082F02AtanH0) + ((q11EdgeS003G007082F02AtanDown * q11EdgeS003G007082F02AtanP6) / (13 : Rat))) = N3.frac (782463831232690819425932225588693288025460080788772478207978635900335514831735583279327186097510289469927552094645746137663508600357464004448001246682668540519) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((6264302945 : Int) * 1099511627776 - (50114423559 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS003G007082F02AtanUp - q11EdgeS003G007082F02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((782463831232690819425932225588693288025460080788772478207978635900335514831735583279327186097510289469927552094645746137663508600357464004448001246682668540519 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (782463831248315170920263766706758182160574878149044211912016816510385595414660568832120113026212421515760329410300679927926148747949181122722839114640650871399 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G007082F02AtanDown * q11EdgeS003G007082F02AtanH0) + ((q11EdgeS003G007082F02AtanDown * q11EdgeS003G007082F02AtanP6) / (13 : Rat))) + (q11EdgeS003G007082F02AtanUp - q11EdgeS003G007082F02AtanDown)) = N3.frac (782463831248315170920263766706758182160574878149044211912016816510385595414660568832120113026212421515760329410300679927926148747949181122722839114640650871399) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G007082F02AtanSeries.lo = N3.frac (782463831232690809743012410559855018098082375786713977176530451538942254525289724453672053498372772699290773871827525612563442731431585423970910749279509601689) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b17965c2ad7905c3
  have hBridge52 : q11EdgeS003G007082F02AtanSeries.hi = N3.frac (782463831248315170920263766706758182160574878149044211912016816510385595414660568832120113026212421515760329410300679927926148747949181122722839114640650871399) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b70bcfc90ea93b26
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (782463831232690809743012410559855018098082375786713977176530451538942254525289724453672053498372772699290773871827525612563442731431585423970910749279509601689 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (782463831232690809743012410559855018098082375786713977176530451538942254525289724453672053498372772699290773871827525612563442731431585423970910749279509601689 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G007082F02AtanDown * q11EdgeS003G007082F02AtanH0) - ((q11EdgeS003G007082F02AtanDown * q11EdgeS003G007082F02AtanP6) / (13 : Rat))) = q11EdgeS003G007082F02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (782463831248315170920263766706758182160574878149044211912016816510385595414660568832120113026212421515760329410300679927926148747949181122722839114640650871399 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (782463831248315170920263766706758182160574878149044211912016816510385595414660568832120113026212421515760329410300679927926148747949181122722839114640650871399 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G007082F02AtanDown * q11EdgeS003G007082F02AtanH0) + ((q11EdgeS003G007082F02AtanDown * q11EdgeS003G007082F02AtanP6) / (13 : Rat))) + (q11EdgeS003G007082F02AtanUp - q11EdgeS003G007082F02AtanDown)) = q11EdgeS003G007082F02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_934abb2e50793eea : q11EdgeS003G007082F02AtanShifted.lo = N3.frac (782463831232690809743012410559855018098082375786713977176530451538942254525289724453672053498372772699290773871827525612563442731431585423970910749279509601689) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G007082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_bc811f9530aa3a66 : q11EdgeS003G007082F02AtanShifted.hi = N3.frac (782463831248315170920263766706758182160574878149044211912016816510385595414660568832120113026212421515760329410300679927926148747949181122722839114640650871399) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G007082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G007082F02AtanShifted_exact : atanS q11EdgeS003G007082F02AtanReduced = q11EdgeS003G007082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G007082F02AtanReduced q11EdgeS003G007082F02AtanRatio q11EdgeS003G007082F02AtanIndex q11EdgeS003G007082F02AtanSeries q11EdgeS003G007082F02AtanShifted
    q11EdgeS003G007082F02AtanIndex_exact q11EdgeS003G007082F02AtanRatio_exact q11EdgeS003G007082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G007082F02AtanSeries.lo = N3.frac (782463831232690809743012410559855018098082375786713977176530451538942254525289724453672053498372772699290773871827525612563442731431585423970910749279509601689) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b17965c2ad7905c3
  have hBridge5 : q11EdgeS003G007082F02AtanSeries.hi = N3.frac (782463831248315170920263766706758182160574878149044211912016816510385595414660568832120113026212421515760329410300679927926148747949181122722839114640650871399) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b70bcfc90ea93b26
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (782463831232690809743012410559855018098082375786713977176530451538942254525289724453672053498372772699290773871827525612563442731431585423970910749279509601689 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (782463831232690809743012410559855018098082375786713977176530451538942254525289724453672053498372772699290773871827525612563442731431585423970910749279509601689 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS003G007082F02AtanSeries.lo) = N3.frac (782463831232690809743012410559855018098082375786713977176530451538942254525289724453672053498372772699290773871827525612563442731431585423970910749279509601689) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (782463831248315170920263766706758182160574878149044211912016816510385595414660568832120113026212421515760329410300679927926148747949181122722839114640650871399 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (782463831248315170920263766706758182160574878149044211912016816510385595414660568832120113026212421515760329410300679927926148747949181122722839114640650871399 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS003G007082F02AtanSeries.hi) = N3.frac (782463831248315170920263766706758182160574878149044211912016816510385595414660568832120113026212421515760329410300679927926148747949181122722839114640650871399) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS003G007082F02AtanShifted.lo = N3.frac (782463831232690809743012410559855018098082375786713977176530451538942254525289724453672053498372772699290773871827525612563442731431585423970910749279509601689) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_934abb2e50793eea
  have hBridge17 : q11EdgeS003G007082F02AtanShifted.hi = N3.frac (782463831248315170920263766706758182160574878149044211912016816510385595414660568832120113026212421515760329410300679927926148747949181122722839114640650871399) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bc811f9530aa3a66
  have hInt18 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (782463831232690809743012410559855018098082375786713977176530451538942254525289724453672053498372772699290773871827525612563442731431585423970910749279509601689 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (782463831232690809743012410559855018098082375786713977176530451538942254525289724453672053498372772699290773871827525612563442731431585423970910749279509601689 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS003G007082F02AtanSeries.lo) = q11EdgeS003G007082F02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (782463831248315170920263766706758182160574878149044211912016816510385595414660568832120113026212421515760329410300679927926148747949181122722839114640650871399 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (782463831248315170920263766706758182160574878149044211912016816510385595414660568832120113026212421515760329410300679927926148747949181122722839114640650871399 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS003G007082F02AtanSeries.hi) = q11EdgeS003G007082F02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS003G007082F02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_3ffdcb3dc814049b : q11EdgeS003G007082F02AtanPositive.lo = N3.frac (499772864111555107434910629312653132299396081542276679815566255910952232555668792897050931474723093247059914123286230180298847112798686105159095967675771880381684688844781173) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G007082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b07163c55c1652ad : q11EdgeS003G007082F02AtanPositive.hi = N3.frac (499772864111853118475848952083139723984141937562457118188494306413051964951306668805168362516633318546297224209388708292224279816061081962682850416379682627440836005086857611) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G007082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G007082F02AtanPositive_exact : atanP q11EdgeS003G007082F02AtanMagnitude = q11EdgeS003G007082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G007082F02AtanMagnitude q11EdgeS003G007082F02AtanReduced q11EdgeS003G007082F02AtanShifted q11EdgeS003G007082F02AtanPositive
    q11EdgeS003G007082F02AtanReduced_exact q11EdgeS003G007082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G007082F02AtanMagnitude = N3.frac (24645077482658969940541) (1123293124350000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1123293124350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1123293124349999999999 rfl
  have hInt7 : (1 : Int) * 1123293124350000000000 < (24645077482658969940541 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23521784358308969940540 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G007082F02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G007082F02AtanShifted.lo = N3.frac (782463831232690809743012410559855018098082375786713977176530451538942254525289724453672053498372772699290773871827525612563442731431585423970910749279509601689) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_934abb2e50793eea
  have hBridge24 : q11EdgeS003G007082F02AtanShifted.hi = N3.frac (782463831248315170920263766706758182160574878149044211912016816510385595414660568832120113026212421515760329410300679927926148747949181122722839114640650871399) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bc811f9530aa3a66
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (782463831248315170920263766706758182160574878149044211912016816510385595414660568832120113026212421515760329410300679927926148747949181122722839114640650871399 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (499772864111555107434910629312653132299396081542276679815566255910952232555668792897050931474723093247059914123286230180298847112798686105159095967675771880381684688844781173 : Int) * 100000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G007082F02AtanShifted.hi) = N3.frac (499772864111555107434910629312653132299396081542276679815566255910952232555668792897050931474723093247059914123286230180298847112798686105159095967675771880381684688844781173) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (782463831232690809743012410559855018098082375786713977176530451538942254525289724453672053498372772699290773871827525612563442731431585423970910749279509601689 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (499772864111853118475848952083139723984141937562457118188494306413051964951306668805168362516633318546297224209388708292224279816061081962682850416379682627440836005086857611 : Int) * 200000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G007082F02AtanShifted.lo) = N3.frac (499772864111853118475848952083139723984141937562457118188494306413051964951306668805168362516633318546297224209388708292224279816061081962682850416379682627440836005086857611) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G007082F02AtanPositive.lo = N3.frac (499772864111555107434910629312653132299396081542276679815566255910952232555668792897050931474723093247059914123286230180298847112798686105159095967675771880381684688844781173) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3ffdcb3dc814049b
  have hBridge46 : q11EdgeS003G007082F02AtanPositive.hi = N3.frac (499772864111853118475848952083139723984141937562457118188494306413051964951306668805168362516633318546297224209388708292224279816061081962682850416379682627440836005086857611) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b07163c55c1652ad
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (499772864111555107434910629312653132299396081542276679815566255910952232555668792897050931474723093247059914123286230180298847112798686105159095967675771880381684688844781173 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (499772864111555107434910629312653132299396081542276679815566255910952232555668792897050931474723093247059914123286230180298847112798686105159095967675771880381684688844781173 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G007082F02AtanShifted.hi) = q11EdgeS003G007082F02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (499772864111853118475848952083139723984141937562457118188494306413051964951306668805168362516633318546297224209388708292224279816061081962682850416379682627440836005086857611 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (499772864111853118475848952083139723984141937562457118188494306413051964951306668805168362516633318546297224209388708292224279816061081962682850416379682627440836005086857611 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G007082F02AtanShifted.lo) = q11EdgeS003G007082F02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G007082F02AtanValue_exact : atanI q11EdgeS003G007082F02AtanArgument = q11EdgeS003G007082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G007082F02AtanArgument q11EdgeS003G007082F02AtanMagnitude q11EdgeS003G007082F02AtanPositive q11EdgeS003G007082F02AtanValue
    q11EdgeS003G007082F02AtanMagnitude_exact q11EdgeS003G007082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G007082F02AtanArgument = N3.frac (24645077482658969940541) (1123293124350000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1123293124350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1123293124349999999999 rfl
  have hInt7 : (0 : Int) * 1123293124350000000000 ≤ (24645077482658969940541 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24645077482658969940541 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G007082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G007082F02AtanPositive.lo = N3.frac (499772864111555107434910629312653132299396081542276679815566255910952232555668792897050931474723093247059914123286230180298847112798686105159095967675771880381684688844781173) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3ffdcb3dc814049b
  have hBridge10 : q11EdgeS003G007082F02AtanPositive.hi = N3.frac (499772864111853118475848952083139723984141937562457118188494306413051964951306668805168362516633318546297224209388708292224279816061081962682850416379682627440836005086857611) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b07163c55c1652ad
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1677029062450 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (499772864111555107434910629312653132299396081542276679815566255910952232555668792897050931474723093247059914123286230180298847112798686105159095967675771880381684688844781173 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 80101265720176435520472140592433417043308094177766127687317007830211002278019092193878004550252701123215546633634945673359900128485443019261614356541372408901416527748661248 rfl
  have hInt13 : (499772864111555107434910629312653132299396081542276679815566255910952232555668792897050931474723093247059914123286230180298847112798686105159095967675771880381684688844781173 : Int) * 1099511627776 < ((1677029062450 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 247565134130227365667848148060009258093577774631144657739960458116211990742088830749937331691570305007588210447533817434662747251757684825376571255155165191098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS003G007082F02AtanPositive.lo) = N3.frac (1677029062450) 1099511627776 := root129_rdn_cert (1677029062450 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1677029062452 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (499772864111853118475848952083139723984141937562457118188494306413051964951306668805168362516633318546297224209388708292224279816061081962682850416379682627440836005086857611 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 80101470587088078129150326817173123525545126020229081154050414105588990831201985900206163531741199074610213943009811662518107703864945655981827700872503487319828135344603135 rfl
  have hInt17 : (499772864111853118475848952083139723984141937562457118188494306413051964951306668805168362516633318546297224209388708292224279816061081962682850416379682627440836005086857611 : Int) * 1099511627776 ≤ (1677029062452 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 247564929263315723059169961835269551611340742788681704273227051840834002188905937043609172710081807056193543138158951445504539676378182188656357910824034112680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS003G007082F02AtanPositive.hi) = N3.frac (1677029062452) 1099511627776 := root129_rup_cert (1677029062452 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G007082F02AtanValue.lo = N3.frac (838514531225) (549755813888) := rfl
  have hBridge20 : q11EdgeS003G007082F02AtanValue.hi = N3.frac (419257265613) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1677029062450 : Int) * 549755813888 = (838514531225 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G007082F02AtanPositive.lo) = q11EdgeS003G007082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1677029062452 : Int) * 274877906944 = (419257265613 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G007082F02AtanPositive.hi) = q11EdgeS003G007082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G007082F02 : EV := ⟨⟨((880484671611 : Rat) / 274877906944), ((27515145989 : Rat) / 8589934592)⟩, ⟨((1744483491703 : Rat) / 1099511627776), ((1744483491733 : Rat) / 1099511627776)⟩, ⟨((838514531225 : Rat) / 549755813888), ((419257265613 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS003G007082F02AtU_exact : edge q11EdgeS003G007082F02U q11EdgeS003G007082Y = q11EdgeS003G007082F02 := by
  refine q11Edge082_exact q11EdgeS003G007082F02U q11EdgeS003G007082Y q11EdgeS003G007082F02LogArgument q11EdgeS003G007082F02AtanArgument q11EdgeS003G007082F02LogValue q11EdgeS003G007082F02AtanValue q11EdgeS003G007082F02
    q11EdgeS003G007082F02LogArgument_exact q11EdgeS003G007082F02AtanArgument_exact q11EdgeS003G007082F02LogValue_exact q11EdgeS003G007082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G007082F02U = N3.frac (24645077482658969940541) (5048122173231326045000) := rfl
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
  have hInt18 : (0 : Int) * 5048122173231326045000 ≤ (24645077482658969940541 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24645077482658969940541 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G007082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1009624434646265209 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1009624434646265208 rfl
  have hInt22 : (0 : Int) * 1009624434646265209 ≤ (224658624870000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 224658624870000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G007082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G007082F02LogValue.lo = N3.frac (1744483491703) (549755813888) := rfl
  have hBridge25 : q11EdgeS003G007082F02LogValue.hi = N3.frac (1744483491733) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1744483491703 : Int) * (1099511627776 : Int) = (1744483491703 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G007082F02LogValue.lo) = N3.frac (1744483491703) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1744483491733 : Int) * (1099511627776 : Int) = (1744483491733 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G007082F02LogValue.hi) = N3.frac (1744483491733) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G007082F02AtanValue.lo = N3.frac (838514531225) (549755813888) := rfl
  have hBridge37 : q11EdgeS003G007082F02AtanValue.hi = N3.frac (419257265613) (274877906944) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1744483491703 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (644971863927 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G007082F02LogValue.lo) - (1 : Rat)) = N3.frac (644971863927) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5048122173231326045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5550469027901693953532934225920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (24645077482658969940541 : Int) * (644971863927 : Int) * (5550469027901693953532934225920000 : Int) = (15895381560615892862636593132764507 : Int) * 5048122173231326045000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS003G007082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G007082F02LogValue.lo) - (1 : Rat))) = N3.frac (15895381560615892862636593132764507) (5550469027901693953532934225920000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1009624434646265209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4336303928048198401197604864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (224658624870000000 : Int) * (838514531225 : Int) * (4336303928048198401197604864 : Int) = (1471715011863446691919921875 : Int) * 1009624434646265209 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS003G007082Y * q11EdgeS003G007082F02AtanValue.lo) = N3.frac (1471715011863446691919921875) (4336303928048198401197604864) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5550469027901693953532934225920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4336303928048198401197604864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5550469027901693953532934225920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((15895381560615892862636593132764507 : Int) * 4336303928048198401197604864 + (1471715011863446691919921875 : Int) * 5550469027901693953532934225920000) * (5550469027901693953532934225920000 : Int) = (17779176775801104628294093132764507 : Int) * 5550469027901693953532934225920000 * 4336303928048198401197604864 := rfl
  have hBridge57 : ((q11EdgeS003G007082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G007082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G007082Y * q11EdgeS003G007082F02AtanValue.lo)) = N3.frac (17779176775801104628294093132764507) (5550469027901693953532934225920000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1744483491733 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (644971863957 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G007082F02LogValue.hi) - (1 : Rat)) = N3.frac (644971863957) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5048122173231326045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5550469027901693953532934225920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (24645077482658969940541 : Int) * (644971863957 : Int) * (5550469027901693953532934225920000 : Int) = (15895381561355245187116362230980737 : Int) * 5048122173231326045000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS003G007082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G007082F02LogValue.hi) - (1 : Rat))) = N3.frac (15895381561355245187116362230980737) (5550469027901693953532934225920000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1009624434646265209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2168151964024099200598802432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (224658624870000000 : Int) * (419257265613 : Int) * (2168151964024099200598802432 : Int) = (735857505932600918713359375 : Int) * 1009624434646265209 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS003G007082Y * q11EdgeS003G007082F02AtanValue.hi) = N3.frac (735857505932600918713359375) (2168151964024099200598802432) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5550469027901693953532934225920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2168151964024099200598802432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5550469027901693953532934225920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((15895381561355245187116362230980737 : Int) * 2168151964024099200598802432 + (735857505932600918713359375 : Int) * 5550469027901693953532934225920000) * (5550469027901693953532934225920000 : Int) = (17779176776542703539022562230980737 : Int) * 5550469027901693953532934225920000 * 2168151964024099200598802432 := rfl
  have hBridge77 : ((q11EdgeS003G007082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G007082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G007082Y * q11EdgeS003G007082F02AtanValue.hi)) = N3.frac (17779176776542703539022562230980737) (5550469027901693953532934225920000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5550469027901693953532934225920000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (3521938686444 : Int) * 5550469027901693953532934225920000 ≤ (17779176775801104628294093132764507 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2130368006246225721911633019666432 rfl
  have hInt80 : (17779176775801104628294093132764507 : Int) * 1099511627776 < ((3521938686444 : Int)+1) * 5550469027901693953532934225920000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3420101021655468231621301206253567 rfl
  have hBridge81 : (rdn ((q11EdgeS003G007082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G007082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G007082Y * q11EdgeS003G007082F02AtanValue.lo))) = N3.frac (3521938686444) 1099511627776 := root129_rdn_cert (3521938686444 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5550469027901693953532934225920000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((3521938686592 : Int)-1) * 5550469027901693953532934225920000 < (17779176776542703539022562230980737 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1608046396664782676812167131430911 rfl
  have hInt84 : (17779176776542703539022562230980737 : Int) * 1099511627776 ≤ (3521938686592 : Int) * 5550469027901693953532934225920000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3942422631236911276720767094489088 rfl
  have hBridge85 : (rup ((q11EdgeS003G007082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G007082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G007082Y * q11EdgeS003G007082F02AtanValue.hi))) = N3.frac (3521938686592) 1099511627776 := root129_rup_cert (3521938686592 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G007082F02.g.lo = N3.frac (880484671611) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3521938686444 : Int) * 274877906944 = (880484671611 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G007082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G007082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G007082Y * q11EdgeS003G007082F02AtanValue.lo))) = q11EdgeS003G007082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G007082F02.g.hi = N3.frac (27515145989) (8589934592) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3521938686592 : Int) * 8589934592 = (27515145989 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G007082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G007082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G007082Y * q11EdgeS003G007082F02AtanValue.hi))) = q11EdgeS003G007082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G007082F02.l.lo = N3.frac (1744483491703) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1744483491703 : Int) * 1099511627776 = (1744483491703 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G007082F02LogValue.lo) = q11EdgeS003G007082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G007082F02.l.hi = N3.frac (1744483491733) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1744483491733 : Int) * 1099511627776 = (1744483491733 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G007082F02LogValue.hi) = q11EdgeS003G007082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G007082F02.a.lo = N3.frac (838514531225) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (838514531225 : Int) * 549755813888 = (838514531225 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS003G007082F02AtanValue.lo = q11EdgeS003G007082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G007082F02.a.hi = N3.frac (419257265613) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (419257265613 : Int) * 274877906944 = (419257265613 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS003G007082F02AtanValue.hi = q11EdgeS003G007082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G007082F02_exact : edge (q11EdgeS003G007082X + frequencyEdge 2) q11EdgeS003G007082Y = q11EdgeS003G007082F02 := by
  rw [q11EdgeS003G007082F02U_exact]
  exact q11EdgeS003G007082F02AtU_exact

end Li2Lean.P0.Q11Data
end
