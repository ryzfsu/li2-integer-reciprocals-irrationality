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
def q11EdgeS003G007082F04U : Rat := ((34741321829121622030541 : Rat) / 5048122173231326045000)
def q11EdgeS003G007082F04LogArgument : Rat := ((1208221229877814510012979987877290915936752681 : Rat) / 25483537475869766202967303309095342025000000)
def q11EdgeS003G007082F04AtanArgument : Rat := ((34741321829121622030541 : Rat) / 1123293124350000000000)
theorem q11EdgeS003G007082F04U_exact : q11EdgeS003G007082X + frequencyEdge 4 = q11EdgeS003G007082F04U := by
  have hBridge1 : q11EdgeS003G007082X = N3.frac (12024772049580654828041) (5048122173231326045000) := rfl
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5048122173231326045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5048122173231326045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12024772049580654828041 : Int) * 2 + (9 : Int) * 5048122173231326045000) * (5048122173231326045000 : Int) = (34741321829121622030541 : Int) * 5048122173231326045000 * 2 := rfl
  have hBridge7 : (q11EdgeS003G007082X + frequencyEdge 4) = N3.frac (34741321829121622030541) (5048122173231326045000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G007082F04U = N3.frac (34741321829121622030541) (5048122173231326045000) := rfl
  have hInt9 : (5048122173231326045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5048122173231326045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (34741321829121622030541 : Int) * 5048122173231326045000 = (34741321829121622030541 : Int) * 5048122173231326045000 := rfl
  have hBridge12 : (q11EdgeS003G007082X + frequencyEdge 4) = q11EdgeS003G007082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G007082F04LogArgument_exact : q11EdgeS003G007082F04U ^ 2 + q11EdgeS003G007082Y ^ 2 = q11EdgeS003G007082F04LogArgument := by
  have hBridge1 : q11EdgeS003G007082F04U = N3.frac (34741321829121622030541) (5048122173231326045000) := rfl
  have hInt2 : (5048122173231326045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5048122173231326045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25483537475869766202967303309095342025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34741321829121622030541 : Int) * (34741321829121622030541 : Int) * (25483537475869766202967303309095342025000000 : Int) = (1206959442434602525450057487877290915936752681 : Int) * 5048122173231326045000 * 5048122173231326045000 := rfl
  have hBridge6 : (q11EdgeS003G007082F04U * q11EdgeS003G007082F04U) = N3.frac (1206959442434602525450057487877290915936752681) (25483537475869766202967303309095342025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082F04U ^ 2) = (q11EdgeS003G007082F04U * q11EdgeS003G007082F04U) := pow_two q11EdgeS003G007082F04U
  have hBridge8 : (q11EdgeS003G007082F04U ^ 2) = N3.frac (1206959442434602525450057487877290915936752681) (25483537475869766202967303309095342025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((1206959442434602525450057487877290915936752681 : Int) * 1019341499034790648118692132363813681 + (50471497728479382516900000000000000 : Int) * 25483537475869766202967303309095342025000000) * (25483537475869766202967303309095342025000000 : Int) = (1208221229877814510012979987877290915936752681 : Int) * 25483537475869766202967303309095342025000000 * 1019341499034790648118692132363813681 := rfl
  have hBridge21 : ((q11EdgeS003G007082F04U ^ 2) + (q11EdgeS003G007082Y ^ 2)) = N3.frac (1208221229877814510012979987877290915936752681) (25483537475869766202967303309095342025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G007082F04LogArgument = N3.frac (1208221229877814510012979987877290915936752681) (25483537475869766202967303309095342025000000) := rfl
  have hInt23 : (25483537475869766202967303309095342025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25483537475869766202967303309095342025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1208221229877814510012979987877290915936752681 : Int) * 25483537475869766202967303309095342025000000 = (1208221229877814510012979987877290915936752681 : Int) * 25483537475869766202967303309095342025000000 := rfl
  have hBridge26 : ((q11EdgeS003G007082F04U ^ 2) + (q11EdgeS003G007082Y ^ 2)) = q11EdgeS003G007082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G007082F04AtanArgument_exact : q11EdgeS003G007082F04U / q11EdgeS003G007082Y = q11EdgeS003G007082F04AtanArgument := by
  have hBridge1 : q11EdgeS003G007082F04U = N3.frac (34741321829121622030541) (5048122173231326045000) := rfl
  have hBridge2 : q11EdgeS003G007082Y = N3.frac (224658624870000000) (1009624434646265209) := rfl
  have hInt3 : (5048122173231326045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1009624434646265209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1123293124350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (224658624870000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (34741321829121622030541 : Int) * 1009624434646265209 * (1123293124350000000000 : Int) = (34741321829121622030541 : Int) * 5048122173231326045000 * (224658624870000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G007082F04U / q11EdgeS003G007082Y) = N3.frac (34741321829121622030541) (1123293124350000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G007082F04AtanArgument = N3.frac (34741321829121622030541) (1123293124350000000000) := rfl
  have hInt10 : (1123293124350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1123293124350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (34741321829121622030541 : Int) * 1123293124350000000000 = (34741321829121622030541 : Int) * 1123293124350000000000 := rfl
  have hBridge13 : (q11EdgeS003G007082F04U / q11EdgeS003G007082Y) = q11EdgeS003G007082F04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G007082F04LogK : Int := 6
def q11EdgeS003G007082F04LogDown : Rat := ((814529093313 : Rat) / 1099511627776)
def q11EdgeS003G007082F04LogUp : Rat := ((407264546657 : Rat) / 549755813888)
def q11EdgeS003G007082F04LogY : Rat := ((-284982534463 : Rat) / 1914040721089)
theorem q11EdgeS003G007082F04LogK_exact : logRed q11EdgeS003G007082F04LogArgument = q11EdgeS003G007082F04LogK := by
  have hBridge1 : q11EdgeS003G007082F04LogArgument = N3.frac (1208221229877814510012979987877290915936752681) (25483537475869766202967303309095342025000000) := rfl
  have hInt2 : (25483537475869766202967303309095342025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (5771290511451385946897041334628078243557721 : Int) * 1208221229877814510012979987877290915936752681 + (-273627463468549031772007416477087974605343645 : Int) * 25483537475869766202967303309095342025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G007082F04LogArgument.num = (1208221229877814510012979987877290915936752681 : Int) ∧ q11EdgeS003G007082F04LogArgument.den = (25483537475869766202967303309095342025000000 : Nat) := N3.canonical hInt2 (5771290511451385946897041334628078243557721) (-273627463468549031772007416477087974605343645) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 149 ≤ 1208221229877814510012979987877290915936752681 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1208221229877814510012979987877290915936752681 : Nat) < 2 ^ (149 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1208221229877814510012979987877290915936752681 = 149 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25483537475869766202967303309095342025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25483537475869766202967303309095342025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25483537475869766202967303309095342025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (25483537475869766202967303309095342025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (815473199227832518494953705891050944800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1208221229877814510012979987877290915936752681 : Int) * 1 * (815473199227832518494953705891050944800000000 : Int) = (1208221229877814510012979987877290915936752681 : Int) * 25483537475869766202967303309095342025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS003G007082F04LogArgument / pow2z (5 : Int)) = N3.frac (1208221229877814510012979987877290915936752681) (815473199227832518494953705891050944800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (815473199227832518494953705891050944800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 815473199227832518494953705891050944799999999 rfl
  have hInt41 : (4 : Int) * 815473199227832518494953705891050944800000000 < (1208221229877814510012979987877290915936752681 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 362770892722113456059125140067668968610258042 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS003G007082F04LogArgument / pow2z (5 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (149 : Int) - 144 = 5 := rfl
  have he : (Nat.log2 q11EdgeS003G007082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G007082F04LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1208221229877814510012979987877290915936752681 : Int) - (Nat.log2 25483537475869766202967303309095342025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS003G007082F04LogArgument (5) he hBridge42
theorem q11EdgeS003G007082F04LogDown_exact : rdn (q11EdgeS003G007082F04LogArgument / pow2z q11EdgeS003G007082F04LogK) = q11EdgeS003G007082F04LogDown := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G007082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS003G007082F04LogK]
  have hBridge8 : pow2z q11EdgeS003G007082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G007082F04LogArgument = N3.frac (1208221229877814510012979987877290915936752681) (25483537475869766202967303309095342025000000) := rfl
  have hInt10 : (25483537475869766202967303309095342025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1630946398455665036989907411782101889600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1208221229877814510012979987877290915936752681 : Int) * 1 * (1630946398455665036989907411782101889600000000 : Int) = (1208221229877814510012979987877290915936752681 : Int) * 25483537475869766202967303309095342025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS003G007082F04LogArgument / pow2z q11EdgeS003G007082F04LogK) = N3.frac (1208221229877814510012979987877290915936752681) (1630946398455665036989907411782101889600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1630946398455665036989907411782101889600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (814529093313 : Int) * 1630946398455665036989907411782101889600000000 ≤ (1208221229877814510012979987877290915936752681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 280851485939586508778896269444895905042067456 rfl
  have hInt18 : (1208221229877814510012979987877290915936752681 : Int) * 1099511627776 < ((814529093313 : Int)+1) * 1630946398455665036989907411782101889600000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1350094912516078528211011142337205984557932543 rfl
  have hBridge19 : (rdn (q11EdgeS003G007082F04LogArgument / pow2z q11EdgeS003G007082F04LogK)) = N3.frac (814529093313) 1099511627776 := root129_rdn_cert (814529093313 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G007082F04LogDown = N3.frac (814529093313) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (814529093313 : Int) * 1099511627776 = (814529093313 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G007082F04LogArgument / pow2z q11EdgeS003G007082F04LogK)) = q11EdgeS003G007082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G007082F04LogUp_exact : rup (q11EdgeS003G007082F04LogArgument / pow2z q11EdgeS003G007082F04LogK) = q11EdgeS003G007082F04LogUp := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G007082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS003G007082F04LogK]
  have hBridge8 : pow2z q11EdgeS003G007082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G007082F04LogArgument = N3.frac (1208221229877814510012979987877290915936752681) (25483537475869766202967303309095342025000000) := rfl
  have hInt10 : (25483537475869766202967303309095342025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1630946398455665036989907411782101889600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1208221229877814510012979987877290915936752681 : Int) * 1 * (1630946398455665036989907411782101889600000000 : Int) = (1208221229877814510012979987877290915936752681 : Int) * 25483537475869766202967303309095342025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS003G007082F04LogArgument / pow2z q11EdgeS003G007082F04LogK) = N3.frac (1208221229877814510012979987877290915936752681) (1630946398455665036989907411782101889600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1630946398455665036989907411782101889600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((814529093314 : Int)-1) * 1630946398455665036989907411782101889600000000 < (1208221229877814510012979987877290915936752681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 280851485939586508778896269444895905042067455 rfl
  have hInt18 : (1208221229877814510012979987877290915936752681 : Int) * 1099511627776 ≤ (814529093314 : Int) * 1630946398455665036989907411782101889600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1350094912516078528211011142337205984557932544 rfl
  have hBridge19 : (rup (q11EdgeS003G007082F04LogArgument / pow2z q11EdgeS003G007082F04LogK)) = N3.frac (814529093314) 1099511627776 := root129_rup_cert (814529093314 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G007082F04LogUp = N3.frac (407264546657) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (814529093314 : Int) * 549755813888 = (407264546657 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G007082F04LogArgument / pow2z q11EdgeS003G007082F04LogK)) = q11EdgeS003G007082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G007082F04LogY_exact : logCoordinate q11EdgeS003G007082F04LogDown = q11EdgeS003G007082F04LogY := by
  have hBridge1 : q11EdgeS003G007082F04LogDown = N3.frac (814529093313) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((814529093313 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-284982534463 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G007082F04LogDown - (1 : Rat)) = N3.frac (-284982534463) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((814529093313 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1914040721089 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G007082F04LogDown + (1 : Rat)) = N3.frac (1914040721089) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1914040721089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1914040721089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-284982534463 : Int) * 1099511627776 * (1914040721089 : Int) = (-284982534463 : Int) * 1099511627776 * (1914040721089 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G007082F04LogDown - (1 : Rat)) / (q11EdgeS003G007082F04LogDown + (1 : Rat))) = N3.frac (-284982534463) (1914040721089) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G007082F04LogDown = ((q11EdgeS003G007082F04LogDown - (1 : Rat)) / (q11EdgeS003G007082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G007082F04LogDown = N3.frac (-284982534463) (1914040721089) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G007082F04LogY = N3.frac (-284982534463) (1914040721089) := rfl
  have hInt23 : (1914040721089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1914040721089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-284982534463 : Int) * 1914040721089 = (-284982534463 : Int) * 1914040721089 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G007082F04LogDown = q11EdgeS003G007082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G007082F04LogH0 : Rat := ((29920214469775631263462944484497831910375604916221489840360822406980307338392693251856314979086113521558290124401661856233244 : Rat) / 29697797734137941109479385790790655054155438111854938873869809183618307361941633726225588400778835672242314894245956563312045)
def q11EdgeS003G007082F04LogH1 : Rat := ((2738614942311277437528268727325296638647976619458086127501149525085189550813820088398783722351673071 : Rat) / 8106285564060735971963122285256717586274719981450659799263893301084782564346246217962224910623833645)
def q11EdgeS003G007082F04LogH2 : Rat := ((449667353062297648885189903229496805005402968401101357730633231516868429024 : Rat) / 2212684800212070303044868755771176456769276580347598393360306344570969923245)
def q11EdgeS003G007082F04LogH3 : Rat := ((17559290952471084214956595666455635322340307864875 : Rat) / 120794511528087751730113575219059491445864394044169)
def q11EdgeS003G007082F04LogH4 : Rat := ((3730000555126953166099132 : Rat) / 32971966937882091804113289)
def q11EdgeS003G007082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G007082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G007082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G007082F04LogP1 : Rat := ((81215044948954982698369 : Rat) / 3663551881986899089345921)
def q11EdgeS003G007082F04LogP2 : Rat := ((6595883526060778248250113314533808136435260161 : Rat) / 13421612392009750192234841691006610160651599338241)
def q11EdgeS003G007082F04LogP3 : Rat := ((535684977047097789459338811530566523631721280987098988681228305377409 : Rat) / 49170773338046006734330416794915032372650590674391075408006807657132664961)
def q11EdgeS003G007082F04LogP4 : Rat := ((43505679489359965168747815473393955316496417983636463168392481113164252434626391199753745921 : Rat) / 180139679201349688265847161894593724139438221810014662205864295579661834763249915954716109124974081)
def q11EdgeS003G007082F04LogP5 : Rat := ((3533315715263198430124694076110110620390416002996752447377877894194566770830501259512962310343708084675952207102849 : Rat) / 659951060758620913543986350906459001203454180263443086085995759635962385820925193916124186683974126049829219872132368073601)
def q11EdgeS003G007082F04LogP6 : Rat := ((286958394633949685528771709151873932078204063891223276818631636160408159060381297935422501555132719303813079261102767971560411865927553281 : Rat) / 2417764950661496035655567131463274725080363840796902031877328528124882160444046212705675855834200128299122528871367755891696394100118412745877131521)
theorem q11EdgeS003G007082F04LogH6_exact : hsum (q11EdgeS003G007082F04LogY ^ 2) 6 0 = q11EdgeS003G007082F04LogH6 := by
  have hBridge1 : q11EdgeS003G007082F04LogY = N3.frac (-284982534463) (1914040721089) := rfl
  have hInt2 : (1914040721089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1914040721089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3663551881986899089345921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-284982534463 : Int) * (-284982534463 : Int) * (3663551881986899089345921 : Int) = (81215044948954982698369 : Int) * 1914040721089 * 1914040721089 := rfl
  have hBridge6 : (q11EdgeS003G007082F04LogY * q11EdgeS003G007082F04LogY) = N3.frac (81215044948954982698369) (3663551881986899089345921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082F04LogY ^ 2) = (q11EdgeS003G007082F04LogY * q11EdgeS003G007082F04LogY) := pow_two q11EdgeS003G007082F04LogY
  have hBridge8 : (q11EdgeS003G007082F04LogY ^ 2) = N3.frac (81215044948954982698369) (3663551881986899089345921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G007082F04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G007082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G007082F04LogH5_exact : hsum (q11EdgeS003G007082F04LogY ^ 2) 5 1 = q11EdgeS003G007082F04LogH5 := by
  have hBridge1 : q11EdgeS003G007082F04LogY = N3.frac (-284982534463) (1914040721089) := rfl
  have hInt2 : (1914040721089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1914040721089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3663551881986899089345921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-284982534463 : Int) * (-284982534463 : Int) * (3663551881986899089345921 : Int) = (81215044948954982698369 : Int) * 1914040721089 * 1914040721089 := rfl
  have hBridge6 : (q11EdgeS003G007082F04LogY * q11EdgeS003G007082F04LogY) = N3.frac (81215044948954982698369) (3663551881986899089345921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082F04LogY ^ 2) = (q11EdgeS003G007082F04LogY * q11EdgeS003G007082F04LogY) := pow_two q11EdgeS003G007082F04LogY
  have hBridge8 : (q11EdgeS003G007082F04LogY ^ 2) = N3.frac (81215044948954982698369) (3663551881986899089345921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G007082F04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G007082F04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3663551881986899089345921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (81215044948954982698369 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3663551881986899089345921 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G007082F04LogY ^ 2) * q11EdgeS003G007082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G007082F04LogY ^ 2) * q11EdgeS003G007082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G007082F04LogY ^ 2) * q11EdgeS003G007082F04LogH6)) = q11EdgeS003G007082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G007082F04LogY ^ 2) 5 0 q11EdgeS003G007082F04LogH6 q11EdgeS003G007082F04LogH5 q11EdgeS003G007082F04LogH6_exact hBridge32
theorem q11EdgeS003G007082F04LogH4_exact : hsum (q11EdgeS003G007082F04LogY ^ 2) 4 2 = q11EdgeS003G007082F04LogH4 := by
  have hBridge1 : q11EdgeS003G007082F04LogY = N3.frac (-284982534463) (1914040721089) := rfl
  have hInt2 : (1914040721089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1914040721089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3663551881986899089345921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-284982534463 : Int) * (-284982534463 : Int) * (3663551881986899089345921 : Int) = (81215044948954982698369 : Int) * 1914040721089 * 1914040721089 := rfl
  have hBridge6 : (q11EdgeS003G007082F04LogY * q11EdgeS003G007082F04LogY) = N3.frac (81215044948954982698369) (3663551881986899089345921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082F04LogY ^ 2) = (q11EdgeS003G007082F04LogY * q11EdgeS003G007082F04LogY) := pow_two q11EdgeS003G007082F04LogY
  have hBridge8 : (q11EdgeS003G007082F04LogY ^ 2) = N3.frac (81215044948954982698369) (3663551881986899089345921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G007082F04LogH4 = N3.frac (3730000555126953166099132) (32971966937882091804113289) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G007082F04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3663551881986899089345921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3663551881986899089345921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (81215044948954982698369 : Int) * (1 : Int) * (3663551881986899089345921 : Int) = (7383185904450452972579 : Int) * 3663551881986899089345921 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G007082F04LogY ^ 2) * q11EdgeS003G007082F04LogH5) = N3.frac (7383185904450452972579) (3663551881986899089345921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3663551881986899089345921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (32971966937882091804113289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3663551881986899089345921 + (7383185904450452972579 : Int) * 9) * (32971966937882091804113289 : Int) = (3730000555126953166099132 : Int) * 9 * 3663551881986899089345921 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G007082F04LogY ^ 2) * q11EdgeS003G007082F04LogH5)) = N3.frac (3730000555126953166099132) (32971966937882091804113289) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (32971966937882091804113289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (32971966937882091804113289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3730000555126953166099132 : Int) * 32971966937882091804113289 = (3730000555126953166099132 : Int) * 32971966937882091804113289 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G007082F04LogY ^ 2) * q11EdgeS003G007082F04LogH5)) = q11EdgeS003G007082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G007082F04LogY ^ 2) 4 1 q11EdgeS003G007082F04LogH5 q11EdgeS003G007082F04LogH4 q11EdgeS003G007082F04LogH5_exact hBridge32
theorem q11EdgeS003G007082F04LogH3_exact : hsum (q11EdgeS003G007082F04LogY ^ 2) 3 3 = q11EdgeS003G007082F04LogH3 := by
  have hBridge1 : q11EdgeS003G007082F04LogY = N3.frac (-284982534463) (1914040721089) := rfl
  have hInt2 : (1914040721089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1914040721089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3663551881986899089345921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-284982534463 : Int) * (-284982534463 : Int) * (3663551881986899089345921 : Int) = (81215044948954982698369 : Int) * 1914040721089 * 1914040721089 := rfl
  have hBridge6 : (q11EdgeS003G007082F04LogY * q11EdgeS003G007082F04LogY) = N3.frac (81215044948954982698369) (3663551881986899089345921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082F04LogY ^ 2) = (q11EdgeS003G007082F04LogY * q11EdgeS003G007082F04LogY) := pow_two q11EdgeS003G007082F04LogY
  have hBridge8 : (q11EdgeS003G007082F04LogY ^ 2) = N3.frac (81215044948954982698369) (3663551881986899089345921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G007082F04LogH3 = N3.frac (17559290952471084214956595666455635322340307864875) (120794511528087751730113575219059491445864394044169) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G007082F04LogH4 = N3.frac (3730000555126953166099132) (32971966937882091804113289) := rfl
  have hInt19 : (3663551881986899089345921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32971966937882091804113289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (120794511528087751730113575219059491445864394044169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (81215044948954982698369 : Int) * (3730000555126953166099132 : Int) * (120794511528087751730113575219059491445864394044169 : Int) = (302932162744262539226084920875707972931108715708 : Int) * 3663551881986899089345921 * 32971966937882091804113289 := rfl
  have hBridge23 : ((q11EdgeS003G007082F04LogY ^ 2) * q11EdgeS003G007082F04LogH4) = N3.frac (302932162744262539226084920875707972931108715708) (120794511528087751730113575219059491445864394044169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (120794511528087751730113575219059491445864394044169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (120794511528087751730113575219059491445864394044169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 120794511528087751730113575219059491445864394044169 + (302932162744262539226084920875707972931108715708 : Int) * 7) * (120794511528087751730113575219059491445864394044169 : Int) = (17559290952471084214956595666455635322340307864875 : Int) * 7 * 120794511528087751730113575219059491445864394044169 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G007082F04LogY ^ 2) * q11EdgeS003G007082F04LogH4)) = N3.frac (17559290952471084214956595666455635322340307864875) (120794511528087751730113575219059491445864394044169) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (120794511528087751730113575219059491445864394044169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (120794511528087751730113575219059491445864394044169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (17559290952471084214956595666455635322340307864875 : Int) * 120794511528087751730113575219059491445864394044169 = (17559290952471084214956595666455635322340307864875 : Int) * 120794511528087751730113575219059491445864394044169 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G007082F04LogY ^ 2) * q11EdgeS003G007082F04LogH4)) = q11EdgeS003G007082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G007082F04LogY ^ 2) 3 2 q11EdgeS003G007082F04LogH4 q11EdgeS003G007082F04LogH3 q11EdgeS003G007082F04LogH4_exact hBridge32
theorem q11EdgeS003G007082F04LogH2_exact : hsum (q11EdgeS003G007082F04LogY ^ 2) 2 4 = q11EdgeS003G007082F04LogH2 := by
  have hBridge1 : q11EdgeS003G007082F04LogY = N3.frac (-284982534463) (1914040721089) := rfl
  have hInt2 : (1914040721089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1914040721089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3663551881986899089345921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-284982534463 : Int) * (-284982534463 : Int) * (3663551881986899089345921 : Int) = (81215044948954982698369 : Int) * 1914040721089 * 1914040721089 := rfl
  have hBridge6 : (q11EdgeS003G007082F04LogY * q11EdgeS003G007082F04LogY) = N3.frac (81215044948954982698369) (3663551881986899089345921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082F04LogY ^ 2) = (q11EdgeS003G007082F04LogY * q11EdgeS003G007082F04LogY) := pow_two q11EdgeS003G007082F04LogY
  have hBridge8 : (q11EdgeS003G007082F04LogY ^ 2) = N3.frac (81215044948954982698369) (3663551881986899089345921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G007082F04LogH2 = N3.frac (449667353062297648885189903229496805005402968401101357730633231516868429024) (2212684800212070303044868755771176456769276580347598393360306344570969923245) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G007082F04LogH3 = N3.frac (17559290952471084214956595666455635322340307864875) (120794511528087751730113575219059491445864394044169) := rfl
  have hInt19 : (3663551881986899089345921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (120794511528087751730113575219059491445864394044169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (442536960042414060608973751154235291353855316069519678672061268914193984649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (81215044948954982698369 : Int) * (17559290952471084214956595666455635322340307864875 : Int) * (442536960042414060608973751154235291353855316069519678672061268914193984649 : Int) = (1426078603976717655243230415052302730309530466316335811714392520534888875 : Int) * 3663551881986899089345921 * 120794511528087751730113575219059491445864394044169 := rfl
  have hBridge23 : ((q11EdgeS003G007082F04LogY ^ 2) * q11EdgeS003G007082F04LogH3) = N3.frac (1426078603976717655243230415052302730309530466316335811714392520534888875) (442536960042414060608973751154235291353855316069519678672061268914193984649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (442536960042414060608973751154235291353855316069519678672061268914193984649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2212684800212070303044868755771176456769276580347598393360306344570969923245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 442536960042414060608973751154235291353855316069519678672061268914193984649 + (1426078603976717655243230415052302730309530466316335811714392520534888875 : Int) * 5) * (2212684800212070303044868755771176456769276580347598393360306344570969923245 : Int) = (449667353062297648885189903229496805005402968401101357730633231516868429024 : Int) * 5 * 442536960042414060608973751154235291353855316069519678672061268914193984649 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G007082F04LogY ^ 2) * q11EdgeS003G007082F04LogH3)) = N3.frac (449667353062297648885189903229496805005402968401101357730633231516868429024) (2212684800212070303044868755771176456769276580347598393360306344570969923245) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2212684800212070303044868755771176456769276580347598393360306344570969923245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2212684800212070303044868755771176456769276580347598393360306344570969923245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (449667353062297648885189903229496805005402968401101357730633231516868429024 : Int) * 2212684800212070303044868755771176456769276580347598393360306344570969923245 = (449667353062297648885189903229496805005402968401101357730633231516868429024 : Int) * 2212684800212070303044868755771176456769276580347598393360306344570969923245 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G007082F04LogY ^ 2) * q11EdgeS003G007082F04LogH3)) = q11EdgeS003G007082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G007082F04LogY ^ 2) 2 3 q11EdgeS003G007082F04LogH3 q11EdgeS003G007082F04LogH2 q11EdgeS003G007082F04LogH3_exact hBridge32
theorem q11EdgeS003G007082F04LogH1_exact : hsum (q11EdgeS003G007082F04LogY ^ 2) 1 5 = q11EdgeS003G007082F04LogH1 := by
  have hBridge1 : q11EdgeS003G007082F04LogY = N3.frac (-284982534463) (1914040721089) := rfl
  have hInt2 : (1914040721089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1914040721089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3663551881986899089345921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-284982534463 : Int) * (-284982534463 : Int) * (3663551881986899089345921 : Int) = (81215044948954982698369 : Int) * 1914040721089 * 1914040721089 := rfl
  have hBridge6 : (q11EdgeS003G007082F04LogY * q11EdgeS003G007082F04LogY) = N3.frac (81215044948954982698369) (3663551881986899089345921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082F04LogY ^ 2) = (q11EdgeS003G007082F04LogY * q11EdgeS003G007082F04LogY) := pow_two q11EdgeS003G007082F04LogY
  have hBridge8 : (q11EdgeS003G007082F04LogY ^ 2) = N3.frac (81215044948954982698369) (3663551881986899089345921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G007082F04LogH1 = N3.frac (2738614942311277437528268727325296638647976619458086127501149525085189550813820088398783722351673071) (8106285564060735971963122285256717586274719981450659799263893301084782564346246217962224910623833645) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G007082F04LogH2 = N3.frac (449667353062297648885189903229496805005402968401101357730633231516868429024) (2212684800212070303044868755771176456769276580347598393360306344570969923245) := rfl
  have hInt19 : (3663551881986899089345921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2212684800212070303044868755771176456769276580347598393360306344570969923245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8106285564060735971963122285256717586274719981450659799263893301084782564346246217962224910623833645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (81215044948954982698369 : Int) * (449667353062297648885189903229496805005402968401101357730633231516868429024 : Int) * (8106285564060735971963122285256717586274719981450659799263893301084782564346246217962224910623833645 : Int) = (36519754291032113540561298906390776556403292307866194413185091390262029365071349078042085477061856 : Int) * 3663551881986899089345921 * 2212684800212070303044868755771176456769276580347598393360306344570969923245 := rfl
  have hBridge23 : ((q11EdgeS003G007082F04LogY ^ 2) * q11EdgeS003G007082F04LogH2) = N3.frac (36519754291032113540561298906390776556403292307866194413185091390262029365071349078042085477061856) (8106285564060735971963122285256717586274719981450659799263893301084782564346246217962224910623833645) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8106285564060735971963122285256717586274719981450659799263893301084782564346246217962224910623833645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8106285564060735971963122285256717586274719981450659799263893301084782564346246217962224910623833645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8106285564060735971963122285256717586274719981450659799263893301084782564346246217962224910623833645 + (36519754291032113540561298906390776556403292307866194413185091390262029365071349078042085477061856 : Int) * 3) * (8106285564060735971963122285256717586274719981450659799263893301084782564346246217962224910623833645 : Int) = (2738614942311277437528268727325296638647976619458086127501149525085189550813820088398783722351673071 : Int) * 3 * 8106285564060735971963122285256717586274719981450659799263893301084782564346246217962224910623833645 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G007082F04LogY ^ 2) * q11EdgeS003G007082F04LogH2)) = N3.frac (2738614942311277437528268727325296638647976619458086127501149525085189550813820088398783722351673071) (8106285564060735971963122285256717586274719981450659799263893301084782564346246217962224910623833645) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8106285564060735971963122285256717586274719981450659799263893301084782564346246217962224910623833645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8106285564060735971963122285256717586274719981450659799263893301084782564346246217962224910623833645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2738614942311277437528268727325296638647976619458086127501149525085189550813820088398783722351673071 : Int) * 8106285564060735971963122285256717586274719981450659799263893301084782564346246217962224910623833645 = (2738614942311277437528268727325296638647976619458086127501149525085189550813820088398783722351673071 : Int) * 8106285564060735971963122285256717586274719981450659799263893301084782564346246217962224910623833645 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G007082F04LogY ^ 2) * q11EdgeS003G007082F04LogH2)) = q11EdgeS003G007082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G007082F04LogY ^ 2) 1 4 q11EdgeS003G007082F04LogH2 q11EdgeS003G007082F04LogH1 q11EdgeS003G007082F04LogH2_exact hBridge32
theorem q11EdgeS003G007082F04LogH0_exact : hsum (q11EdgeS003G007082F04LogY ^ 2) 0 6 = q11EdgeS003G007082F04LogH0 := by
  have hBridge1 : q11EdgeS003G007082F04LogY = N3.frac (-284982534463) (1914040721089) := rfl
  have hInt2 : (1914040721089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1914040721089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3663551881986899089345921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-284982534463 : Int) * (-284982534463 : Int) * (3663551881986899089345921 : Int) = (81215044948954982698369 : Int) * 1914040721089 * 1914040721089 := rfl
  have hBridge6 : (q11EdgeS003G007082F04LogY * q11EdgeS003G007082F04LogY) = N3.frac (81215044948954982698369) (3663551881986899089345921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082F04LogY ^ 2) = (q11EdgeS003G007082F04LogY * q11EdgeS003G007082F04LogY) := pow_two q11EdgeS003G007082F04LogY
  have hBridge8 : (q11EdgeS003G007082F04LogY ^ 2) = N3.frac (81215044948954982698369) (3663551881986899089345921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G007082F04LogH0 = N3.frac (29920214469775631263462944484497831910375604916221489840360822406980307338392693251856314979086113521558290124401661856233244) (29697797734137941109479385790790655054155438111854938873869809183618307361941633726225588400778835672242314894245956563312045) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G007082F04LogH1 = N3.frac (2738614942311277437528268727325296638647976619458086127501149525085189550813820088398783722351673071) (8106285564060735971963122285256717586274719981450659799263893301084782564346246217962224910623833645) := rfl
  have hInt19 : (3663551881986899089345921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8106285564060735971963122285256717586274719981450659799263893301084782564346246217962224910623833645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (29697797734137941109479385790790655054155438111854938873869809183618307361941633726225588400778835672242314894245956563312045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (81215044948954982698369 : Int) * (2738614942311277437528268727325296638647976619458086127501149525085189550813820088398783722351673071 : Int) * (29697797734137941109479385790790655054155438111854938873869809183618307361941633726225588400778835672242314894245956563312045 : Int) = (222416735637690153983558693707176856220166804366550966491013223361999976451059525630726578307277849315975230155705292921199 : Int) * 3663551881986899089345921 * 8106285564060735971963122285256717586274719981450659799263893301084782564346246217962224910623833645 := rfl
  have hBridge23 : ((q11EdgeS003G007082F04LogY ^ 2) * q11EdgeS003G007082F04LogH1) = N3.frac (222416735637690153983558693707176856220166804366550966491013223361999976451059525630726578307277849315975230155705292921199) (29697797734137941109479385790790655054155438111854938873869809183618307361941633726225588400778835672242314894245956563312045) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (29697797734137941109479385790790655054155438111854938873869809183618307361941633726225588400778835672242314894245956563312045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (29697797734137941109479385790790655054155438111854938873869809183618307361941633726225588400778835672242314894245956563312045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 29697797734137941109479385790790655054155438111854938873869809183618307361941633726225588400778835672242314894245956563312045 + (222416735637690153983558693707176856220166804366550966491013223361999976451059525630726578307277849315975230155705292921199 : Int) * 1) * (29697797734137941109479385790790655054155438111854938873869809183618307361941633726225588400778835672242314894245956563312045 : Int) = (29920214469775631263462944484497831910375604916221489840360822406980307338392693251856314979086113521558290124401661856233244 : Int) * 1 * 29697797734137941109479385790790655054155438111854938873869809183618307361941633726225588400778835672242314894245956563312045 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G007082F04LogY ^ 2) * q11EdgeS003G007082F04LogH1)) = N3.frac (29920214469775631263462944484497831910375604916221489840360822406980307338392693251856314979086113521558290124401661856233244) (29697797734137941109479385790790655054155438111854938873869809183618307361941633726225588400778835672242314894245956563312045) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (29697797734137941109479385790790655054155438111854938873869809183618307361941633726225588400778835672242314894245956563312045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (29697797734137941109479385790790655054155438111854938873869809183618307361941633726225588400778835672242314894245956563312045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (29920214469775631263462944484497831910375604916221489840360822406980307338392693251856314979086113521558290124401661856233244 : Int) * 29697797734137941109479385790790655054155438111854938873869809183618307361941633726225588400778835672242314894245956563312045 = (29920214469775631263462944484497831910375604916221489840360822406980307338392693251856314979086113521558290124401661856233244 : Int) * 29697797734137941109479385790790655054155438111854938873869809183618307361941633726225588400778835672242314894245956563312045 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G007082F04LogY ^ 2) * q11EdgeS003G007082F04LogH1)) = q11EdgeS003G007082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G007082F04LogY ^ 2) 0 5 q11EdgeS003G007082F04LogH1 q11EdgeS003G007082F04LogH0 q11EdgeS003G007082F04LogH1_exact hBridge32
theorem q11EdgeS003G007082F04LogP0_exact : (q11EdgeS003G007082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G007082F04LogP0 := by
  have hBridge1 : q11EdgeS003G007082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G007082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G007082F04LogP1_exact : (q11EdgeS003G007082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G007082F04LogP1 := by
  have hBridge1 : q11EdgeS003G007082F04LogP1 = N3.frac (81215044948954982698369) (3663551881986899089345921) := rfl
  have hBridge2 : q11EdgeS003G007082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G007082F04LogY = N3.frac (-284982534463) (1914040721089) := rfl
  have hInt4 : (1914040721089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1914040721089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3663551881986899089345921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-284982534463 : Int) * (-284982534463 : Int) * (3663551881986899089345921 : Int) = (81215044948954982698369 : Int) * 1914040721089 * 1914040721089 := rfl
  have hBridge8 : (q11EdgeS003G007082F04LogY * q11EdgeS003G007082F04LogY) = N3.frac (81215044948954982698369) (3663551881986899089345921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G007082F04LogY ^ 2) = (q11EdgeS003G007082F04LogY * q11EdgeS003G007082F04LogY) := pow_two q11EdgeS003G007082F04LogY
  have hBridge10 : (q11EdgeS003G007082F04LogY ^ 2) = N3.frac (81215044948954982698369) (3663551881986899089345921) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3663551881986899089345921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3663551881986899089345921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (81215044948954982698369 : Int) * (3663551881986899089345921 : Int) = (81215044948954982698369 : Int) * 1 * 3663551881986899089345921 := rfl
  have hBridge15 : (q11EdgeS003G007082F04LogP0 * (q11EdgeS003G007082F04LogY ^ 2)) = N3.frac (81215044948954982698369) (3663551881986899089345921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3663551881986899089345921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3663551881986899089345921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (81215044948954982698369 : Int) * 3663551881986899089345921 = (81215044948954982698369 : Int) * 3663551881986899089345921 := rfl
  have hBridge19 : (q11EdgeS003G007082F04LogP0 * (q11EdgeS003G007082F04LogY ^ 2)) = q11EdgeS003G007082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G007082F04LogY ^ 2) 0 q11EdgeS003G007082F04LogP0 q11EdgeS003G007082F04LogP1 q11EdgeS003G007082F04LogP0_exact hBridge19
theorem q11EdgeS003G007082F04LogP2_exact : (q11EdgeS003G007082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G007082F04LogP2 := by
  have hBridge1 : q11EdgeS003G007082F04LogP2 = N3.frac (6595883526060778248250113314533808136435260161) (13421612392009750192234841691006610160651599338241) := rfl
  have hBridge2 : q11EdgeS003G007082F04LogP1 = N3.frac (81215044948954982698369) (3663551881986899089345921) := rfl
  have hBridge3 : q11EdgeS003G007082F04LogY = N3.frac (-284982534463) (1914040721089) := rfl
  have hInt4 : (1914040721089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1914040721089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3663551881986899089345921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-284982534463 : Int) * (-284982534463 : Int) * (3663551881986899089345921 : Int) = (81215044948954982698369 : Int) * 1914040721089 * 1914040721089 := rfl
  have hBridge8 : (q11EdgeS003G007082F04LogY * q11EdgeS003G007082F04LogY) = N3.frac (81215044948954982698369) (3663551881986899089345921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G007082F04LogY ^ 2) = (q11EdgeS003G007082F04LogY * q11EdgeS003G007082F04LogY) := pow_two q11EdgeS003G007082F04LogY
  have hBridge10 : (q11EdgeS003G007082F04LogY ^ 2) = N3.frac (81215044948954982698369) (3663551881986899089345921) := hBridge9.trans hBridge8
  have hInt11 : (3663551881986899089345921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3663551881986899089345921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13421612392009750192234841691006610160651599338241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (81215044948954982698369 : Int) * (81215044948954982698369 : Int) * (13421612392009750192234841691006610160651599338241 : Int) = (6595883526060778248250113314533808136435260161 : Int) * 3663551881986899089345921 * 3663551881986899089345921 := rfl
  have hBridge15 : (q11EdgeS003G007082F04LogP1 * (q11EdgeS003G007082F04LogY ^ 2)) = N3.frac (6595883526060778248250113314533808136435260161) (13421612392009750192234841691006610160651599338241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13421612392009750192234841691006610160651599338241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13421612392009750192234841691006610160651599338241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6595883526060778248250113314533808136435260161 : Int) * 13421612392009750192234841691006610160651599338241 = (6595883526060778248250113314533808136435260161 : Int) * 13421612392009750192234841691006610160651599338241 := rfl
  have hBridge19 : (q11EdgeS003G007082F04LogP1 * (q11EdgeS003G007082F04LogY ^ 2)) = q11EdgeS003G007082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G007082F04LogY ^ 2) 1 q11EdgeS003G007082F04LogP1 q11EdgeS003G007082F04LogP2 q11EdgeS003G007082F04LogP1_exact hBridge19
theorem q11EdgeS003G007082F04LogP3_exact : (q11EdgeS003G007082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G007082F04LogP3 := by
  have hBridge1 : q11EdgeS003G007082F04LogP3 = N3.frac (535684977047097789459338811530566523631721280987098988681228305377409) (49170773338046006734330416794915032372650590674391075408006807657132664961) := rfl
  have hBridge2 : q11EdgeS003G007082F04LogP2 = N3.frac (6595883526060778248250113314533808136435260161) (13421612392009750192234841691006610160651599338241) := rfl
  have hBridge3 : q11EdgeS003G007082F04LogY = N3.frac (-284982534463) (1914040721089) := rfl
  have hInt4 : (1914040721089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1914040721089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3663551881986899089345921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-284982534463 : Int) * (-284982534463 : Int) * (3663551881986899089345921 : Int) = (81215044948954982698369 : Int) * 1914040721089 * 1914040721089 := rfl
  have hBridge8 : (q11EdgeS003G007082F04LogY * q11EdgeS003G007082F04LogY) = N3.frac (81215044948954982698369) (3663551881986899089345921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G007082F04LogY ^ 2) = (q11EdgeS003G007082F04LogY * q11EdgeS003G007082F04LogY) := pow_two q11EdgeS003G007082F04LogY
  have hBridge10 : (q11EdgeS003G007082F04LogY ^ 2) = N3.frac (81215044948954982698369) (3663551881986899089345921) := hBridge9.trans hBridge8
  have hInt11 : (13421612392009750192234841691006610160651599338241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3663551881986899089345921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (49170773338046006734330416794915032372650590674391075408006807657132664961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6595883526060778248250113314533808136435260161 : Int) * (81215044948954982698369 : Int) * (49170773338046006734330416794915032372650590674391075408006807657132664961 : Int) = (535684977047097789459338811530566523631721280987098988681228305377409 : Int) * 13421612392009750192234841691006610160651599338241 * 3663551881986899089345921 := rfl
  have hBridge15 : (q11EdgeS003G007082F04LogP2 * (q11EdgeS003G007082F04LogY ^ 2)) = N3.frac (535684977047097789459338811530566523631721280987098988681228305377409) (49170773338046006734330416794915032372650590674391075408006807657132664961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (49170773338046006734330416794915032372650590674391075408006807657132664961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (49170773338046006734330416794915032372650590674391075408006807657132664961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (535684977047097789459338811530566523631721280987098988681228305377409 : Int) * 49170773338046006734330416794915032372650590674391075408006807657132664961 = (535684977047097789459338811530566523631721280987098988681228305377409 : Int) * 49170773338046006734330416794915032372650590674391075408006807657132664961 := rfl
  have hBridge19 : (q11EdgeS003G007082F04LogP2 * (q11EdgeS003G007082F04LogY ^ 2)) = q11EdgeS003G007082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G007082F04LogY ^ 2) 2 q11EdgeS003G007082F04LogP2 q11EdgeS003G007082F04LogP3 q11EdgeS003G007082F04LogP2_exact hBridge19
theorem q11EdgeS003G007082F04LogP4_exact : (q11EdgeS003G007082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G007082F04LogP4 := by
  have hBridge1 : q11EdgeS003G007082F04LogP4 = N3.frac (43505679489359965168747815473393955316496417983636463168392481113164252434626391199753745921) (180139679201349688265847161894593724139438221810014662205864295579661834763249915954716109124974081) := rfl
  have hBridge2 : q11EdgeS003G007082F04LogP3 = N3.frac (535684977047097789459338811530566523631721280987098988681228305377409) (49170773338046006734330416794915032372650590674391075408006807657132664961) := rfl
  have hBridge3 : q11EdgeS003G007082F04LogY = N3.frac (-284982534463) (1914040721089) := rfl
  have hInt4 : (1914040721089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1914040721089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3663551881986899089345921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-284982534463 : Int) * (-284982534463 : Int) * (3663551881986899089345921 : Int) = (81215044948954982698369 : Int) * 1914040721089 * 1914040721089 := rfl
  have hBridge8 : (q11EdgeS003G007082F04LogY * q11EdgeS003G007082F04LogY) = N3.frac (81215044948954982698369) (3663551881986899089345921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G007082F04LogY ^ 2) = (q11EdgeS003G007082F04LogY * q11EdgeS003G007082F04LogY) := pow_two q11EdgeS003G007082F04LogY
  have hBridge10 : (q11EdgeS003G007082F04LogY ^ 2) = N3.frac (81215044948954982698369) (3663551881986899089345921) := hBridge9.trans hBridge8
  have hInt11 : (49170773338046006734330416794915032372650590674391075408006807657132664961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3663551881986899089345921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (180139679201349688265847161894593724139438221810014662205864295579661834763249915954716109124974081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (535684977047097789459338811530566523631721280987098988681228305377409 : Int) * (81215044948954982698369 : Int) * (180139679201349688265847161894593724139438221810014662205864295579661834763249915954716109124974081 : Int) = (43505679489359965168747815473393955316496417983636463168392481113164252434626391199753745921 : Int) * 49170773338046006734330416794915032372650590674391075408006807657132664961 * 3663551881986899089345921 := rfl
  have hBridge15 : (q11EdgeS003G007082F04LogP3 * (q11EdgeS003G007082F04LogY ^ 2)) = N3.frac (43505679489359965168747815473393955316496417983636463168392481113164252434626391199753745921) (180139679201349688265847161894593724139438221810014662205864295579661834763249915954716109124974081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (180139679201349688265847161894593724139438221810014662205864295579661834763249915954716109124974081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (180139679201349688265847161894593724139438221810014662205864295579661834763249915954716109124974081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (43505679489359965168747815473393955316496417983636463168392481113164252434626391199753745921 : Int) * 180139679201349688265847161894593724139438221810014662205864295579661834763249915954716109124974081 = (43505679489359965168747815473393955316496417983636463168392481113164252434626391199753745921 : Int) * 180139679201349688265847161894593724139438221810014662205864295579661834763249915954716109124974081 := rfl
  have hBridge19 : (q11EdgeS003G007082F04LogP3 * (q11EdgeS003G007082F04LogY ^ 2)) = q11EdgeS003G007082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G007082F04LogY ^ 2) 3 q11EdgeS003G007082F04LogP3 q11EdgeS003G007082F04LogP4 q11EdgeS003G007082F04LogP3_exact hBridge19
theorem q11EdgeS003G007082F04LogP5_exact : (q11EdgeS003G007082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G007082F04LogP5 := by
  have hBridge1 : q11EdgeS003G007082F04LogP5 = N3.frac (3533315715263198430124694076110110620390416002996752447377877894194566770830501259512962310343708084675952207102849) (659951060758620913543986350906459001203454180263443086085995759635962385820925193916124186683974126049829219872132368073601) := rfl
  have hBridge2 : q11EdgeS003G007082F04LogP4 = N3.frac (43505679489359965168747815473393955316496417983636463168392481113164252434626391199753745921) (180139679201349688265847161894593724139438221810014662205864295579661834763249915954716109124974081) := rfl
  have hBridge3 : q11EdgeS003G007082F04LogY = N3.frac (-284982534463) (1914040721089) := rfl
  have hInt4 : (1914040721089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1914040721089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3663551881986899089345921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-284982534463 : Int) * (-284982534463 : Int) * (3663551881986899089345921 : Int) = (81215044948954982698369 : Int) * 1914040721089 * 1914040721089 := rfl
  have hBridge8 : (q11EdgeS003G007082F04LogY * q11EdgeS003G007082F04LogY) = N3.frac (81215044948954982698369) (3663551881986899089345921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G007082F04LogY ^ 2) = (q11EdgeS003G007082F04LogY * q11EdgeS003G007082F04LogY) := pow_two q11EdgeS003G007082F04LogY
  have hBridge10 : (q11EdgeS003G007082F04LogY ^ 2) = N3.frac (81215044948954982698369) (3663551881986899089345921) := hBridge9.trans hBridge8
  have hInt11 : (180139679201349688265847161894593724139438221810014662205864295579661834763249915954716109124974081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3663551881986899089345921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (659951060758620913543986350906459001203454180263443086085995759635962385820925193916124186683974126049829219872132368073601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (43505679489359965168747815473393955316496417983636463168392481113164252434626391199753745921 : Int) * (81215044948954982698369 : Int) * (659951060758620913543986350906459001203454180263443086085995759635962385820925193916124186683974126049829219872132368073601 : Int) = (3533315715263198430124694076110110620390416002996752447377877894194566770830501259512962310343708084675952207102849 : Int) * 180139679201349688265847161894593724139438221810014662205864295579661834763249915954716109124974081 * 3663551881986899089345921 := rfl
  have hBridge15 : (q11EdgeS003G007082F04LogP4 * (q11EdgeS003G007082F04LogY ^ 2)) = N3.frac (3533315715263198430124694076110110620390416002996752447377877894194566770830501259512962310343708084675952207102849) (659951060758620913543986350906459001203454180263443086085995759635962385820925193916124186683974126049829219872132368073601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (659951060758620913543986350906459001203454180263443086085995759635962385820925193916124186683974126049829219872132368073601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (659951060758620913543986350906459001203454180263443086085995759635962385820925193916124186683974126049829219872132368073601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3533315715263198430124694076110110620390416002996752447377877894194566770830501259512962310343708084675952207102849 : Int) * 659951060758620913543986350906459001203454180263443086085995759635962385820925193916124186683974126049829219872132368073601 = (3533315715263198430124694076110110620390416002996752447377877894194566770830501259512962310343708084675952207102849 : Int) * 659951060758620913543986350906459001203454180263443086085995759635962385820925193916124186683974126049829219872132368073601 := rfl
  have hBridge19 : (q11EdgeS003G007082F04LogP4 * (q11EdgeS003G007082F04LogY ^ 2)) = q11EdgeS003G007082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G007082F04LogY ^ 2) 4 q11EdgeS003G007082F04LogP4 q11EdgeS003G007082F04LogP5 q11EdgeS003G007082F04LogP4_exact hBridge19
theorem q11EdgeS003G007082F04LogP6_exact : (q11EdgeS003G007082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G007082F04LogP6 := by
  have hBridge1 : q11EdgeS003G007082F04LogP6 = N3.frac (286958394633949685528771709151873932078204063891223276818631636160408159060381297935422501555132719303813079261102767971560411865927553281) (2417764950661496035655567131463274725080363840796902031877328528124882160444046212705675855834200128299122528871367755891696394100118412745877131521) := rfl
  have hBridge2 : q11EdgeS003G007082F04LogP5 = N3.frac (3533315715263198430124694076110110620390416002996752447377877894194566770830501259512962310343708084675952207102849) (659951060758620913543986350906459001203454180263443086085995759635962385820925193916124186683974126049829219872132368073601) := rfl
  have hBridge3 : q11EdgeS003G007082F04LogY = N3.frac (-284982534463) (1914040721089) := rfl
  have hInt4 : (1914040721089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1914040721089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3663551881986899089345921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-284982534463 : Int) * (-284982534463 : Int) * (3663551881986899089345921 : Int) = (81215044948954982698369 : Int) * 1914040721089 * 1914040721089 := rfl
  have hBridge8 : (q11EdgeS003G007082F04LogY * q11EdgeS003G007082F04LogY) = N3.frac (81215044948954982698369) (3663551881986899089345921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G007082F04LogY ^ 2) = (q11EdgeS003G007082F04LogY * q11EdgeS003G007082F04LogY) := pow_two q11EdgeS003G007082F04LogY
  have hBridge10 : (q11EdgeS003G007082F04LogY ^ 2) = N3.frac (81215044948954982698369) (3663551881986899089345921) := hBridge9.trans hBridge8
  have hInt11 : (659951060758620913543986350906459001203454180263443086085995759635962385820925193916124186683974126049829219872132368073601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3663551881986899089345921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2417764950661496035655567131463274725080363840796902031877328528124882160444046212705675855834200128299122528871367755891696394100118412745877131521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3533315715263198430124694076110110620390416002996752447377877894194566770830501259512962310343708084675952207102849 : Int) * (81215044948954982698369 : Int) * (2417764950661496035655567131463274725080363840796902031877328528124882160444046212705675855834200128299122528871367755891696394100118412745877131521 : Int) = (286958394633949685528771709151873932078204063891223276818631636160408159060381297935422501555132719303813079261102767971560411865927553281 : Int) * 659951060758620913543986350906459001203454180263443086085995759635962385820925193916124186683974126049829219872132368073601 * 3663551881986899089345921 := rfl
  have hBridge15 : (q11EdgeS003G007082F04LogP5 * (q11EdgeS003G007082F04LogY ^ 2)) = N3.frac (286958394633949685528771709151873932078204063891223276818631636160408159060381297935422501555132719303813079261102767971560411865927553281) (2417764950661496035655567131463274725080363840796902031877328528124882160444046212705675855834200128299122528871367755891696394100118412745877131521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2417764950661496035655567131463274725080363840796902031877328528124882160444046212705675855834200128299122528871367755891696394100118412745877131521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2417764950661496035655567131463274725080363840796902031877328528124882160444046212705675855834200128299122528871367755891696394100118412745877131521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (286958394633949685528771709151873932078204063891223276818631636160408159060381297935422501555132719303813079261102767971560411865927553281 : Int) * 2417764950661496035655567131463274725080363840796902031877328528124882160444046212705675855834200128299122528871367755891696394100118412745877131521 = (286958394633949685528771709151873932078204063891223276818631636160408159060381297935422501555132719303813079261102767971560411865927553281 : Int) * 2417764950661496035655567131463274725080363840796902031877328528124882160444046212705675855834200128299122528871367755891696394100118412745877131521 := rfl
  have hBridge19 : (q11EdgeS003G007082F04LogP5 * (q11EdgeS003G007082F04LogY ^ 2)) = q11EdgeS003G007082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G007082F04LogY ^ 2) 5 q11EdgeS003G007082F04LogP5 q11EdgeS003G007082F04LogP6 q11EdgeS003G007082F04LogP5_exact hBridge19
def q11EdgeS003G007082F04LogPositive : QI := ⟨((4242874463135 : Rat) / 1099511627776), ((4242874463217 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G007082F04LogPositive_exact : logPos q11EdgeS003G007082F04LogArgument q11EdgeS003G007082F04LogK = q11EdgeS003G007082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G007082F04LogArgument q11EdgeS003G007082F04LogK q11EdgeS003G007082F04LogDown q11EdgeS003G007082F04LogUp q11EdgeS003G007082F04LogY q11EdgeS003G007082F04LogH0 q11EdgeS003G007082F04LogP6 q11EdgeS003G007082F04LogPositive
    q11EdgeS003G007082F04LogDown_exact q11EdgeS003G007082F04LogUp_exact q11EdgeS003G007082F04LogY_exact q11EdgeS003G007082F04LogH0_exact q11EdgeS003G007082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G007082F04LogDown = N3.frac (814529093313) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G007082F04LogUp = N3.frac (407264546657) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G007082F04LogY = N3.frac (-284982534463) (1914040721089) := rfl
  have hBridge7 : q11EdgeS003G007082F04LogH0 = N3.frac (29920214469775631263462944484497831910375604916221489840360822406980307338392693251856314979086113521558290124401661856233244) (29697797734137941109479385790790655054155438111854938873869809183618307361941633726225588400778835672242314894245956563312045) := rfl
  have hBridge8 : q11EdgeS003G007082F04LogP6 = N3.frac (286958394633949685528771709151873932078204063891223276818631636160408159060381297935422501555132719303813079261102767971560411865927553281) (2417764950661496035655567131463274725080363840796902031877328528124882160444046212705675855834200128299122528871367755891696394100118412745877131521) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (814529093313 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 814529093312 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G007082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1914040721089 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1914040721088 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-284982534463 : Int) * 1 < (0 : Int) * 1914040721089 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 284982534462 rfl
  have hBridge16 : q11EdgeS003G007082F04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G007082F04LogY) = N3.frac (284982534463) (1914040721089) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-284982534463) (1914040721089))
  have hInt18 : (1914040721089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (29697797734137941109479385790790655054155438111854938873869809183618307361941633726225588400778835672242314894245956563312045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (56842794189804655112981740272385765895298337109505539841507787189719619429192401932475547232910036959308516461721135477364358893919217005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-284982534463 : Int) * (29920214469775631263462944484497831910375604916221489840360822406980307338392693251856314979086113521558290124401661856233244 : Int) * (56842794189804655112981740272385765895298337109505539841507787189719619429192401932475547232910036959308516461721135477364358893919217005 : Int) = (-8526738551273185108417408809276859151647396955311562956171832439952288047825827507674529822251591470902215708840649157198463009596287972 : Int) * 1914040721089 * 29697797734137941109479385790790655054155438111854938873869809183618307361941633726225588400778835672242314894245956563312045 := rfl
  have hBridge22 : (q11EdgeS003G007082F04LogY * q11EdgeS003G007082F04LogH0) = N3.frac (-8526738551273185108417408809276859151647396955311562956171832439952288047825827507674529822251591470902215708840649157198463009596287972) (56842794189804655112981740272385765895298337109505539841507787189719619429192401932475547232910036959308516461721135477364358893919217005) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (56842794189804655112981740272385765895298337109505539841507787189719619429192401932475547232910036959308516461721135477364358893919217005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (56842794189804655112981740272385765895298337109505539841507787189719619429192401932475547232910036959308516461721135477364358893919217005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-8526738551273185108417408809276859151647396955311562956171832439952288047825827507674529822251591470902215708840649157198463009596287972 : Int) * (56842794189804655112981740272385765895298337109505539841507787189719619429192401932475547232910036959308516461721135477364358893919217005 : Int) = (-17053477102546370216834817618553718303294793910623125912343664879904576095651655015349059644503182941804431417681298314396926019192575944 : Int) * 1 * 56842794189804655112981740272385765895298337109505539841507787189719619429192401932475547232910036959308516461721135477364358893919217005 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G007082F04LogY * q11EdgeS003G007082F04LogH0)) = N3.frac (-17053477102546370216834817618553718303294793910623125912343664879904576095651655015349059644503182941804431417681298314396926019192575944) (56842794189804655112981740272385765895298337109505539841507787189719619429192401932475547232910036959308516461721135477364358893919217005) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1914040721089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2417764950661496035655567131463274725080363840796902031877328528124882160444046212705675855834200128299122528871367755891696394100118412745877131521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4627700569587840379633696567143213614514127839313383961491771160363100467419474405404011288823989621197188800246917960812646294350851771992404793328249731346369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (284982534463 : Int) * (286958394633949685528771709151873932078204063891223276818631636160408159060381297935422501555132719303813079261102767971560411865927553281 : Int) * (4627700569587840379633696567143213614514127839313383961491771160363100467419474405404011288823989621197188800246917960812646294350851771992404793328249731346369 : Int) = (81778130588216720526011195981433325349508110849027191369193479252585595185571498936802213797901281273537816227837370148839907678468173088363851223103 : Int) * 1914040721089 * 2417764950661496035655567131463274725080363840796902031877328528124882160444046212705675855834200128299122528871367755891696394100118412745877131521 := rfl
  have hBridge32 : ((-q11EdgeS003G007082F04LogY) * q11EdgeS003G007082F04LogP6) = N3.frac (81778130588216720526011195981433325349508110849027191369193479252585595185571498936802213797901281273537816227837370148839907678468173088363851223103) (4627700569587840379633696567143213614514127839313383961491771160363100467419474405404011288823989621197188800246917960812646294350851771992404793328249731346369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1914040721089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1914040721089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3663551881986899089345921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-284982534463 : Int) * (-284982534463 : Int) * (3663551881986899089345921 : Int) = (81215044948954982698369 : Int) * 1914040721089 * 1914040721089 := rfl
  have hBridge37 : (q11EdgeS003G007082F04LogY * q11EdgeS003G007082F04LogY) = N3.frac (81215044948954982698369) (3663551881986899089345921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G007082F04LogY ^ 2) = (q11EdgeS003G007082F04LogY * q11EdgeS003G007082F04LogY) := pow_two q11EdgeS003G007082F04LogY
  have hBridge39 : (q11EdgeS003G007082F04LogY ^ 2) = N3.frac (81215044948954982698369) (3663551881986899089345921) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3663551881986899089345921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3663551881986899089345921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3663551881986899089345921 - (81215044948954982698369 : Int) * 1) * (3663551881986899089345921 : Int) = (3582336837037944106647552 : Int) * 1 * 3663551881986899089345921 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G007082F04LogY ^ 2)) = N3.frac (3582336837037944106647552) (3663551881986899089345921) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (4627700569587840379633696567143213614514127839313383961491771160363100467419474405404011288823989621197188800246917960812646294350851771992404793328249731346369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3663551881986899089345921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4525111901028969664226615157827349959952598764069158460260967295007938364338157079186564321069331097092318205805728985120674726564206776318654934243331096444928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3582336837037944106647552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (81778130588216720526011195981433325349508110849027191369193479252585595185571498936802213797901281273537816227837370148839907678468173088363851223103 : Int) * 3663551881986899089345921 * (4525111901028969664226615157827349959952598764069158460260967295007938364338157079186564321069331097092318205805728985120674726564206776318654934243331096444928 : Int) = (81778130588216720526011195981433325349508110849027191369193479252585595185571498936802213797901281273537816227837370148839907678468173088363851223103 : Int) * 4627700569587840379633696567143213614514127839313383961491771160363100467419474405404011288823989621197188800246917960812646294350851771992404793328249731346369 * (3582336837037944106647552 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G007082F04LogY) * q11EdgeS003G007082F04LogP6) / ((1 : Rat) - (q11EdgeS003G007082F04LogY ^ 2))) = N3.frac (81778130588216720526011195981433325349508110849027191369193479252585595185571498936802213797901281273537816227837370148839907678468173088363851223103) (4525111901028969664226615157827349959952598764069158460260967295007938364338157079186564321069331097092318205805728985120674726564206776318654934243331096444928) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4525111901028969664226615157827349959952598764069158460260967295007938364338157079186564321069331097092318205805728985120674726564206776318654934243331096444928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2262555950514484832113307578913674979976299382034579230130483647503969182169078539593282160534665548546159102902864492560337363282103388159327467121665548222464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (81778130588216720526011195981433325349508110849027191369193479252585595185571498936802213797901281273537816227837370148839907678468173088363851223103 : Int) * (2262555950514484832113307578913674979976299382034579230130483647503969182169078539593282160534665548546159102902864492560337363282103388159327467121665548222464 : Int) = (81778130588216720526011195981433325349508110849027191369193479252585595185571498936802213797901281273537816227837370148839907678468173088363851223103 : Int) * 1 * 4525111901028969664226615157827349959952598764069158460260967295007938364338157079186564321069331097092318205805728985120674726564206776318654934243331096444928 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G007082F04LogY) * q11EdgeS003G007082F04LogP6) / ((1 : Rat) - (q11EdgeS003G007082F04LogY ^ 2)))) = N3.frac (81778130588216720526011195981433325349508110849027191369193479252585595185571498936802213797901281273537816227837370148839907678468173088363851223103) (2262555950514484832113307578913674979976299382034579230130483647503969182169078539593282160534665548546159102902864492560337363282103388159327467121665548222464) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (6 : Rat) = N3.frac (6) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (6 : Int)
  have hBridge61 : (q11EdgeS003G007082F04LogK : Rat) = (6 : Rat) := by simp only [q11EdgeS003G007082F04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G007082F04LogK : Rat) = N3.frac (6) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (6 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G007082F04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((407264546657 : Int) * 1099511627776 - (814529093313 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS003G007082F04LogUp - q11EdgeS003G007082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (814529093313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (814529093313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (814529093313 : Int) = (1 : Int) * 1099511627776 * (814529093313 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G007082F04LogUp - q11EdgeS003G007082F04LogDown) / q11EdgeS003G007082F04LogDown) = N3.frac (1) (814529093313) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (56842794189804655112981740272385765895298337109505539841507787189719619429192401932475547232910036959308516461721135477364358893919217005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2262555950514484832113307578913674979976299382034579230130483647503969182169078539593282160534665548546159102902864492560337363282103388159327467121665548222464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (33938339257717272481699613683705124699644490730518688451957254712559537732536178093899232408019983228192386543542967388405060449231550822389912006824983223336960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-17053477102546370216834817618553718303294793910623125912343664879904576095651655015349059644503182941804431417681298314396926019192575944 : Int) * 2262555950514484832113307578913674979976299382034579230130483647503969182169078539593282160534665548546159102902864492560337363282103388159327467121665548222464 - (81778130588216720526011195981433325349508110849027191369193479252585595185571498936802213797901281273537816227837370148839907678468173088363851223103 : Int) * 56842794189804655112981740272385765895298337109505539841507787189719619429192401932475547232910036959308516461721135477364358893919217005) * (33938339257717272481699613683705124699644490730518688451957254712559537732536178093899232408019983228192386543542967388405060449231550822389912006824983223336960 : Int) = (-10181883205232499872539525848765589635067327941721382460069729954695649714079467372295435379832555485439637098969465972578175243725730644200690679927520601961393 : Int) * 56842794189804655112981740272385765895298337109505539841507787189719619429192401932475547232910036959308516461721135477364358893919217005 * 2262555950514484832113307578913674979976299382034579230130483647503969182169078539593282160534665548546159102902864492560337363282103388159327467121665548222464 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G007082F04LogY * q11EdgeS003G007082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G007082F04LogY) * q11EdgeS003G007082F04LogP6) / ((1 : Rat) - (q11EdgeS003G007082F04LogY ^ 2))))) = N3.frac (-10181883205232499872539525848765589635067327941721382460069729954695649714079467372295435379832555485439637098969465972578175243725730644200690679927520601961393) (33938339257717272481699613683705124699644490730518688451957254712559537732536178093899232408019983228192386543542967388405060449231550822389912006824983223336960) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (6 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G007082F04LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (33938339257717272481699613683705124699644490730518688451957254712559537732536178093899232408019983228192386543542967388405060449231550822389912006824983223336960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (3236612249156691787881814354296219320263337204982632489391065093284562848332994279279635659029005358523596433977410067406183285639910776366225434000490496000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-10181883205232499872539525848765589635067327941721382460069729954695649714079467372295435379832555485439637098969465972578175243725730644200690679927520601961393 : Int) * 500000000000000000000 + (2079441541679835928251 : Int) * 33938339257717272481699613683705124699644490730518688451957254712559537732536178093899232408019983228192386543542967388405060449231550822389912006824983223336960) * (3236612249156691787881814354296219320263337204982632489391065093284562848332994279279635659029005358523596433977410067406183285639910776366225434000490496000000000000000000000 : Int) = (12489671879864626630394010983672682105312731351684155643326257874814210284240627260242984246490435303548690727993686938897936148774093343871888923518851011976686760252026414367 : Int) * 33938339257717272481699613683705124699644490730518688451957254712559537732536178093899232408019983228192386543542967388405060449231550822389912006824983223336960 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G007082F04LogY * q11EdgeS003G007082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G007082F04LogY) * q11EdgeS003G007082F04LogP6) / ((1 : Rat) - (q11EdgeS003G007082F04LogY ^ 2))))) + ((q11EdgeS003G007082F04LogK : Rat) * L2.lo)) = N3.frac (12489671879864626630394010983672682105312731351684155643326257874814210284240627260242984246490435303548690727993686938897936148774093343871888923518851011976686760252026414367) (3236612249156691787881814354296219320263337204982632489391065093284562848332994279279635659029005358523596433977410067406183285639910776366225434000490496000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (56842794189804655112981740272385765895298337109505539841507787189719619429192401932475547232910036959308516461721135477364358893919217005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2262555950514484832113307578913674979976299382034579230130483647503969182169078539593282160534665548546159102902864492560337363282103388159327467121665548222464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (33938339257717272481699613683705124699644490730518688451957254712559537732536178093899232408019983228192386543542967388405060449231550822389912006824983223336960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-17053477102546370216834817618553718303294793910623125912343664879904576095651655015349059644503182941804431417681298314396926019192575944 : Int) * 2262555950514484832113307578913674979976299382034579230130483647503969182169078539593282160534665548546159102902864492560337363282103388159327467121665548222464 + (81778130588216720526011195981433325349508110849027191369193479252585595185571498936802213797901281273537816227837370148839907678468173088363851223103 : Int) * 56842794189804655112981740272385765895298337109505539841507787189719619429192401932475547232910036959308516461721135477364358893919217005) * (33938339257717272481699613683705124699644490730518688451957254712559537732536178093899232408019983228192386543542967388405060449231550822389912006824983223336960 : Int) = (-10181883202779155954893024232985253755624328181236139134598914213619845336501899516728290411728489071502598660763331485743054139260533413846645487276605065268303 : Int) * 56842794189804655112981740272385765895298337109505539841507787189719619429192401932475547232910036959308516461721135477364358893919217005 * 2262555950514484832113307578913674979976299382034579230130483647503969182169078539593282160534665548546159102902864492560337363282103388159327467121665548222464 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G007082F04LogY * q11EdgeS003G007082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G007082F04LogY) * q11EdgeS003G007082F04LogP6) / ((1 : Rat) - (q11EdgeS003G007082F04LogY ^ 2))))) = N3.frac (-10181883202779155954893024232985253755624328181236139134598914213619845336501899516728290411728489071502598660763331485743054139260533413846645487276605065268303) (33938339257717272481699613683705124699644490730518688451957254712559537732536178093899232408019983228192386543542967388405060449231550822389912006824983223336960) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (33938339257717272481699613683705124699644490730518688451957254712559537732536178093899232408019983228192386543542967388405060449231550822389912006824983223336960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (814529093313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (33938339257717272481699613683705124699644490730518688451957254712559537732536178093899232408019983228192386543542967388405060449231550822389912006824983223336960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-10181883202779155954893024232985253755624328181236139134598914213619845336501899516728290411728489071502598660763331485743054139260533413846645487276605065268303 : Int) * 814529093313 + (1 : Int) * 33938339257717272481699613683705124699644490730518688451957254712559537732536178093899232408019983228192386543542967388405060449231550822389912006824983223336960) * (33938339257717272481699613683705124699644490730518688451957254712559537732536178093899232408019983228192386543542967388405060449231550822389912006824983223336960 : Int) = (-10181883202737489746115045385354095866000424096514437840851968598370761437739800570533867362513910780185683135873666400136249674151666807813512299811661778914383 : Int) * 33938339257717272481699613683705124699644490730518688451957254712559537732536178093899232408019983228192386543542967388405060449231550822389912006824983223336960 * 814529093313 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G007082F04LogY * q11EdgeS003G007082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G007082F04LogY) * q11EdgeS003G007082F04LogP6) / ((1 : Rat) - (q11EdgeS003G007082F04LogY ^ 2))))) + ((q11EdgeS003G007082F04LogUp - q11EdgeS003G007082F04LogDown) / q11EdgeS003G007082F04LogDown)) = N3.frac (-10181883202737489746115045385354095866000424096514437840851968598370761437739800570533867362513910780185683135873666400136249674151666807813512299811661778914383) (33938339257717272481699613683705124699644490730518688451957254712559537732536178093899232408019983228192386543542967388405060449231550822389912006824983223336960) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (6 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G007082F04LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (33938339257717272481699613683705124699644490730518688451957254712559537732536178093899232408019983228192386543542967388405060449231550822389912006824983223336960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (3236612249156691787881814354296219320263337204982632489391065093284562848332994279279635659029005358523596433977410067406183285639910776366225434000490496000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-10181883202737489746115045385354095866000424096514437840851968598370761437739800570533867362513910780185683135873666400136249674151666807813512299811661778914383 : Int) * 250000000000000000000 + (1039720770839917964127 : Int) * 33938339257717272481699613683705124699644490730518688451957254712559537732536178093899232408019983228192386543542967388405060449231550822389912006824983223336960) * (3236612249156691787881814354296219320263337204982632489391065093284562848332994279279635659029005358523596433977410067406183285639910776366225434000490496000000000000000000000 : Int) = (12489671880102569338087884436713548709541428320459826206777607924854264644349137309112777684802380434260947098303890440772009166737056604590960191868617564709283107301830138593 : Int) * 33938339257717272481699613683705124699644490730518688451957254712559537732536178093899232408019983228192386543542967388405060449231550822389912006824983223336960 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G007082F04LogY * q11EdgeS003G007082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G007082F04LogY) * q11EdgeS003G007082F04LogP6) / ((1 : Rat) - (q11EdgeS003G007082F04LogY ^ 2))))) + ((q11EdgeS003G007082F04LogUp - q11EdgeS003G007082F04LogDown) / q11EdgeS003G007082F04LogDown)) + ((q11EdgeS003G007082F04LogK : Rat) * L2.hi)) = N3.frac (12489671880102569338087884436713548709541428320459826206777607924854264644349137309112777684802380434260947098303890440772009166737056604590960191868617564709283107301830138593) (3236612249156691787881814354296219320263337204982632489391065093284562848332994279279635659029005358523596433977410067406183285639910776366225434000490496000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (3236612249156691787881814354296219320263337204982632489391065093284562848332994279279635659029005358523596433977410067406183285639910776366225434000490496000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (4242874463135 : Int) * 3236612249156691787881814354296219320263337204982632489391065093284562848332994279279635659029005358523596433977410067406183285639910776366225434000490496000000000000000000000 ≤ (12489671879864626630394010983672682105312731351684155643326257874814210284240627260242984246490435303548690727993686938897936148774093343871888923518851011976686760252026414367 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1226018905280555585265431173666435612676419997666376244132494297352186575432376801530309880795195568632964375666356426669089214997720274862757457041866167973418863208842657792 rfl
  have hInt115 : (12489671879864626630394010983672682105312731351684155643326257874814210284240627260242984246490435303548690727993686938897936148774093343871888923518851011976686760252026414367 : Int) * 1099511627776 < ((4242874463135 : Int)+1) * 3236612249156691787881814354296219320263337204982632489391065093284562848332994279279635659029005358523596433977410067406183285639910776366225434000490496000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2010593343876136202616383180629783707586917207316256245258570795932376272900617477749325778233809789890632058311053640737094070642190501503467976958624328026581136791157342207 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G007082F04LogY * q11EdgeS003G007082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G007082F04LogY) * q11EdgeS003G007082F04LogP6) / ((1 : Rat) - (q11EdgeS003G007082F04LogY ^ 2))))) + ((q11EdgeS003G007082F04LogK : Rat) * L2.lo))) = N3.frac (4242874463135) 1099511627776 := root129_rdn_cert (4242874463135 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (3236612249156691787881814354296219320263337204982632489391065093284562848332994279279635659029005358523596433977410067406183285639910776366225434000490496000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((4242874463217 : Int)-1) * 3236612249156691787881814354296219320263337204982632489391065093284562848332994279279635659029005358523596433977410067406183285639910776366225434000490496000000000000000000000 < (12489671880102569338087884436713548709541428320459826206777607924854264644349137309112777684802380434260947098303890440772009166737056604590960191868617564709283107301830138593 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 681200577508280222355605540844839781320693400394130707775445223736559683339732615130453833675853521818943630873631518306865551875677899403229007619286391454527028245108359167 rfl
  have hInt119 : (12489671880102569338087884436713548709541428320459826206777607924854264644349137309112777684802380434260947098303890440772009166737056604590960191868617564709283107301830138593 : Int) * 1099511627776 ≤ (4242874463217 : Int) * 3236612249156691787881814354296219320263337204982632489391065093284562848332994279279635659029005358523596433977410067406183285639910776366225434000490496000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2555411671648411565526208813451379538942643804588501781615619869548003164993261664149181825353151836704652803103778549099317733764232876962996426381204104545472971754891640832 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G007082F04LogY * q11EdgeS003G007082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G007082F04LogY) * q11EdgeS003G007082F04LogP6) / ((1 : Rat) - (q11EdgeS003G007082F04LogY ^ 2))))) + ((q11EdgeS003G007082F04LogUp - q11EdgeS003G007082F04LogDown) / q11EdgeS003G007082F04LogDown)) + ((q11EdgeS003G007082F04LogK : Rat) * L2.hi))) = N3.frac (4242874463217) 1099511627776 := root129_rup_cert (4242874463217 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G007082F04LogPositive.lo = N3.frac (4242874463135) (1099511627776) := rfl
  have hBridge122 : q11EdgeS003G007082F04LogPositive.hi = N3.frac (4242874463217) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (4242874463135 : Int) * 1099511627776 = (4242874463135 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G007082F04LogY * q11EdgeS003G007082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G007082F04LogY) * q11EdgeS003G007082F04LogP6) / ((1 : Rat) - (q11EdgeS003G007082F04LogY ^ 2))))) + ((q11EdgeS003G007082F04LogK : Rat) * L2.lo))) = q11EdgeS003G007082F04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (4242874463217 : Int) * 1099511627776 = (4242874463217 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G007082F04LogY * q11EdgeS003G007082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G007082F04LogY) * q11EdgeS003G007082F04LogP6) / ((1 : Rat) - (q11EdgeS003G007082F04LogY ^ 2))))) + ((q11EdgeS003G007082F04LogUp - q11EdgeS003G007082F04LogDown) / q11EdgeS003G007082F04LogDown)) + ((q11EdgeS003G007082F04LogK : Rat) * L2.hi))) = q11EdgeS003G007082F04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G007082F04LogValue : QI := ⟨((4242874463135 : Rat) / 1099511627776), ((4242874463217 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G007082F04LogValue_exact : logI q11EdgeS003G007082F04LogArgument = q11EdgeS003G007082F04LogValue := by
  refine q11LogI082_exact q11EdgeS003G007082F04LogArgument q11EdgeS003G007082F04LogK q11EdgeS003G007082F04LogPositive q11EdgeS003G007082F04LogValue q11EdgeS003G007082F04LogK_exact q11EdgeS003G007082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G007082F04LogArgument = N3.frac (1208221229877814510012979987877290915936752681) (25483537475869766202967303309095342025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25483537475869766202967303309095342025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25483537475869766202967303309095342024999999 rfl
  have hInt7 : (0 : Int) * 25483537475869766202967303309095342025000000 < (1208221229877814510012979987877290915936752681 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1208221229877814510012979987877290915936752680 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G007082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G007082F04LogPositive.lo = N3.frac (4242874463135) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G007082F04LogPositive.hi = N3.frac (4242874463217) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G007082F04LogValue.lo = N3.frac (4242874463135) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G007082F04LogValue.hi = N3.frac (4242874463217) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4242874463135 : Int) * 1099511627776 = (4242874463135 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G007082F04LogPositive.lo = q11EdgeS003G007082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4242874463217 : Int) * 1099511627776 = (4242874463217 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G007082F04LogPositive.hi = q11EdgeS003G007082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G007082F04AtanMagnitude : Rat := ((34741321829121622030541 : Rat) / 1123293124350000000000)
def q11EdgeS003G007082F04AtanReduced : Rat := ((1123293124350000000000 : Rat) / 34741321829121622030541)
def q11EdgeS003G007082F04AtanRatio : Rat := ((1123293124350000000000 : Rat) / 34741321829121622030541)
def q11EdgeS003G007082F04AtanDown : Rat := ((17775285835 : Rat) / 549755813888)
def q11EdgeS003G007082F04AtanUp : Rat := ((35550571671 : Rat) / 1099511627776)
def q11EdgeS003G007082F04AtanIndex : Nat := 0
theorem q11EdgeS003G007082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G007082F04AtanArgument = q11EdgeS003G007082F04AtanMagnitude := by
  have hBridge1 : q11EdgeS003G007082F04AtanArgument = N3.frac (34741321829121622030541) (1123293124350000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1123293124350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1123293124349999999999 rfl
  have hInt5 : (0 : Int) * 1123293124350000000000 ≤ (34741321829121622030541 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34741321829121622030541 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G007082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G007082F04AtanMagnitude = N3.frac (34741321829121622030541) (1123293124350000000000) := rfl
  have hInt8 : (1123293124350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1123293124350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (34741321829121622030541 : Int) * 1123293124350000000000 = (34741321829121622030541 : Int) * 1123293124350000000000 := rfl
  have hBridge11 : q11EdgeS003G007082F04AtanArgument = q11EdgeS003G007082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G007082F04AtanReduced_exact : q11AtanPArg082 q11EdgeS003G007082F04AtanMagnitude = q11EdgeS003G007082F04AtanReduced := by
  have hBridge1 : q11EdgeS003G007082F04AtanMagnitude = N3.frac (34741321829121622030541) (1123293124350000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1123293124350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1123293124349999999999 rfl
  have hInt5 : (1 : Int) * 1123293124350000000000 < (34741321829121622030541 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33618028704771622030540 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G007082F04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1123293124350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (34741321829121622030541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (34741321829121622030541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1123293124350000000000 * (34741321829121622030541 : Int) = (1123293124350000000000 : Int) * 1 * (34741321829121622030541 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G007082F04AtanMagnitude) = N3.frac (1123293124350000000000) (34741321829121622030541) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G007082F04AtanReduced = N3.frac (1123293124350000000000) (34741321829121622030541) := rfl
  have hInt14 : (34741321829121622030541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (34741321829121622030541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1123293124350000000000 : Int) * 34741321829121622030541 = (1123293124350000000000 : Int) * 34741321829121622030541 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G007082F04AtanMagnitude) = q11EdgeS003G007082F04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G007082F04AtanIndex_exact : atIdx q11EdgeS003G007082F04AtanReduced = q11EdgeS003G007082F04AtanIndex := by
  have hBridge1 : q11EdgeS003G007082F04AtanReduced = N3.frac (1123293124350000000000) (34741321829121622030541) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (34741321829121622030541 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34741321829121622030540 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (1123293124350000000000 : Int) * 8 < (1 : Int) * 34741321829121622030541 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25754976834321622030540 rfl
  have hBridge13 : q11EdgeS003G007082F04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS003G007082F04AtanIndex]
theorem q11EdgeS003G007082F04AtanRatio_exact : (q11EdgeS003G007082F04AtanReduced - (q11EdgeS003G007082F04AtanIndex : Rat) / 4) / (1 + q11EdgeS003G007082F04AtanReduced * ((q11EdgeS003G007082F04AtanIndex : Rat) / 4)) = q11EdgeS003G007082F04AtanRatio := by
  have hBridge1 : q11EdgeS003G007082F04AtanReduced = N3.frac (1123293124350000000000) (34741321829121622030541) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS003G007082F04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS003G007082F04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS003G007082F04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G007082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (34741321829121622030541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (34741321829121622030541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1123293124350000000000 : Int) * 1 - (0 : Int) * 34741321829121622030541) * (34741321829121622030541 : Int) = (1123293124350000000000 : Int) * 34741321829121622030541 * 1 := rfl
  have hBridge16 : (q11EdgeS003G007082F04AtanReduced - ((q11EdgeS003G007082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (1123293124350000000000) (34741321829121622030541) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (34741321829121622030541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1123293124350000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 34741321829121622030541 * 1 := rfl
  have hBridge22 : (q11EdgeS003G007082F04AtanReduced * ((q11EdgeS003G007082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G007082F04AtanReduced * ((q11EdgeS003G007082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (34741321829121622030541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (34741321829121622030541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1123293124350000000000 : Int) * 1 * (34741321829121622030541 : Int) = (1123293124350000000000 : Int) * 34741321829121622030541 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G007082F04AtanReduced - ((q11EdgeS003G007082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G007082F04AtanReduced * ((q11EdgeS003G007082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1123293124350000000000) (34741321829121622030541) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G007082F04AtanRatio = N3.frac (1123293124350000000000) (34741321829121622030541) := rfl
  have hInt35 : (34741321829121622030541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (34741321829121622030541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (1123293124350000000000 : Int) * 34741321829121622030541 = (1123293124350000000000 : Int) * 34741321829121622030541 := rfl
  have hBridge38 : ((q11EdgeS003G007082F04AtanReduced - ((q11EdgeS003G007082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G007082F04AtanReduced * ((q11EdgeS003G007082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G007082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G007082F04AtanDown_exact : rdn q11EdgeS003G007082F04AtanRatio = q11EdgeS003G007082F04AtanDown := by
  have hBridge1 : q11EdgeS003G007082F04AtanRatio = N3.frac (1123293124350000000000) (34741321829121622030541) := rfl
  have hInt2 : 0 < (34741321829121622030541 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (35550571670 : Int) * 34741321829121622030541 ≤ (1123293124350000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26933564802201250626530 rfl
  have hInt4 : (1123293124350000000000 : Int) * 1099511627776 < ((35550571670 : Int)+1) * 34741321829121622030541 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7807757026920371404010 rfl
  have hBridge5 : (rdn q11EdgeS003G007082F04AtanRatio) = N3.frac (35550571670) 1099511627776 := root129_rdn_cert (35550571670 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G007082F04AtanDown = N3.frac (17775285835) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (35550571670 : Int) * 549755813888 = (17775285835 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G007082F04AtanRatio) = q11EdgeS003G007082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G007082F04AtanUp_exact : rup q11EdgeS003G007082F04AtanRatio = q11EdgeS003G007082F04AtanUp := by
  have hBridge1 : q11EdgeS003G007082F04AtanRatio = N3.frac (1123293124350000000000) (34741321829121622030541) := rfl
  have hInt2 : 0 < (34741321829121622030541 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((35550571671 : Int)-1) * 34741321829121622030541 < (1123293124350000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26933564802201250626529 rfl
  have hInt4 : (1123293124350000000000 : Int) * 1099511627776 ≤ (35550571671 : Int) * 34741321829121622030541 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7807757026920371404011 rfl
  have hBridge5 : (rup q11EdgeS003G007082F04AtanRatio) = N3.frac (35550571671) 1099511627776 := root129_rup_cert (35550571671 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G007082F04AtanUp = N3.frac (35550571671) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (35550571671 : Int) * 1099511627776 = (35550571671 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G007082F04AtanRatio) = q11EdgeS003G007082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G007082F04AtanH0 : Rat := ((1746949179425922912304512443798209990260937241829775836323099999189009970890495712863964909250083624385414946726597151257 : Rat) / (693 * 2 ^ 390))
def q11EdgeS003G007082F04AtanH1 : Rat := ((1926186484329136429719456177653831898201625217495430738686171952870924202395242058445452962047711 : Rat) / (693 * 2 ^ 312))
def q11EdgeS003G007082F04AtanH2 : Rat := ((19117366247303077042237167998582317171021038477873292608075524445186714637 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS003G007082F04AtanH3 : Rat := ((9035694687160240665854474424697847609252465588239 : Rat) / (693 * 2 ^ 156))
def q11EdgeS003G007082F04AtanH4 : Rat := ((3321702356861586665616959 : Rat) / (99 * 2 ^ 78))
def q11EdgeS003G007082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G007082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G007082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G007082F04AtanP1 : Rat := ((315960786515951647225 : Rat) / (1 * 2 ^ 78))
def q11EdgeS003G007082F04AtanP2 : Rat := ((99831218615778772256617539974190850200625 : Rat) / (1 * 2 ^ 156))
def q11EdgeS003G007082F04AtanP3 : Rat := ((31542750352687374573606013553621710899908785838785690474515625 : Rat) / (1 * 2 ^ 234))
def q11EdgeS003G007082F04AtanP4 : Rat := ((9966272210311414085028971513441573623756744905259071203651900138366578602750390625 : Rat) / (1 * 2 ^ 312))
def q11EdgeS003G007082F04AtanP5 : Rat := ((3148951206202066262680140399548373231446830533040556597708364791009574243347236834658534208480947265625 : Rat) / (1 * 2 ^ 390))
def q11EdgeS003G007082F04AtanP6 : Rat := ((994945099811959493051606351660076033670553307262381616017120702460583285535930922807802352613793659341182087977578369140625 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS003G007082F04AtanH6_exact : hsum (-q11EdgeS003G007082F04AtanDown ^ 2) 6 0 = q11EdgeS003G007082F04AtanH6 := by
  have hBridge1 : q11EdgeS003G007082F04AtanDown = N3.frac (17775285835) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17775285835 : Int) * (17775285835 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (315960786515951647225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G007082F04AtanDown * q11EdgeS003G007082F04AtanDown) = N3.frac (315960786515951647225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082F04AtanDown ^ 2) = (q11EdgeS003G007082F04AtanDown * q11EdgeS003G007082F04AtanDown) := pow_two q11EdgeS003G007082F04AtanDown
  have hBridge8 : (q11EdgeS003G007082F04AtanDown ^ 2) = N3.frac (315960786515951647225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G007082F04AtanDown ^ 2)) = N3.frac (-315960786515951647225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (315960786515951647225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G007082F04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G007082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G007082F04AtanH5_exact : hsum (-q11EdgeS003G007082F04AtanDown ^ 2) 5 1 = q11EdgeS003G007082F04AtanH5 := by
  have hBridge1 : q11EdgeS003G007082F04AtanDown = N3.frac (17775285835) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17775285835 : Int) * (17775285835 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (315960786515951647225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G007082F04AtanDown * q11EdgeS003G007082F04AtanDown) = N3.frac (315960786515951647225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082F04AtanDown ^ 2) = (q11EdgeS003G007082F04AtanDown * q11EdgeS003G007082F04AtanDown) := pow_two q11EdgeS003G007082F04AtanDown
  have hBridge8 : (q11EdgeS003G007082F04AtanDown ^ 2) = N3.frac (315960786515951647225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G007082F04AtanDown ^ 2)) = N3.frac (-315960786515951647225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (315960786515951647225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G007082F04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G007082F04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-315960786515951647225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G007082F04AtanDown ^ 2)) * q11EdgeS003G007082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G007082F04AtanDown ^ 2)) * q11EdgeS003G007082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G007082F04AtanDown ^ 2)) * q11EdgeS003G007082F04AtanH6)) = q11EdgeS003G007082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G007082F04AtanDown ^ 2) 5 0 q11EdgeS003G007082F04AtanH6 q11EdgeS003G007082F04AtanH5 q11EdgeS003G007082F04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_9f0b0f81a51caff5 : q11EdgeS003G007082F04AtanH4 = N3.frac (3321702356861586665616959) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G007082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G007082F04AtanH4_exact : hsum (-q11EdgeS003G007082F04AtanDown ^ 2) 4 2 = q11EdgeS003G007082F04AtanH4 := by
  have hBridge1 : q11EdgeS003G007082F04AtanDown = N3.frac (17775285835) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17775285835 : Int) * (17775285835 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (315960786515951647225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G007082F04AtanDown * q11EdgeS003G007082F04AtanDown) = N3.frac (315960786515951647225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082F04AtanDown ^ 2) = (q11EdgeS003G007082F04AtanDown * q11EdgeS003G007082F04AtanDown) := pow_two q11EdgeS003G007082F04AtanDown
  have hBridge8 : (q11EdgeS003G007082F04AtanDown ^ 2) = N3.frac (315960786515951647225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G007082F04AtanDown ^ 2)) = N3.frac (-315960786515951647225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (315960786515951647225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G007082F04AtanH4 = N3.frac (3321702356861586665616959) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_9f0b0f81a51caff5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G007082F04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-315960786515951647225 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-315960786515951647225 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G007082F04AtanDown ^ 2)) * q11EdgeS003G007082F04AtanH5) = N3.frac (-315960786515951647225) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-315960786515951647225 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3321702356861586665616959 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G007082F04AtanDown ^ 2)) * q11EdgeS003G007082F04AtanH5)) = N3.frac (3321702356861586665616959) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3321702356861586665616959 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3321702356861586665616959 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G007082F04AtanDown ^ 2)) * q11EdgeS003G007082F04AtanH5)) = q11EdgeS003G007082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G007082F04AtanDown ^ 2) 4 1 q11EdgeS003G007082F04AtanH5 q11EdgeS003G007082F04AtanH4 q11EdgeS003G007082F04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_dc7a715726c5fc69 : q11EdgeS003G007082F04AtanH3 = N3.frac (9035694687160240665854474424697847609252465588239) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G007082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G007082F04AtanH3_exact : hsum (-q11EdgeS003G007082F04AtanDown ^ 2) 3 3 = q11EdgeS003G007082F04AtanH3 := by
  have hBridge1 : q11EdgeS003G007082F04AtanDown = N3.frac (17775285835) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17775285835 : Int) * (17775285835 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (315960786515951647225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G007082F04AtanDown * q11EdgeS003G007082F04AtanDown) = N3.frac (315960786515951647225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082F04AtanDown ^ 2) = (q11EdgeS003G007082F04AtanDown * q11EdgeS003G007082F04AtanDown) := pow_two q11EdgeS003G007082F04AtanDown
  have hBridge8 : (q11EdgeS003G007082F04AtanDown ^ 2) = N3.frac (315960786515951647225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G007082F04AtanDown ^ 2)) = N3.frac (-315960786515951647225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (315960786515951647225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G007082F04AtanH3 = N3.frac (9035694687160240665854474424697847609252465588239) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_dc7a715726c5fc69
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G007082F04AtanH4 = N3.frac (3321702356861586665616959) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_9f0b0f81a51caff5
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-315960786515951647225 : Int) * (3321702356861586665616959 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-1049527689245877218689353962021939266945288775 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G007082F04AtanDown ^ 2)) * q11EdgeS003G007082F04AtanH4) = N3.frac (-1049527689245877218689353962021939266945288775) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-1049527689245877218689353962021939266945288775 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9035694687160240665854474424697847609252465588239 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G007082F04AtanDown ^ 2)) * q11EdgeS003G007082F04AtanH4)) = N3.frac (9035694687160240665854474424697847609252465588239) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9035694687160240665854474424697847609252465588239 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9035694687160240665854474424697847609252465588239 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G007082F04AtanDown ^ 2)) * q11EdgeS003G007082F04AtanH4)) = q11EdgeS003G007082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G007082F04AtanDown ^ 2) 3 2 q11EdgeS003G007082F04AtanH4 q11EdgeS003G007082F04AtanH3 q11EdgeS003G007082F04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_1d58220ef259a639 : q11EdgeS003G007082F04AtanH2 = N3.frac (19117366247303077042237167998582317171021038477873292608075524445186714637) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G007082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G007082F04AtanH2_exact : hsum (-q11EdgeS003G007082F04AtanDown ^ 2) 2 4 = q11EdgeS003G007082F04AtanH2 := by
  have hBridge1 : q11EdgeS003G007082F04AtanDown = N3.frac (17775285835) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17775285835 : Int) * (17775285835 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (315960786515951647225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G007082F04AtanDown * q11EdgeS003G007082F04AtanDown) = N3.frac (315960786515951647225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082F04AtanDown ^ 2) = (q11EdgeS003G007082F04AtanDown * q11EdgeS003G007082F04AtanDown) := pow_two q11EdgeS003G007082F04AtanDown
  have hBridge8 : (q11EdgeS003G007082F04AtanDown ^ 2) = N3.frac (315960786515951647225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G007082F04AtanDown ^ 2)) = N3.frac (-315960786515951647225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (315960786515951647225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G007082F04AtanH2 = N3.frac (19117366247303077042237167998582317171021038477873292608075524445186714637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_1d58220ef259a639
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G007082F04AtanH3 = N3.frac (9035694687160240665854474424697847609252465588239) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_dc7a715726c5fc69
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-315960786515951647225 : Int) * (9035694687160240665854474424697847609252465588239 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-2854925200073155306395050329919476634687118596603784566998540636986775 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G007082F04AtanDown ^ 2)) * q11EdgeS003G007082F04AtanH3) = N3.frac (-2854925200073155306395050329919476634687118596603784566998540636986775) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-2854925200073155306395050329919476634687118596603784566998540636986775 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19117366247303077042237167998582317171021038477873292608075524445186714637 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G007082F04AtanDown ^ 2)) * q11EdgeS003G007082F04AtanH3)) = N3.frac (19117366247303077042237167998582317171021038477873292608075524445186714637) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19117366247303077042237167998582317171021038477873292608075524445186714637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19117366247303077042237167998582317171021038477873292608075524445186714637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G007082F04AtanDown ^ 2)) * q11EdgeS003G007082F04AtanH3)) = q11EdgeS003G007082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G007082F04AtanDown ^ 2) 2 3 q11EdgeS003G007082F04AtanH3 q11EdgeS003G007082F04AtanH2 q11EdgeS003G007082F04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_188fb5a789989bb8 : q11EdgeS003G007082F04AtanH1 = N3.frac (1926186484329136429719456177653831898201625217495430738686171952870924202395242058445452962047711) (((693 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G007082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G007082F04AtanH1_exact : hsum (-q11EdgeS003G007082F04AtanDown ^ 2) 1 5 = q11EdgeS003G007082F04AtanH1 := by
  have hBridge1 : q11EdgeS003G007082F04AtanDown = N3.frac (17775285835) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17775285835 : Int) * (17775285835 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (315960786515951647225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G007082F04AtanDown * q11EdgeS003G007082F04AtanDown) = N3.frac (315960786515951647225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082F04AtanDown ^ 2) = (q11EdgeS003G007082F04AtanDown * q11EdgeS003G007082F04AtanDown) := pow_two q11EdgeS003G007082F04AtanDown
  have hBridge8 : (q11EdgeS003G007082F04AtanDown ^ 2) = N3.frac (315960786515951647225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G007082F04AtanDown ^ 2)) = N3.frac (-315960786515951647225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (315960786515951647225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G007082F04AtanH1 = N3.frac (1926186484329136429719456177653831898201625217495430738686171952870924202395242058445452962047711) (((693 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_188fb5a789989bb8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G007082F04AtanH2 = N3.frac (19117366247303077042237167998582317171021038477873292608075524445186714637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_1d58220ef259a639
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-315960786515951647225 : Int) * (19117366247303077042237167998582317171021038477873292608075524445186714637 : Int) * (((693 * 2 ^ 312 : Nat) : Int) : Int) = (-1208067615122277441676690022599892709408941349830159195728872937406878289632812864329233586465 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G007082F04AtanDown ^ 2)) * q11EdgeS003G007082F04AtanH2) = N3.frac (-1208067615122277441676690022599892709408941349830159195728872937406878289632812864329233586465) (((693 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 312 : Nat) : Int) + (-1208067615122277441676690022599892709408941349830159195728872937406878289632812864329233586465 : Int) * 3) * (((693 * 2 ^ 312 : Nat) : Int) : Int) = (1926186484329136429719456177653831898201625217495430738686171952870924202395242058445452962047711 : Int) * 3 * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G007082F04AtanDown ^ 2)) * q11EdgeS003G007082F04AtanH2)) = N3.frac (1926186484329136429719456177653831898201625217495430738686171952870924202395242058445452962047711) (((693 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1926186484329136429719456177653831898201625217495430738686171952870924202395242058445452962047711 : Int) * ((693 * 2 ^ 312 : Nat) : Int) = (1926186484329136429719456177653831898201625217495430738686171952870924202395242058445452962047711 : Int) * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G007082F04AtanDown ^ 2)) * q11EdgeS003G007082F04AtanH2)) = q11EdgeS003G007082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G007082F04AtanDown ^ 2) 1 4 q11EdgeS003G007082F04AtanH2 q11EdgeS003G007082F04AtanH1 q11EdgeS003G007082F04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_443ac0da590ce46a : q11EdgeS003G007082F04AtanH0 = N3.frac (1746949179425922912304512443798209990260937241829775836323099999189009970890495712863964909250083624385414946726597151257) (((693 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G007082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G007082F04AtanH0_exact : hsum (-q11EdgeS003G007082F04AtanDown ^ 2) 0 6 = q11EdgeS003G007082F04AtanH0 := by
  have hBridge1 : q11EdgeS003G007082F04AtanDown = N3.frac (17775285835) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17775285835 : Int) * (17775285835 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (315960786515951647225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G007082F04AtanDown * q11EdgeS003G007082F04AtanDown) = N3.frac (315960786515951647225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082F04AtanDown ^ 2) = (q11EdgeS003G007082F04AtanDown * q11EdgeS003G007082F04AtanDown) := pow_two q11EdgeS003G007082F04AtanDown
  have hBridge8 : (q11EdgeS003G007082F04AtanDown ^ 2) = N3.frac (315960786515951647225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G007082F04AtanDown ^ 2)) = N3.frac (-315960786515951647225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (315960786515951647225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G007082F04AtanH0 = N3.frac (1746949179425922912304512443798209990260937241829775836323099999189009970890495712863964909250083624385414946726597151257) (((693 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_443ac0da590ce46a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G007082F04AtanH1 = N3.frac (1926186484329136429719456177653831898201625217495430738686171952870924202395242058445452962047711) (((693 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_188fb5a789989bb8
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-315960786515951647225 : Int) * (1926186484329136429719456177653831898201625217495430738686171952870924202395242058445452962047711 : Int) * (((693 * 2 ^ 390 : Nat) : Int) : Int) = (-608599396565029718487542723359569221959354293907654293742709876096281118948572173480627686572154115640617899490751975 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G007082F04AtanDown ^ 2)) * q11EdgeS003G007082F04AtanH1) = N3.frac (-608599396565029718487542723359569221959354293907654293742709876096281118948572173480627686572154115640617899490751975) (((693 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 390 : Nat) : Int) + (-608599396565029718487542723359569221959354293907654293742709876096281118948572173480627686572154115640617899490751975 : Int) * 1) * (((693 * 2 ^ 390 : Nat) : Int) : Int) = (1746949179425922912304512443798209990260937241829775836323099999189009970890495712863964909250083624385414946726597151257 : Int) * 1 * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G007082F04AtanDown ^ 2)) * q11EdgeS003G007082F04AtanH1)) = N3.frac (1746949179425922912304512443798209990260937241829775836323099999189009970890495712863964909250083624385414946726597151257) (((693 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1746949179425922912304512443798209990260937241829775836323099999189009970890495712863964909250083624385414946726597151257 : Int) * ((693 * 2 ^ 390 : Nat) : Int) = (1746949179425922912304512443798209990260937241829775836323099999189009970890495712863964909250083624385414946726597151257 : Int) * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G007082F04AtanDown ^ 2)) * q11EdgeS003G007082F04AtanH1)) = q11EdgeS003G007082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G007082F04AtanDown ^ 2) 0 5 q11EdgeS003G007082F04AtanH1 q11EdgeS003G007082F04AtanH0 q11EdgeS003G007082F04AtanH1_exact hBridge33
theorem q11EdgeS003G007082F04AtanP0_exact : (q11EdgeS003G007082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G007082F04AtanP0 := by
  have hBridge1 : q11EdgeS003G007082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G007082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_58dcfd878df0ca49 : q11EdgeS003G007082F04AtanP1 = N3.frac (315960786515951647225) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G007082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G007082F04AtanP1_exact : (q11EdgeS003G007082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G007082F04AtanP1 := by
  have hBridge1 : q11EdgeS003G007082F04AtanP1 = N3.frac (315960786515951647225) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_58dcfd878df0ca49
  have hBridge2 : q11EdgeS003G007082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G007082F04AtanDown = N3.frac (17775285835) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (17775285835 : Int) * (17775285835 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (315960786515951647225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G007082F04AtanDown * q11EdgeS003G007082F04AtanDown) = N3.frac (315960786515951647225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G007082F04AtanDown ^ 2) = (q11EdgeS003G007082F04AtanDown * q11EdgeS003G007082F04AtanDown) := pow_two q11EdgeS003G007082F04AtanDown
  have hBridge10 : (q11EdgeS003G007082F04AtanDown ^ 2) = N3.frac (315960786515951647225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (315960786515951647225 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (315960786515951647225 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G007082F04AtanP0 * (q11EdgeS003G007082F04AtanDown ^ 2)) = N3.frac (315960786515951647225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (315960786515951647225 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (315960786515951647225 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G007082F04AtanP0 * (q11EdgeS003G007082F04AtanDown ^ 2)) = q11EdgeS003G007082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G007082F04AtanDown ^ 2) 0 q11EdgeS003G007082F04AtanP0 q11EdgeS003G007082F04AtanP1 q11EdgeS003G007082F04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_ce3aeb16da319281 : q11EdgeS003G007082F04AtanP2 = N3.frac (99831218615778772256617539974190850200625) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G007082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G007082F04AtanP2_exact : (q11EdgeS003G007082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G007082F04AtanP2 := by
  have hBridge1 : q11EdgeS003G007082F04AtanP2 = N3.frac (99831218615778772256617539974190850200625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_ce3aeb16da319281
  have hBridge2 : q11EdgeS003G007082F04AtanP1 = N3.frac (315960786515951647225) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_58dcfd878df0ca49
  have hBridge3 : q11EdgeS003G007082F04AtanDown = N3.frac (17775285835) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (17775285835 : Int) * (17775285835 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (315960786515951647225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G007082F04AtanDown * q11EdgeS003G007082F04AtanDown) = N3.frac (315960786515951647225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G007082F04AtanDown ^ 2) = (q11EdgeS003G007082F04AtanDown * q11EdgeS003G007082F04AtanDown) := pow_two q11EdgeS003G007082F04AtanDown
  have hBridge10 : (q11EdgeS003G007082F04AtanDown ^ 2) = N3.frac (315960786515951647225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (315960786515951647225 : Int) * (315960786515951647225 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (99831218615778772256617539974190850200625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G007082F04AtanP1 * (q11EdgeS003G007082F04AtanDown ^ 2)) = N3.frac (99831218615778772256617539974190850200625) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (99831218615778772256617539974190850200625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (99831218615778772256617539974190850200625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G007082F04AtanP1 * (q11EdgeS003G007082F04AtanDown ^ 2)) = q11EdgeS003G007082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G007082F04AtanDown ^ 2) 1 q11EdgeS003G007082F04AtanP1 q11EdgeS003G007082F04AtanP2 q11EdgeS003G007082F04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_bd70077867527747 : q11EdgeS003G007082F04AtanP3 = N3.frac (31542750352687374573606013553621710899908785838785690474515625) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G007082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G007082F04AtanP3_exact : (q11EdgeS003G007082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G007082F04AtanP3 := by
  have hBridge1 : q11EdgeS003G007082F04AtanP3 = N3.frac (31542750352687374573606013553621710899908785838785690474515625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_bd70077867527747
  have hBridge2 : q11EdgeS003G007082F04AtanP2 = N3.frac (99831218615778772256617539974190850200625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_ce3aeb16da319281
  have hBridge3 : q11EdgeS003G007082F04AtanDown = N3.frac (17775285835) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (17775285835 : Int) * (17775285835 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (315960786515951647225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G007082F04AtanDown * q11EdgeS003G007082F04AtanDown) = N3.frac (315960786515951647225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G007082F04AtanDown ^ 2) = (q11EdgeS003G007082F04AtanDown * q11EdgeS003G007082F04AtanDown) := pow_two q11EdgeS003G007082F04AtanDown
  have hBridge10 : (q11EdgeS003G007082F04AtanDown ^ 2) = N3.frac (315960786515951647225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (99831218615778772256617539974190850200625 : Int) * (315960786515951647225 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (31542750352687374573606013553621710899908785838785690474515625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G007082F04AtanP2 * (q11EdgeS003G007082F04AtanDown ^ 2)) = N3.frac (31542750352687374573606013553621710899908785838785690474515625) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (31542750352687374573606013553621710899908785838785690474515625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (31542750352687374573606013553621710899908785838785690474515625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G007082F04AtanP2 * (q11EdgeS003G007082F04AtanDown ^ 2)) = q11EdgeS003G007082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G007082F04AtanDown ^ 2) 2 q11EdgeS003G007082F04AtanP2 q11EdgeS003G007082F04AtanP3 q11EdgeS003G007082F04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_6a48048d2f97d8ce : q11EdgeS003G007082F04AtanP4 = N3.frac (9966272210311414085028971513441573623756744905259071203651900138366578602750390625) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G007082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G007082F04AtanP4_exact : (q11EdgeS003G007082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G007082F04AtanP4 := by
  have hBridge1 : q11EdgeS003G007082F04AtanP4 = N3.frac (9966272210311414085028971513441573623756744905259071203651900138366578602750390625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_6a48048d2f97d8ce
  have hBridge2 : q11EdgeS003G007082F04AtanP3 = N3.frac (31542750352687374573606013553621710899908785838785690474515625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_bd70077867527747
  have hBridge3 : q11EdgeS003G007082F04AtanDown = N3.frac (17775285835) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (17775285835 : Int) * (17775285835 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (315960786515951647225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G007082F04AtanDown * q11EdgeS003G007082F04AtanDown) = N3.frac (315960786515951647225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G007082F04AtanDown ^ 2) = (q11EdgeS003G007082F04AtanDown * q11EdgeS003G007082F04AtanDown) := pow_two q11EdgeS003G007082F04AtanDown
  have hBridge10 : (q11EdgeS003G007082F04AtanDown ^ 2) = N3.frac (315960786515951647225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (31542750352687374573606013553621710899908785838785690474515625 : Int) * (315960786515951647225 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (9966272210311414085028971513441573623756744905259071203651900138366578602750390625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G007082F04AtanP3 * (q11EdgeS003G007082F04AtanDown ^ 2)) = N3.frac (9966272210311414085028971513441573623756744905259071203651900138366578602750390625) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9966272210311414085028971513441573623756744905259071203651900138366578602750390625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (9966272210311414085028971513441573623756744905259071203651900138366578602750390625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G007082F04AtanP3 * (q11EdgeS003G007082F04AtanDown ^ 2)) = q11EdgeS003G007082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G007082F04AtanDown ^ 2) 3 q11EdgeS003G007082F04AtanP3 q11EdgeS003G007082F04AtanP4 q11EdgeS003G007082F04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_5589f448f7d0fe21 : q11EdgeS003G007082F04AtanP5 = N3.frac (3148951206202066262680140399548373231446830533040556597708364791009574243347236834658534208480947265625) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G007082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G007082F04AtanP5_exact : (q11EdgeS003G007082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G007082F04AtanP5 := by
  have hBridge1 : q11EdgeS003G007082F04AtanP5 = N3.frac (3148951206202066262680140399548373231446830533040556597708364791009574243347236834658534208480947265625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_5589f448f7d0fe21
  have hBridge2 : q11EdgeS003G007082F04AtanP4 = N3.frac (9966272210311414085028971513441573623756744905259071203651900138366578602750390625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_6a48048d2f97d8ce
  have hBridge3 : q11EdgeS003G007082F04AtanDown = N3.frac (17775285835) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (17775285835 : Int) * (17775285835 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (315960786515951647225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G007082F04AtanDown * q11EdgeS003G007082F04AtanDown) = N3.frac (315960786515951647225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G007082F04AtanDown ^ 2) = (q11EdgeS003G007082F04AtanDown * q11EdgeS003G007082F04AtanDown) := pow_two q11EdgeS003G007082F04AtanDown
  have hBridge10 : (q11EdgeS003G007082F04AtanDown ^ 2) = N3.frac (315960786515951647225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9966272210311414085028971513441573623756744905259071203651900138366578602750390625 : Int) * (315960786515951647225 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (3148951206202066262680140399548373231446830533040556597708364791009574243347236834658534208480947265625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G007082F04AtanP4 * (q11EdgeS003G007082F04AtanDown ^ 2)) = N3.frac (3148951206202066262680140399548373231446830533040556597708364791009574243347236834658534208480947265625) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3148951206202066262680140399548373231446830533040556597708364791009574243347236834658534208480947265625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (3148951206202066262680140399548373231446830533040556597708364791009574243347236834658534208480947265625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G007082F04AtanP4 * (q11EdgeS003G007082F04AtanDown ^ 2)) = q11EdgeS003G007082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G007082F04AtanDown ^ 2) 4 q11EdgeS003G007082F04AtanP4 q11EdgeS003G007082F04AtanP5 q11EdgeS003G007082F04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_bd74c9f645166bfb : q11EdgeS003G007082F04AtanP6 = N3.frac (994945099811959493051606351660076033670553307262381616017120702460583285535930922807802352613793659341182087977578369140625) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G007082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G007082F04AtanP6_exact : (q11EdgeS003G007082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G007082F04AtanP6 := by
  have hBridge1 : q11EdgeS003G007082F04AtanP6 = N3.frac (994945099811959493051606351660076033670553307262381616017120702460583285535930922807802352613793659341182087977578369140625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_bd74c9f645166bfb
  have hBridge2 : q11EdgeS003G007082F04AtanP5 = N3.frac (3148951206202066262680140399548373231446830533040556597708364791009574243347236834658534208480947265625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_5589f448f7d0fe21
  have hBridge3 : q11EdgeS003G007082F04AtanDown = N3.frac (17775285835) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (17775285835 : Int) * (17775285835 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (315960786515951647225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G007082F04AtanDown * q11EdgeS003G007082F04AtanDown) = N3.frac (315960786515951647225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G007082F04AtanDown ^ 2) = (q11EdgeS003G007082F04AtanDown * q11EdgeS003G007082F04AtanDown) := pow_two q11EdgeS003G007082F04AtanDown
  have hBridge10 : (q11EdgeS003G007082F04AtanDown ^ 2) = N3.frac (315960786515951647225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3148951206202066262680140399548373231446830533040556597708364791009574243347236834658534208480947265625 : Int) * (315960786515951647225 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (994945099811959493051606351660076033670553307262381616017120702460583285535930922807802352613793659341182087977578369140625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G007082F04AtanP5 * (q11EdgeS003G007082F04AtanDown ^ 2)) = N3.frac (994945099811959493051606351660076033670553307262381616017120702460583285535930922807802352613793659341182087977578369140625) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (994945099811959493051606351660076033670553307262381616017120702460583285535930922807802352613793659341182087977578369140625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (994945099811959493051606351660076033670553307262381616017120702460583285535930922807802352613793659341182087977578369140625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G007082F04AtanP5 * (q11EdgeS003G007082F04AtanDown ^ 2)) = q11EdgeS003G007082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G007082F04AtanDown ^ 2) 5 q11EdgeS003G007082F04AtanP5 q11EdgeS003G007082F04AtanP6 q11EdgeS003G007082F04AtanP5_exact hBridge19
def q11EdgeS003G007082F04AtanSeries : QI := ⟨((122005631817141251218299119094283553434754129996817254693492051454874780954147761295558362712645311218739287882964653143102999498599235409689054389111251465 : Rat) / (9009 * 2 ^ 507)), ((122005631820574336287952337744939555325230838002703735069465209842317310704111063715982652850619999615184691006412848519683684739612887665026615666250456567 : Rat) / (9009 * 2 ^ 507))⟩
def q11EdgeS003G007082F04AtanShifted : QI := ⟨((122005631817141251218299119094283553434754129996817254693492051454874780954147761295558362712645311218739287882964653143102999498599235409689054389111251465 : Rat) / (9009 * 2 ^ 507)), ((122005631820574336287952337744939555325230838002703735069465209842317310704111063715982652850619999615184691006412848519683684739612887665026615666250456567 : Rat) / (9009 * 2 ^ 507))⟩
def q11EdgeS003G007082F04AtanPositive : QI := ⟨((553827843729525840548050654505596394505377193676363893866520601824366825176923042235548064209036937939205606121925119748052119676406720043105311389949318803189481682913721 : Rat) / (859165191650390625 * 2 ^ 507)), ((553827843729853245055547183444084330605280677699674286099783406278296324897551254635883209638260275566426634115220522325425145727822065522151147434856050338705377477899847 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS003G007082F04AtanValue : QI := ⟨((845785317623 : Rat) / 549755813888), ((105723164703 : Rat) / 68719476736)⟩
private theorem root158SharedFracBridge_d3ad0ee19ccec16a : q11EdgeS003G007082F04AtanSeries.lo = N3.frac (122005631817141251218299119094283553434754129996817254693492051454874780954147761295558362712645311218739287882964653143102999498599235409689054389111251465) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G007082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6f0d3ae44fe6b489 : q11EdgeS003G007082F04AtanSeries.hi = N3.frac (122005631820574336287952337744939555325230838002703735069465209842317310704111063715982652850619999615184691006412848519683684739612887665026615666250456567) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G007082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G007082F04AtanSeries_exact : atser q11EdgeS003G007082F04AtanRatio = q11EdgeS003G007082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G007082F04AtanRatio q11EdgeS003G007082F04AtanDown q11EdgeS003G007082F04AtanUp q11EdgeS003G007082F04AtanH0 q11EdgeS003G007082F04AtanP6 q11EdgeS003G007082F04AtanSeries
    q11EdgeS003G007082F04AtanDown_exact q11EdgeS003G007082F04AtanUp_exact q11EdgeS003G007082F04AtanH0_exact q11EdgeS003G007082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G007082F04AtanDown = N3.frac (17775285835) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G007082F04AtanUp = N3.frac (35550571671) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G007082F04AtanH0 = N3.frac (1746949179425922912304512443798209990260937241829775836323099999189009970890495712863964909250083624385414946726597151257) (((693 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_443ac0da590ce46a
  have hBridge7 : q11EdgeS003G007082F04AtanP6 = N3.frac (994945099811959493051606351660076033670553307262381616017120702460583285535930922807802352613793659341182087977578369140625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_bd74c9f645166bfb
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (17775285835 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17775285835 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G007082F04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (17775285835 : Int) * (1746949179425922912304512443798209990260937241829775836323099999189009970890495712863964909250083624385414946726597151257 : Int) * (((693 * 2 ^ 429 : Nat) : Int) : Int) = (31052521003514480974888347248827555638240725708520783904619277898872920423243590780999062733330071921103526883146561960489904544595 : Int) * 549755813888 * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G007082F04AtanDown * q11EdgeS003G007082F04AtanH0) = N3.frac (31052521003514480974888347248827555638240725708520783904619277898872920423243590780999062733330071921103526883146561960489904544595) (((693 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (17775285835 : Int) * (994945099811959493051606351660076033670553307262381616017120702460583285535930922807802352613793659341182087977578369140625 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (17685433539290184740433999306659378256327169259193414567553534739932855721224593315724007585895641658500129400583572582587752685546875 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G007082F04AtanDown * q11EdgeS003G007082F04AtanP6) = N3.frac (17685433539290184740433999306659378256327169259193414567553534739932855721224593315724007585895641658500129400583572582587752685546875) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (17685433539290184740433999306659378256327169259193414567553534739932855721224593315724007585895641658500129400583572582587752685546875 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (17685433539290184740433999306659378256327169259193414567553534739932855721224593315724007585895641658500129400583572582587752685546875 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G007082F04AtanDown * q11EdgeS003G007082F04AtanP6) / (13 : Rat)) = N3.frac (17685433539290184740433999306659378256327169259193414567553534739932855721224593315724007585895641658500129400583572582587752685546875) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((31052521003514480974888347248827555638240725708520783904619277898872920423243590780999062733330071921103526883146561960489904544595 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (17685433539290184740433999306659378256327169259193414567553534739932855721224593315724007585895641658500129400583572582587752685546875 : Int) * ((693 * 2 ^ 429 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (122005631817141251218299119094283553434754129996817254693492051454874780954147761295558362712645311218739287882964653143102999498599235409689054389111251465 : Int) * ((693 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G007082F04AtanDown * q11EdgeS003G007082F04AtanH0) - ((q11EdgeS003G007082F04AtanDown * q11EdgeS003G007082F04AtanP6) / (13 : Rat))) = N3.frac (122005631817141251218299119094283553434754129996817254693492051454874780954147761295558362712645311218739287882964653143102999498599235409689054389111251465) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((31052521003514480974888347248827555638240725708520783904619277898872920423243590780999062733330071921103526883146561960489904544595 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (17685433539290184740433999306659378256327169259193414567553534739932855721224593315724007585895641658500129400583572582587752685546875 : Int) * ((693 * 2 ^ 429 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (122005631817141251242811129979739749484995653035847152956761508048116853544776960445105300742262597554332762397016012481784178847808067009155679611279220215 : Int) * ((693 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G007082F04AtanDown * q11EdgeS003G007082F04AtanH0) + ((q11EdgeS003G007082F04AtanDown * q11EdgeS003G007082F04AtanP6) / (13 : Rat))) = N3.frac (122005631817141251242811129979739749484995653035847152956761508048116853544776960445105300742262597554332762397016012481784178847808067009155679611279220215) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((35550571671 : Int) * 549755813888 - (17775285835 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS003G007082F04AtanUp - q11EdgeS003G007082F04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((122005631817141251242811129979739749484995653035847152956761508048116853544776960445105300742262597554332762397016012481784178847808067009155679611279220215 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 507 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (122005631820574336287952337744939555325230838002703735069465209842317310704111063715982652850619999615184691006412848519683684739612887665026615666250456567 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G007082F04AtanDown * q11EdgeS003G007082F04AtanH0) + ((q11EdgeS003G007082F04AtanDown * q11EdgeS003G007082F04AtanP6) / (13 : Rat))) + (q11EdgeS003G007082F04AtanUp - q11EdgeS003G007082F04AtanDown)) = N3.frac (122005631820574336287952337744939555325230838002703735069465209842317310704111063715982652850619999615184691006412848519683684739612887665026615666250456567) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G007082F04AtanSeries.lo = N3.frac (122005631817141251218299119094283553434754129996817254693492051454874780954147761295558362712645311218739287882964653143102999498599235409689054389111251465) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d3ad0ee19ccec16a
  have hBridge52 : q11EdgeS003G007082F04AtanSeries.hi = N3.frac (122005631820574336287952337744939555325230838002703735069465209842317310704111063715982652850619999615184691006412848519683684739612887665026615666250456567) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6f0d3ae44fe6b489
  have hInt53 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (122005631817141251218299119094283553434754129996817254693492051454874780954147761295558362712645311218739287882964653143102999498599235409689054389111251465 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (122005631817141251218299119094283553434754129996817254693492051454874780954147761295558362712645311218739287882964653143102999498599235409689054389111251465 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G007082F04AtanDown * q11EdgeS003G007082F04AtanH0) - ((q11EdgeS003G007082F04AtanDown * q11EdgeS003G007082F04AtanP6) / (13 : Rat))) = q11EdgeS003G007082F04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (122005631820574336287952337744939555325230838002703735069465209842317310704111063715982652850619999615184691006412848519683684739612887665026615666250456567 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (122005631820574336287952337744939555325230838002703735069465209842317310704111063715982652850619999615184691006412848519683684739612887665026615666250456567 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G007082F04AtanDown * q11EdgeS003G007082F04AtanH0) + ((q11EdgeS003G007082F04AtanDown * q11EdgeS003G007082F04AtanP6) / (13 : Rat))) + (q11EdgeS003G007082F04AtanUp - q11EdgeS003G007082F04AtanDown)) = q11EdgeS003G007082F04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_1a38a4e0834562c7 : q11EdgeS003G007082F04AtanShifted.lo = N3.frac (122005631817141251218299119094283553434754129996817254693492051454874780954147761295558362712645311218739287882964653143102999498599235409689054389111251465) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G007082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5c9e167d99554e20 : q11EdgeS003G007082F04AtanShifted.hi = N3.frac (122005631820574336287952337744939555325230838002703735069465209842317310704111063715982652850619999615184691006412848519683684739612887665026615666250456567) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G007082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G007082F04AtanShifted_exact : atanS q11EdgeS003G007082F04AtanReduced = q11EdgeS003G007082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G007082F04AtanReduced q11EdgeS003G007082F04AtanRatio q11EdgeS003G007082F04AtanIndex q11EdgeS003G007082F04AtanSeries q11EdgeS003G007082F04AtanShifted
    q11EdgeS003G007082F04AtanIndex_exact q11EdgeS003G007082F04AtanRatio_exact q11EdgeS003G007082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G007082F04AtanSeries.lo = N3.frac (122005631817141251218299119094283553434754129996817254693492051454874780954147761295558362712645311218739287882964653143102999498599235409689054389111251465) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d3ad0ee19ccec16a
  have hBridge5 : q11EdgeS003G007082F04AtanSeries.hi = N3.frac (122005631820574336287952337744939555325230838002703735069465209842317310704111063715982652850619999615184691006412848519683684739612887665026615666250456567) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6f0d3ae44fe6b489
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt8 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt9 : ((0 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) + (122005631817141251218299119094283553434754129996817254693492051454874780954147761295558362712645311218739287882964653143102999498599235409689054389111251465 : Int) * 1) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (122005631817141251218299119094283553434754129996817254693492051454874780954147761295558362712645311218739287882964653143102999498599235409689054389111251465 : Int) * 1 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS003G007082F04AtanSeries.lo) = N3.frac (122005631817141251218299119094283553434754129996817254693492051454874780954147761295558362712645311218739287882964653143102999498599235409689054389111251465) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt13 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt14 : ((0 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) + (122005631820574336287952337744939555325230838002703735069465209842317310704111063715982652850619999615184691006412848519683684739612887665026615666250456567 : Int) * 1) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (122005631820574336287952337744939555325230838002703735069465209842317310704111063715982652850619999615184691006412848519683684739612887665026615666250456567 : Int) * 1 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS003G007082F04AtanSeries.hi) = N3.frac (122005631820574336287952337744939555325230838002703735069465209842317310704111063715982652850619999615184691006412848519683684739612887665026615666250456567) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS003G007082F04AtanShifted.lo = N3.frac (122005631817141251218299119094283553434754129996817254693492051454874780954147761295558362712645311218739287882964653143102999498599235409689054389111251465) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1a38a4e0834562c7
  have hBridge17 : q11EdgeS003G007082F04AtanShifted.hi = N3.frac (122005631820574336287952337744939555325230838002703735069465209842317310704111063715982652850619999615184691006412848519683684739612887665026615666250456567) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5c9e167d99554e20
  have hInt18 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt19 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt20 : (122005631817141251218299119094283553434754129996817254693492051454874780954147761295558362712645311218739287882964653143102999498599235409689054389111251465 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (122005631817141251218299119094283553434754129996817254693492051454874780954147761295558362712645311218739287882964653143102999498599235409689054389111251465 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS003G007082F04AtanSeries.lo) = q11EdgeS003G007082F04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt23 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt24 : (122005631820574336287952337744939555325230838002703735069465209842317310704111063715982652850619999615184691006412848519683684739612887665026615666250456567 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (122005631820574336287952337744939555325230838002703735069465209842317310704111063715982652850619999615184691006412848519683684739612887665026615666250456567 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS003G007082F04AtanSeries.hi) = q11EdgeS003G007082F04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS003G007082F04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_16e5b5f04723975b : q11EdgeS003G007082F04AtanPositive.lo = N3.frac (553827843729525840548050654505596394505377193676363893866520601824366825176923042235548064209036937939205606121925119748052119676406720043105311389949318803189481682913721) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G007082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5644b9e4628eb95f : q11EdgeS003G007082F04AtanPositive.hi = N3.frac (553827843729853245055547183444084330605280677699674286099783406278296324897551254635883209638260275566426634115220522325425145727822065522151147434856050338705377477899847) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G007082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G007082F04AtanPositive_exact : atanP q11EdgeS003G007082F04AtanMagnitude = q11EdgeS003G007082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G007082F04AtanMagnitude q11EdgeS003G007082F04AtanReduced q11EdgeS003G007082F04AtanShifted q11EdgeS003G007082F04AtanPositive
    q11EdgeS003G007082F04AtanReduced_exact q11EdgeS003G007082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G007082F04AtanMagnitude = N3.frac (34741321829121622030541) (1123293124350000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1123293124350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1123293124349999999999 rfl
  have hInt7 : (1 : Int) * 1123293124350000000000 < (34741321829121622030541 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33618028704771622030540 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G007082F04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G007082F04AtanShifted.lo = N3.frac (122005631817141251218299119094283553434754129996817254693492051454874780954147761295558362712645311218739287882964653143102999498599235409689054389111251465) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1a38a4e0834562c7
  have hBridge24 : q11EdgeS003G007082F04AtanShifted.hi = N3.frac (122005631820574336287952337744939555325230838002703735069465209842317310704111063715982652850619999615184691006412848519683684739612887665026615666250456567) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5c9e167d99554e20
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) - (122005631820574336287952337744939555325230838002703735069465209842317310704111063715982652850619999615184691006412848519683684739612887665026615666250456567 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (553827843729525840548050654505596394505377193676363893866520601824366825176923042235548064209036937939205606121925119748052119676406720043105311389949318803189481682913721 : Int) * 100000000000000000000 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G007082F04AtanShifted.hi) = N3.frac (553827843729525840548050654505596394505377193676363893866520601824366825176923042235548064209036937939205606121925119748052119676406720043105311389949318803189481682913721) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt42 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) - (122005631817141251218299119094283553434754129996817254693492051454874780954147761295558362712645311218739287882964653143102999498599235409689054389111251465 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (553827843729853245055547183444084330605280677699674286099783406278296324897551254635883209638260275566426634115220522325425145727822065522151147434856050338705377477899847 : Int) * 200000000000000000000 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G007082F04AtanShifted.lo) = N3.frac (553827843729853245055547183444084330605280677699674286099783406278296324897551254635883209638260275566426634115220522325425145727822065522151147434856050338705377477899847) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G007082F04AtanPositive.lo = N3.frac (553827843729525840548050654505596394505377193676363893866520601824366825176923042235548064209036937939205606121925119748052119676406720043105311389949318803189481682913721) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_16e5b5f04723975b
  have hBridge46 : q11EdgeS003G007082F04AtanPositive.hi = N3.frac (553827843729853245055547183444084330605280677699674286099783406278296324897551254635883209638260275566426634115220522325425145727822065522151147434856050338705377477899847) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5644b9e4628eb95f
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (553827843729525840548050654505596394505377193676363893866520601824366825176923042235548064209036937939205606121925119748052119676406720043105311389949318803189481682913721 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (553827843729525840548050654505596394505377193676363893866520601824366825176923042235548064209036937939205606121925119748052119676406720043105311389949318803189481682913721 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G007082F04AtanShifted.hi) = q11EdgeS003G007082F04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (553827843729853245055547183444084330605280677699674286099783406278296324897551254635883209638260275566426634115220522325425145727822065522151147434856050338705377477899847 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (553827843729853245055547183444084330605280677699674286099783406278296324897551254635883209638260275566426634115220522325425145727822065522151147434856050338705377477899847 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G007082F04AtanShifted.lo) = q11EdgeS003G007082F04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G007082F04AtanValue_exact : atanI q11EdgeS003G007082F04AtanArgument = q11EdgeS003G007082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G007082F04AtanArgument q11EdgeS003G007082F04AtanMagnitude q11EdgeS003G007082F04AtanPositive q11EdgeS003G007082F04AtanValue
    q11EdgeS003G007082F04AtanMagnitude_exact q11EdgeS003G007082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G007082F04AtanArgument = N3.frac (34741321829121622030541) (1123293124350000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1123293124350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1123293124349999999999 rfl
  have hInt7 : (0 : Int) * 1123293124350000000000 ≤ (34741321829121622030541 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34741321829121622030541 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G007082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G007082F04AtanPositive.lo = N3.frac (553827843729525840548050654505596394505377193676363893866520601824366825176923042235548064209036937939205606121925119748052119676406720043105311389949318803189481682913721) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_16e5b5f04723975b
  have hBridge10 : q11EdgeS003G007082F04AtanPositive.hi = N3.frac (553827843729853245055547183444084330605280677699674286099783406278296324897551254635883209638260275566426634115220522325425145727822065522151147434856050338705377477899847) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5644b9e4628eb95f
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1691570635246 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (553827843729525840548050654505596394505377193676363893866520601824366825176923042235548064209036937939205606121925119748052119676406720043105311389949318803189481682913721 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 236713162511383653893782028713292170663858343341173255173567676143752096070756212830344222999286636018624704233841321194486954758242068031320258430331985742201263275114496 rfl
  have hInt13 : (553827843729525840548050654505596394505377193676363893866520601824366825176923042235548064209036937939205606121925119748052119676406720043105311389949318803189481682913721 : Int) * 1099511627776 < ((1691570635246 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 123271895918015053466433132159752760516802401199866426081986180486839571065592823606952899336700553334064970293809907806026207646810196446431654473143214257798736724885503 rfl
  have hBridge14 : (rdn q11EdgeS003G007082F04AtanPositive.lo) = N3.frac (1691570635246) 1099511627776 := root129_rdn_cert (1691570635246 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1691570635248 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (553827843729853245055547183444084330605280677699674286099783406278296324897551254635883209638260275566426634115220522325425145727822065522151147434856050338705377477899847 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 236713167060693074360326865183799914446816491291947590652820856886423490535971095220085254616721422910225931970831751940514168684279492603782570241771327210190240871350271 rfl
  have hInt17 : (553827843729853245055547183444084330605280677699674286099783406278296324897551254635883209638260275566426634115220522325425145727822065522151147434856050338705377477899847 : Int) * 1099511627776 ≤ (1691570635248 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 123271891368705632999888295689245016733844253249092090602732999744168176600377941217211867719265766442463742556819477059998993720772771873969342661703872789809759128649728 rfl
  have hBridge18 : (rup q11EdgeS003G007082F04AtanPositive.hi) = N3.frac (1691570635248) 1099511627776 := root129_rup_cert (1691570635248 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G007082F04AtanValue.lo = N3.frac (845785317623) (549755813888) := rfl
  have hBridge20 : q11EdgeS003G007082F04AtanValue.hi = N3.frac (105723164703) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1691570635246 : Int) * 549755813888 = (845785317623 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G007082F04AtanPositive.lo) = q11EdgeS003G007082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1691570635248 : Int) * 68719476736 = (105723164703 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G007082F04AtanPositive.hi) = q11EdgeS003G007082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G007082F04 : EV := ⟨⟨((7409324629463 : Rat) / 1099511627776), ((7409324629747 : Rat) / 1099511627776)⟩, ⟨((4242874463135 : Rat) / 2199023255552), ((4242874463217 : Rat) / 2199023255552)⟩, ⟨((845785317623 : Rat) / 549755813888), ((105723164703 : Rat) / 68719476736)⟩⟩
theorem q11EdgeS003G007082F04AtU_exact : edge q11EdgeS003G007082F04U q11EdgeS003G007082Y = q11EdgeS003G007082F04 := by
  refine q11Edge082_exact q11EdgeS003G007082F04U q11EdgeS003G007082Y q11EdgeS003G007082F04LogArgument q11EdgeS003G007082F04AtanArgument q11EdgeS003G007082F04LogValue q11EdgeS003G007082F04AtanValue q11EdgeS003G007082F04
    q11EdgeS003G007082F04LogArgument_exact q11EdgeS003G007082F04AtanArgument_exact q11EdgeS003G007082F04LogValue_exact q11EdgeS003G007082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G007082F04U = N3.frac (34741321829121622030541) (5048122173231326045000) := rfl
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
  have hInt18 : (0 : Int) * 5048122173231326045000 ≤ (34741321829121622030541 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34741321829121622030541 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G007082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1009624434646265209 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1009624434646265208 rfl
  have hInt22 : (0 : Int) * 1009624434646265209 ≤ (224658624870000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 224658624870000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G007082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G007082F04LogValue.lo = N3.frac (4242874463135) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G007082F04LogValue.hi = N3.frac (4242874463217) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (4242874463135 : Int) * (2199023255552 : Int) = (4242874463135 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G007082F04LogValue.lo) = N3.frac (4242874463135) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (4242874463217 : Int) * (2199023255552 : Int) = (4242874463217 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G007082F04LogValue.hi) = N3.frac (4242874463217) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G007082F04AtanValue.lo = N3.frac (845785317623) (549755813888) := rfl
  have hBridge37 : q11EdgeS003G007082F04AtanValue.hi = N3.frac (105723164703) (68719476736) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((4242874463135 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (2043851207583 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G007082F04LogValue.lo) - (1 : Rat)) = N3.frac (2043851207583) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5048122173231326045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11100938055803387907065868451840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (34741321829121622030541 : Int) * (2043851207583 : Int) * (11100938055803387907065868451840000 : Int) = (71006092573479865563296919356792403 : Int) * 5048122173231326045000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G007082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G007082F04LogValue.lo) - (1 : Rat))) = N3.frac (71006092573479865563296919356792403) (11100938055803387907065868451840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1009624434646265209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4336303928048198401197604864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (224658624870000000 : Int) * (845785317623 : Int) * (4336303928048198401197604864 : Int) = (1484476299940776227218828125 : Int) * 1009624434646265209 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS003G007082Y * q11EdgeS003G007082F04AtanValue.lo) = N3.frac (1484476299940776227218828125) (4336303928048198401197604864) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11100938055803387907065868451840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4336303928048198401197604864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (382790967441496134726409256960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((71006092573479865563296919356792403 : Int) * 4336303928048198401197604864 + (1484476299940776227218828125 : Int) * 11100938055803387907065868451840000) * (382790967441496134726409256960000 : Int) = (2579529375907870782930245495061807 : Int) * 11100938055803387907065868451840000 * 4336303928048198401197604864 := rfl
  have hBridge57 : ((q11EdgeS003G007082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G007082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G007082Y * q11EdgeS003G007082F04AtanValue.lo)) = N3.frac (2579529375907870782930245495061807) (382790967441496134726409256960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((4242874463217 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (2043851207665 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G007082F04LogValue.hi) - (1 : Rat)) = N3.frac (2043851207665) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5048122173231326045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2220187611160677581413173690368000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (34741321829121622030541 : Int) * (2043851207665 : Int) * (2220187611160677581413173690368000 : Int) = (14201218515265730790656978472659353 : Int) * 5048122173231326045000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G007082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G007082F04LogValue.hi) - (1 : Rat))) = N3.frac (14201218515265730790656978472659353) (2220187611160677581413173690368000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1009624434646265209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (542037991006024800149700608 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (224658624870000000 : Int) * (105723164703 : Int) * (542037991006024800149700608 : Int) = (185559537492816421590703125 : Int) * 1009624434646265209 * 68719476736 := rfl
  have hBridge72 : (q11EdgeS003G007082Y * q11EdgeS003G007082F04AtanValue.hi) = N3.frac (185559537492816421590703125) (542037991006024800149700608) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2220187611160677581413173690368000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (542037991006024800149700608 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2220187611160677581413173690368000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((14201218515265730790656978472659353 : Int) * 542037991006024800149700608 + (185559537492816421590703125 : Int) * 2220187611160677581413173690368000) * (2220187611160677581413173690368000 : Int) = (14961270380836306853492498472659353 : Int) * 2220187611160677581413173690368000 * 542037991006024800149700608 := rfl
  have hBridge77 : ((q11EdgeS003G007082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G007082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G007082Y * q11EdgeS003G007082F04AtanValue.hi)) = N3.frac (14961270380836306853492498472659353) (2220187611160677581413173690368000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (382790967441496134726409256960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (7409324629463 : Int) * 382790967441496134726409256960000 ≤ (2579529375907870782930245495061807 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 225756787806784633053230485471232 rfl
  have hInt80 : (2579529375907870782930245495061807 : Int) * 1099511627776 < ((7409324629463 : Int)+1) * 382790967441496134726409256960000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 157034179634711501673178771488767 rfl
  have hBridge81 : (rdn ((q11EdgeS003G007082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G007082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G007082Y * q11EdgeS003G007082F04AtanValue.lo))) = N3.frac (7409324629463) 1099511627776 := root129_rdn_cert (7409324629463 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2220187611160677581413173690368000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((7409324629747 : Int)-1) * 2220187611160677581413173690368000 < (14961270380836306853492498472659353 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 439546465115821446209002094460927 rfl
  have hInt84 : (14961270380836306853492498472659353 : Int) * 1099511627776 ≤ (7409324629747 : Int) * 2220187611160677581413173690368000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1780641146044856135204171595907072 rfl
  have hBridge85 : (rup ((q11EdgeS003G007082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G007082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G007082Y * q11EdgeS003G007082F04AtanValue.hi))) = N3.frac (7409324629747) 1099511627776 := root129_rup_cert (7409324629747 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G007082F04.g.lo = N3.frac (7409324629463) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (7409324629463 : Int) * 1099511627776 = (7409324629463 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G007082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G007082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G007082Y * q11EdgeS003G007082F04AtanValue.lo))) = q11EdgeS003G007082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G007082F04.g.hi = N3.frac (7409324629747) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7409324629747 : Int) * 1099511627776 = (7409324629747 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G007082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G007082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G007082Y * q11EdgeS003G007082F04AtanValue.hi))) = q11EdgeS003G007082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G007082F04.l.lo = N3.frac (4242874463135) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (4242874463135 : Int) * 2199023255552 = (4242874463135 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G007082F04LogValue.lo) = q11EdgeS003G007082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G007082F04.l.hi = N3.frac (4242874463217) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (4242874463217 : Int) * 2199023255552 = (4242874463217 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G007082F04LogValue.hi) = q11EdgeS003G007082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G007082F04.a.lo = N3.frac (845785317623) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (845785317623 : Int) * 549755813888 = (845785317623 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS003G007082F04AtanValue.lo = q11EdgeS003G007082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G007082F04.a.hi = N3.frac (105723164703) (68719476736) := rfl
  have hInt112 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (105723164703 : Int) * 68719476736 = (105723164703 : Int) * 68719476736 := rfl
  have hBridge115 : q11EdgeS003G007082F04AtanValue.hi = q11EdgeS003G007082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G007082F04_exact : edge (q11EdgeS003G007082X + frequencyEdge 4) q11EdgeS003G007082Y = q11EdgeS003G007082F04 := by
  rw [q11EdgeS003G007082F04U_exact]
  exact q11EdgeS003G007082F04AtU_exact

end Li2Lean.P0.Q11Data
end
