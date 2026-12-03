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
def q11EdgeS003G007082F01U : Rat := ((19596955309427643895541 : Rat) / 5048122173231326045000)
def q11EdgeS003G007082F01LogArgument : Rat := ((385302444842916306662272662055731481719682681 : Rat) / 25483537475869766202967303309095342025000000)
def q11EdgeS003G007082F01AtanArgument : Rat := ((19596955309427643895541 : Rat) / 1123293124350000000000)
theorem q11EdgeS003G007082F01U_exact : q11EdgeS003G007082X + frequencyEdge 1 = q11EdgeS003G007082F01U := by
  have hBridge1 : q11EdgeS003G007082X = N3.frac (12024772049580654828041) (5048122173231326045000) := rfl
  have hBridge2 : frequencyEdge 1 = N3.frac (3) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5048122173231326045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5048122173231326045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12024772049580654828041 : Int) * 2 + (3 : Int) * 5048122173231326045000) * (5048122173231326045000 : Int) = (19596955309427643895541 : Int) * 5048122173231326045000 * 2 := rfl
  have hBridge7 : (q11EdgeS003G007082X + frequencyEdge 1) = N3.frac (19596955309427643895541) (5048122173231326045000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G007082F01U = N3.frac (19596955309427643895541) (5048122173231326045000) := rfl
  have hInt9 : (5048122173231326045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5048122173231326045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (19596955309427643895541 : Int) * 5048122173231326045000 = (19596955309427643895541 : Int) * 5048122173231326045000 := rfl
  have hBridge12 : (q11EdgeS003G007082X + frequencyEdge 1) = q11EdgeS003G007082F01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G007082F01LogArgument_exact : q11EdgeS003G007082F01U ^ 2 + q11EdgeS003G007082Y ^ 2 = q11EdgeS003G007082F01LogArgument := by
  have hBridge1 : q11EdgeS003G007082F01U = N3.frac (19596955309427643895541) (5048122173231326045000) := rfl
  have hInt2 : (5048122173231326045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5048122173231326045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25483537475869766202967303309095342025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (19596955309427643895541 : Int) * (19596955309427643895541 : Int) * (25483537475869766202967303309095342025000000 : Int) = (384040657399704322099350162055731481719682681 : Int) * 5048122173231326045000 * 5048122173231326045000 := rfl
  have hBridge6 : (q11EdgeS003G007082F01U * q11EdgeS003G007082F01U) = N3.frac (384040657399704322099350162055731481719682681) (25483537475869766202967303309095342025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082F01U ^ 2) = (q11EdgeS003G007082F01U * q11EdgeS003G007082F01U) := pow_two q11EdgeS003G007082F01U
  have hBridge8 : (q11EdgeS003G007082F01U ^ 2) = N3.frac (384040657399704322099350162055731481719682681) (25483537475869766202967303309095342025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((384040657399704322099350162055731481719682681 : Int) * 1019341499034790648118692132363813681 + (50471497728479382516900000000000000 : Int) * 25483537475869766202967303309095342025000000) * (25483537475869766202967303309095342025000000 : Int) = (385302444842916306662272662055731481719682681 : Int) * 25483537475869766202967303309095342025000000 * 1019341499034790648118692132363813681 := rfl
  have hBridge21 : ((q11EdgeS003G007082F01U ^ 2) + (q11EdgeS003G007082Y ^ 2)) = N3.frac (385302444842916306662272662055731481719682681) (25483537475869766202967303309095342025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G007082F01LogArgument = N3.frac (385302444842916306662272662055731481719682681) (25483537475869766202967303309095342025000000) := rfl
  have hInt23 : (25483537475869766202967303309095342025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25483537475869766202967303309095342025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (385302444842916306662272662055731481719682681 : Int) * 25483537475869766202967303309095342025000000 = (385302444842916306662272662055731481719682681 : Int) * 25483537475869766202967303309095342025000000 := rfl
  have hBridge26 : ((q11EdgeS003G007082F01U ^ 2) + (q11EdgeS003G007082Y ^ 2)) = q11EdgeS003G007082F01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G007082F01AtanArgument_exact : q11EdgeS003G007082F01U / q11EdgeS003G007082Y = q11EdgeS003G007082F01AtanArgument := by
  have hBridge1 : q11EdgeS003G007082F01U = N3.frac (19596955309427643895541) (5048122173231326045000) := rfl
  have hBridge2 : q11EdgeS003G007082Y = N3.frac (224658624870000000) (1009624434646265209) := rfl
  have hInt3 : (5048122173231326045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1009624434646265209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1123293124350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (224658624870000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (19596955309427643895541 : Int) * 1009624434646265209 * (1123293124350000000000 : Int) = (19596955309427643895541 : Int) * 5048122173231326045000 * (224658624870000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G007082F01U / q11EdgeS003G007082Y) = N3.frac (19596955309427643895541) (1123293124350000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G007082F01AtanArgument = N3.frac (19596955309427643895541) (1123293124350000000000) := rfl
  have hInt10 : (1123293124350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1123293124350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (19596955309427643895541 : Int) * 1123293124350000000000 = (19596955309427643895541 : Int) * 1123293124350000000000 := rfl
  have hBridge13 : (q11EdgeS003G007082F01U / q11EdgeS003G007082Y) = q11EdgeS003G007082F01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G007082F01LogK : Int := 4
def q11EdgeS003G007082F01LogDown : Rat := ((519507592299 : Rat) / 549755813888)
def q11EdgeS003G007082F01LogUp : Rat := ((1039015184599 : Rat) / 1099511627776)
def q11EdgeS003G007082F01LogY : Rat := ((-30248221589 : Rat) / 1069263406187)
theorem q11EdgeS003G007082F01LogK_exact : logRed q11EdgeS003G007082F01LogArgument = q11EdgeS003G007082F01LogK := by
  have hBridge1 : q11EdgeS003G007082F01LogArgument = N3.frac (385302444842916306662272662055731481719682681) (25483537475869766202967303309095342025000000) := rfl
  have hInt2 : (25483537475869766202967303309095342025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-11882252519589028067776417265522194040572279 : Int) * 385302444842916306662272662055731481719682681 + (179655628672969250111800899161118743762405501 : Int) * 25483537475869766202967303309095342025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G007082F01LogArgument.num = (385302444842916306662272662055731481719682681 : Int) ∧ q11EdgeS003G007082F01LogArgument.den = (25483537475869766202967303309095342025000000 : Nat) := N3.canonical hInt2 (-11882252519589028067776417265522194040572279) (179655628672969250111800899161118743762405501) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 148 ≤ 385302444842916306662272662055731481719682681 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (385302444842916306662272662055731481719682681 : Nat) < 2 ^ (148 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 385302444842916306662272662055731481719682681 = 148 := N3.log2 hInt5 hInt6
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
  have hInt21 : (385302444842916306662272662055731481719682681 : Int) * 1 * (407736599613916259247476852945525472400000000 : Int) = (385302444842916306662272662055731481719682681 : Int) * 25483537475869766202967303309095342025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS003G007082F01LogArgument / pow2z (4 : Int)) = N3.frac (385302444842916306662272662055731481719682681) (407736599613916259247476852945525472400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (407736599613916259247476852945525472400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 407736599613916259247476852945525472399999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (385302444842916306662272662055731481719682681 : Int) * 3 ≤ (4 : Int) * 407736599613916259247476852945525472400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 475039063926916117003089425614907444440951957 rfl
  have hBridge42 : (q11EdgeS003G007082F01LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (407736599613916259247476852945525472400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 407736599613916259247476852945525472399999999 rfl
  have hInt45 : (2 : Int) * 407736599613916259247476852945525472400000000 ≤ (385302444842916306662272662055731481719682681 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 340434135300916401491864280276143500359048043 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G007082F01LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (148 : Int) - 144 = 4 := rfl
  have he : (Nat.log2 q11EdgeS003G007082F01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G007082F01LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 385302444842916306662272662055731481719682681 : Int) - (Nat.log2 25483537475869766202967303309095342025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G007082F01LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeS003G007082F01LogDown_exact : rdn (q11EdgeS003G007082F01LogArgument / pow2z q11EdgeS003G007082F01LogK) = q11EdgeS003G007082F01LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G007082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS003G007082F01LogK]
  have hBridge8 : pow2z q11EdgeS003G007082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G007082F01LogArgument = N3.frac (385302444842916306662272662055731481719682681) (25483537475869766202967303309095342025000000) := rfl
  have hInt10 : (25483537475869766202967303309095342025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (407736599613916259247476852945525472400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (385302444842916306662272662055731481719682681 : Int) * 1 * (407736599613916259247476852945525472400000000 : Int) = (385302444842916306662272662055731481719682681 : Int) * 25483537475869766202967303309095342025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS003G007082F01LogArgument / pow2z q11EdgeS003G007082F01LogK) = N3.frac (385302444842916306662272662055731481719682681) (407736599613916259247476852945525472400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (407736599613916259247476852945525472400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1039015184598 : Int) * 407736599613916259247476852945525472400000000 ≤ (385302444842916306662272662055731481719682681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 93347329438621215514823152179538229305747456 rfl
  have hInt18 : (385302444842916306662272662055731481719682681 : Int) * 1099511627776 < ((1039015184598 : Int)+1) * 407736599613916259247476852945525472400000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 314389270175295043732653700765987243094252543 rfl
  have hBridge19 : (rdn (q11EdgeS003G007082F01LogArgument / pow2z q11EdgeS003G007082F01LogK)) = N3.frac (1039015184598) 1099511627776 := root129_rdn_cert (1039015184598 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G007082F01LogDown = N3.frac (519507592299) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1039015184598 : Int) * 549755813888 = (519507592299 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G007082F01LogArgument / pow2z q11EdgeS003G007082F01LogK)) = q11EdgeS003G007082F01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G007082F01LogUp_exact : rup (q11EdgeS003G007082F01LogArgument / pow2z q11EdgeS003G007082F01LogK) = q11EdgeS003G007082F01LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G007082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS003G007082F01LogK]
  have hBridge8 : pow2z q11EdgeS003G007082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G007082F01LogArgument = N3.frac (385302444842916306662272662055731481719682681) (25483537475869766202967303309095342025000000) := rfl
  have hInt10 : (25483537475869766202967303309095342025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (407736599613916259247476852945525472400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (385302444842916306662272662055731481719682681 : Int) * 1 * (407736599613916259247476852945525472400000000 : Int) = (385302444842916306662272662055731481719682681 : Int) * 25483537475869766202967303309095342025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS003G007082F01LogArgument / pow2z q11EdgeS003G007082F01LogK) = N3.frac (385302444842916306662272662055731481719682681) (407736599613916259247476852945525472400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (407736599613916259247476852945525472400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1039015184599 : Int)-1) * 407736599613916259247476852945525472400000000 < (385302444842916306662272662055731481719682681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 93347329438621215514823152179538229305747455 rfl
  have hInt18 : (385302444842916306662272662055731481719682681 : Int) * 1099511627776 ≤ (1039015184599 : Int) * 407736599613916259247476852945525472400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 314389270175295043732653700765987243094252544 rfl
  have hBridge19 : (rup (q11EdgeS003G007082F01LogArgument / pow2z q11EdgeS003G007082F01LogK)) = N3.frac (1039015184599) 1099511627776 := root129_rup_cert (1039015184599 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G007082F01LogUp = N3.frac (1039015184599) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1039015184599 : Int) * 1099511627776 = (1039015184599 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G007082F01LogArgument / pow2z q11EdgeS003G007082F01LogK)) = q11EdgeS003G007082F01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G007082F01LogY_exact : logCoordinate q11EdgeS003G007082F01LogDown = q11EdgeS003G007082F01LogY := by
  have hBridge1 : q11EdgeS003G007082F01LogDown = N3.frac (519507592299) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((519507592299 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-30248221589 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS003G007082F01LogDown - (1 : Rat)) = N3.frac (-30248221589) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((519507592299 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1069263406187 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS003G007082F01LogDown + (1 : Rat)) = N3.frac (1069263406187) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1069263406187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1069263406187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-30248221589 : Int) * 549755813888 * (1069263406187 : Int) = (-30248221589 : Int) * 549755813888 * (1069263406187 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G007082F01LogDown - (1 : Rat)) / (q11EdgeS003G007082F01LogDown + (1 : Rat))) = N3.frac (-30248221589) (1069263406187) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G007082F01LogDown = ((q11EdgeS003G007082F01LogDown - (1 : Rat)) / (q11EdgeS003G007082F01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G007082F01LogDown = N3.frac (-30248221589) (1069263406187) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G007082F01LogY = N3.frac (-30248221589) (1069263406187) := rfl
  have hInt23 : (1069263406187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1069263406187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-30248221589 : Int) * 1069263406187 = (-30248221589 : Int) * 1069263406187 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G007082F01LogDown = q11EdgeS003G007082F01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G007082F01LogH0 : Rat := ((6771208220434510885868041539322813690238983040343724999878016698663595524732922236526574464472146705147312811653809237992332 : Rat) / 6769401595889760713331166687442876207123866471619736402606710296870730503284350737327115853839388394496770776388265239666785)
def q11EdgeS003G007082F01LogH1 : Rat := ((1974550359140426190074848119372009788975061836482685444701819565074579671265469361646020929255759107 : Rat) / 5920806545986870486806703426490974791180755515789718900225632415381964922080977531161582904284460265)
def q11EdgeS003G007082F01LogH2 : Rat := ((1036310243453380634856723296598310717201535871060431343677926562453278537312 : Rat) / 5178589223645147065469565512138814390295334198660222269479351916670360779185)
def q11EdgeS003G007082F01LogH3 : Rat := ((129492441284615571323527268502063678294653619832895 : Rat) / 905882877238432103852736376848420682234263312551973)
def q11EdgeS003G007082F01LogH4 : Rat := ((12584801144100554059832948 : Rat) / 113189098949251909638017931)
def q11EdgeS003G007082F01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G007082F01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G007082F01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G007082F01LogP1 : Rat := ((914954909297245684921 : Rat) / 1143324231810625349878969)
def q11EdgeS003G007082F01LogP2 : Rat := ((837142486047131078283427451582154406776241 : Rat) / 1307190299045356571216069807862078906542948502961)
def q11EdgeS003G007082F01LogP3 : Rat := ((765947627390123577083433403421874653084855619260051199634761961 : Rat) / 1494542344486333929428446035249297082336315786049126196097937061088127209)
def q11EdgeS003G007082F01LogP4 : Rat := ((700807541945171052086319477376417313385085878768235966776513981312379073138242090081 : Rat) / 1708746477918288740781155390040685365420131461988374862979980495059730136242706358199591025767521)
def q11EdgeS003G007082F01LogP5 : Rat := ((641207300975269680754367503573767660781051660615848924133401844872326994348635348000995080613037425368601 : Rat) / 1953651254225039166906541612537626611002558866268322194114490706167598990846854469647075282493329983981752027817681165849)
def q11EdgeS003G007082F01LogP6 : Rat := ((586675767904559585359811198123410745418999474640456627016667042957486059485298998338671196169976292668096537478205225132565521 : Rat) / 2233656819462707637945961326511294900132649076614682957754293982959222738609342091234862716151333400596828277652592837019113488694951902966129681)
theorem q11EdgeS003G007082F01LogH6_exact : hsum (q11EdgeS003G007082F01LogY ^ 2) 6 0 = q11EdgeS003G007082F01LogH6 := by
  have hBridge1 : q11EdgeS003G007082F01LogY = N3.frac (-30248221589) (1069263406187) := rfl
  have hInt2 : (1069263406187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1069263406187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1143324231810625349878969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-30248221589 : Int) * (-30248221589 : Int) * (1143324231810625349878969 : Int) = (914954909297245684921 : Int) * 1069263406187 * 1069263406187 := rfl
  have hBridge6 : (q11EdgeS003G007082F01LogY * q11EdgeS003G007082F01LogY) = N3.frac (914954909297245684921) (1143324231810625349878969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082F01LogY ^ 2) = (q11EdgeS003G007082F01LogY * q11EdgeS003G007082F01LogY) := pow_two q11EdgeS003G007082F01LogY
  have hBridge8 : (q11EdgeS003G007082F01LogY ^ 2) = N3.frac (914954909297245684921) (1143324231810625349878969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G007082F01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G007082F01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G007082F01LogH5_exact : hsum (q11EdgeS003G007082F01LogY ^ 2) 5 1 = q11EdgeS003G007082F01LogH5 := by
  have hBridge1 : q11EdgeS003G007082F01LogY = N3.frac (-30248221589) (1069263406187) := rfl
  have hInt2 : (1069263406187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1069263406187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1143324231810625349878969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-30248221589 : Int) * (-30248221589 : Int) * (1143324231810625349878969 : Int) = (914954909297245684921 : Int) * 1069263406187 * 1069263406187 := rfl
  have hBridge6 : (q11EdgeS003G007082F01LogY * q11EdgeS003G007082F01LogY) = N3.frac (914954909297245684921) (1143324231810625349878969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082F01LogY ^ 2) = (q11EdgeS003G007082F01LogY * q11EdgeS003G007082F01LogY) := pow_two q11EdgeS003G007082F01LogY
  have hBridge8 : (q11EdgeS003G007082F01LogY ^ 2) = N3.frac (914954909297245684921) (1143324231810625349878969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G007082F01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G007082F01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1143324231810625349878969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (914954909297245684921 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1143324231810625349878969 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G007082F01LogY ^ 2) * q11EdgeS003G007082F01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G007082F01LogY ^ 2) * q11EdgeS003G007082F01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G007082F01LogY ^ 2) * q11EdgeS003G007082F01LogH6)) = q11EdgeS003G007082F01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G007082F01LogY ^ 2) 5 0 q11EdgeS003G007082F01LogH6 q11EdgeS003G007082F01LogH5 q11EdgeS003G007082F01LogH6_exact hBridge32
theorem q11EdgeS003G007082F01LogH4_exact : hsum (q11EdgeS003G007082F01LogY ^ 2) 4 2 = q11EdgeS003G007082F01LogH4 := by
  have hBridge1 : q11EdgeS003G007082F01LogY = N3.frac (-30248221589) (1069263406187) := rfl
  have hInt2 : (1069263406187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1069263406187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1143324231810625349878969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-30248221589 : Int) * (-30248221589 : Int) * (1143324231810625349878969 : Int) = (914954909297245684921 : Int) * 1069263406187 * 1069263406187 := rfl
  have hBridge6 : (q11EdgeS003G007082F01LogY * q11EdgeS003G007082F01LogY) = N3.frac (914954909297245684921) (1143324231810625349878969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082F01LogY ^ 2) = (q11EdgeS003G007082F01LogY * q11EdgeS003G007082F01LogY) := pow_two q11EdgeS003G007082F01LogY
  have hBridge8 : (q11EdgeS003G007082F01LogY ^ 2) = N3.frac (914954909297245684921) (1143324231810625349878969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G007082F01LogH4 = N3.frac (12584801144100554059832948) (113189098949251909638017931) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G007082F01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1143324231810625349878969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12576566549916878848668659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (914954909297245684921 : Int) * (1 : Int) * (12576566549916878848668659 : Int) = (914954909297245684921 : Int) * 1143324231810625349878969 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G007082F01LogY ^ 2) * q11EdgeS003G007082F01LogH5) = N3.frac (914954909297245684921) (12576566549916878848668659) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12576566549916878848668659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (113189098949251909638017931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 12576566549916878848668659 + (914954909297245684921 : Int) * 9) * (113189098949251909638017931 : Int) = (12584801144100554059832948 : Int) * 9 * 12576566549916878848668659 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G007082F01LogY ^ 2) * q11EdgeS003G007082F01LogH5)) = N3.frac (12584801144100554059832948) (113189098949251909638017931) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (113189098949251909638017931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (113189098949251909638017931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12584801144100554059832948 : Int) * 113189098949251909638017931 = (12584801144100554059832948 : Int) * 113189098949251909638017931 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G007082F01LogY ^ 2) * q11EdgeS003G007082F01LogH5)) = q11EdgeS003G007082F01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G007082F01LogY ^ 2) 4 1 q11EdgeS003G007082F01LogH5 q11EdgeS003G007082F01LogH4 q11EdgeS003G007082F01LogH5_exact hBridge32
theorem q11EdgeS003G007082F01LogH3_exact : hsum (q11EdgeS003G007082F01LogY ^ 2) 3 3 = q11EdgeS003G007082F01LogH3 := by
  have hBridge1 : q11EdgeS003G007082F01LogY = N3.frac (-30248221589) (1069263406187) := rfl
  have hInt2 : (1069263406187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1069263406187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1143324231810625349878969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-30248221589 : Int) * (-30248221589 : Int) * (1143324231810625349878969 : Int) = (914954909297245684921 : Int) * 1069263406187 * 1069263406187 := rfl
  have hBridge6 : (q11EdgeS003G007082F01LogY * q11EdgeS003G007082F01LogY) = N3.frac (914954909297245684921) (1143324231810625349878969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082F01LogY ^ 2) = (q11EdgeS003G007082F01LogY * q11EdgeS003G007082F01LogY) := pow_two q11EdgeS003G007082F01LogY
  have hBridge8 : (q11EdgeS003G007082F01LogY ^ 2) = N3.frac (914954909297245684921) (1143324231810625349878969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G007082F01LogH3 = N3.frac (129492441284615571323527268502063678294653619832895) (905882877238432103852736376848420682234263312551973) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G007082F01LogH4 = N3.frac (12584801144100554059832948) (113189098949251909638017931) := rfl
  have hInt19 : (1143324231810625349878969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (113189098949251909638017931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (129411839605490300550390910978345811747751901793139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (914954909297245684921 : Int) * (12584801144100554059832948 : Int) * (129411839605490300550390910978345811747751901793139 : Int) = (11514525589324396162336789102552363843102577108 : Int) * 1143324231810625349878969 * 113189098949251909638017931 := rfl
  have hBridge23 : ((q11EdgeS003G007082F01LogY ^ 2) * q11EdgeS003G007082F01LogH4) = N3.frac (11514525589324396162336789102552363843102577108) (129411839605490300550390910978345811747751901793139) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (129411839605490300550390910978345811747751901793139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (905882877238432103852736376848420682234263312551973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 129411839605490300550390910978345811747751901793139 + (11514525589324396162336789102552363843102577108 : Int) * 7) * (905882877238432103852736376848420682234263312551973 : Int) = (129492441284615571323527268502063678294653619832895 : Int) * 7 * 129411839605490300550390910978345811747751901793139 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G007082F01LogY ^ 2) * q11EdgeS003G007082F01LogH4)) = N3.frac (129492441284615571323527268502063678294653619832895) (905882877238432103852736376848420682234263312551973) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (905882877238432103852736376848420682234263312551973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (905882877238432103852736376848420682234263312551973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (129492441284615571323527268502063678294653619832895 : Int) * 905882877238432103852736376848420682234263312551973 = (129492441284615571323527268502063678294653619832895 : Int) * 905882877238432103852736376848420682234263312551973 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G007082F01LogY ^ 2) * q11EdgeS003G007082F01LogH4)) = q11EdgeS003G007082F01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G007082F01LogY ^ 2) 3 2 q11EdgeS003G007082F01LogH4 q11EdgeS003G007082F01LogH3 q11EdgeS003G007082F01LogH4_exact hBridge32
theorem q11EdgeS003G007082F01LogH2_exact : hsum (q11EdgeS003G007082F01LogY ^ 2) 2 4 = q11EdgeS003G007082F01LogH2 := by
  have hBridge1 : q11EdgeS003G007082F01LogY = N3.frac (-30248221589) (1069263406187) := rfl
  have hInt2 : (1069263406187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1069263406187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1143324231810625349878969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-30248221589 : Int) * (-30248221589 : Int) * (1143324231810625349878969 : Int) = (914954909297245684921 : Int) * 1069263406187 * 1069263406187 := rfl
  have hBridge6 : (q11EdgeS003G007082F01LogY * q11EdgeS003G007082F01LogY) = N3.frac (914954909297245684921) (1143324231810625349878969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082F01LogY ^ 2) = (q11EdgeS003G007082F01LogY * q11EdgeS003G007082F01LogY) := pow_two q11EdgeS003G007082F01LogY
  have hBridge8 : (q11EdgeS003G007082F01LogY ^ 2) = N3.frac (914954909297245684921) (1143324231810625349878969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G007082F01LogH2 = N3.frac (1036310243453380634856723296598310717201535871060431343677926562453278537312) (5178589223645147065469565512138814390295334198660222269479351916670360779185) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G007082F01LogH3 = N3.frac (129492441284615571323527268502063678294653619832895) (905882877238432103852736376848420682234263312551973) := rfl
  have hInt19 : (1143324231810625349878969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (905882877238432103852736376848420682234263312551973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1035717844729029413093913102427762878059066839732044453895870383334072155837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (914954909297245684921 : Int) * (129492441284615571323527268502063678294653619832895 : Int) * (1035717844729029413093913102427762878059066839732044453895870383334072155837 : Int) = (118479744870244352562038834109567828493806265677377956411235823841276295 : Int) * 1143324231810625349878969 * 905882877238432103852736376848420682234263312551973 := rfl
  have hBridge23 : ((q11EdgeS003G007082F01LogY ^ 2) * q11EdgeS003G007082F01LogH3) = N3.frac (118479744870244352562038834109567828493806265677377956411235823841276295) (1035717844729029413093913102427762878059066839732044453895870383334072155837) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1035717844729029413093913102427762878059066839732044453895870383334072155837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5178589223645147065469565512138814390295334198660222269479351916670360779185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1035717844729029413093913102427762878059066839732044453895870383334072155837 + (118479744870244352562038834109567828493806265677377956411235823841276295 : Int) * 5) * (5178589223645147065469565512138814390295334198660222269479351916670360779185 : Int) = (1036310243453380634856723296598310717201535871060431343677926562453278537312 : Int) * 5 * 1035717844729029413093913102427762878059066839732044453895870383334072155837 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G007082F01LogY ^ 2) * q11EdgeS003G007082F01LogH3)) = N3.frac (1036310243453380634856723296598310717201535871060431343677926562453278537312) (5178589223645147065469565512138814390295334198660222269479351916670360779185) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5178589223645147065469565512138814390295334198660222269479351916670360779185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5178589223645147065469565512138814390295334198660222269479351916670360779185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1036310243453380634856723296598310717201535871060431343677926562453278537312 : Int) * 5178589223645147065469565512138814390295334198660222269479351916670360779185 = (1036310243453380634856723296598310717201535871060431343677926562453278537312 : Int) * 5178589223645147065469565512138814390295334198660222269479351916670360779185 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G007082F01LogY ^ 2) * q11EdgeS003G007082F01LogH3)) = q11EdgeS003G007082F01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G007082F01LogY ^ 2) 2 3 q11EdgeS003G007082F01LogH3 q11EdgeS003G007082F01LogH2 q11EdgeS003G007082F01LogH3_exact hBridge32
theorem q11EdgeS003G007082F01LogH1_exact : hsum (q11EdgeS003G007082F01LogY ^ 2) 1 5 = q11EdgeS003G007082F01LogH1 := by
  have hBridge1 : q11EdgeS003G007082F01LogY = N3.frac (-30248221589) (1069263406187) := rfl
  have hInt2 : (1069263406187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1069263406187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1143324231810625349878969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-30248221589 : Int) * (-30248221589 : Int) * (1143324231810625349878969 : Int) = (914954909297245684921 : Int) * 1069263406187 * 1069263406187 := rfl
  have hBridge6 : (q11EdgeS003G007082F01LogY * q11EdgeS003G007082F01LogY) = N3.frac (914954909297245684921) (1143324231810625349878969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082F01LogY ^ 2) = (q11EdgeS003G007082F01LogY * q11EdgeS003G007082F01LogY) := pow_two q11EdgeS003G007082F01LogY
  have hBridge8 : (q11EdgeS003G007082F01LogY ^ 2) = N3.frac (914954909297245684921) (1143324231810625349878969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G007082F01LogH1 = N3.frac (1974550359140426190074848119372009788975061836482685444701819565074579671265469361646020929255759107) (5920806545986870486806703426490974791180755515789718900225632415381964922080977531161582904284460265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G007082F01LogH2 = N3.frac (1036310243453380634856723296598310717201535871060431343677926562453278537312) (5178589223645147065469565512138814390295334198660222269479351916670360779185) := rfl
  have hInt19 : (1143324231810625349878969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5178589223645147065469565512138814390295334198660222269479351916670360779185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5920806545986870486806703426490974791180755515789718900225632415381964922080977531161582904284460265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (914954909297245684921 : Int) * (1036310243453380634856723296598310717201535871060431343677926562453278537312 : Int) * (5920806545986870486806703426490974791180755515789718900225632415381964922080977531161582904284460265 : Int) = (948177144802694472613643875018191914809997886112477959942093280591363905143517925493294494272352 : Int) * 1143324231810625349878969 * 5178589223645147065469565512138814390295334198660222269479351916670360779185 := rfl
  have hBridge23 : ((q11EdgeS003G007082F01LogY ^ 2) * q11EdgeS003G007082F01LogH2) = N3.frac (948177144802694472613643875018191914809997886112477959942093280591363905143517925493294494272352) (5920806545986870486806703426490974791180755515789718900225632415381964922080977531161582904284460265) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5920806545986870486806703426490974791180755515789718900225632415381964922080977531161582904284460265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5920806545986870486806703426490974791180755515789718900225632415381964922080977531161582904284460265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5920806545986870486806703426490974791180755515789718900225632415381964922080977531161582904284460265 + (948177144802694472613643875018191914809997886112477959942093280591363905143517925493294494272352 : Int) * 3) * (5920806545986870486806703426490974791180755515789718900225632415381964922080977531161582904284460265 : Int) = (1974550359140426190074848119372009788975061836482685444701819565074579671265469361646020929255759107 : Int) * 3 * 5920806545986870486806703426490974791180755515789718900225632415381964922080977531161582904284460265 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G007082F01LogY ^ 2) * q11EdgeS003G007082F01LogH2)) = N3.frac (1974550359140426190074848119372009788975061836482685444701819565074579671265469361646020929255759107) (5920806545986870486806703426490974791180755515789718900225632415381964922080977531161582904284460265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5920806545986870486806703426490974791180755515789718900225632415381964922080977531161582904284460265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5920806545986870486806703426490974791180755515789718900225632415381964922080977531161582904284460265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1974550359140426190074848119372009788975061836482685444701819565074579671265469361646020929255759107 : Int) * 5920806545986870486806703426490974791180755515789718900225632415381964922080977531161582904284460265 = (1974550359140426190074848119372009788975061836482685444701819565074579671265469361646020929255759107 : Int) * 5920806545986870486806703426490974791180755515789718900225632415381964922080977531161582904284460265 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G007082F01LogY ^ 2) * q11EdgeS003G007082F01LogH2)) = q11EdgeS003G007082F01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G007082F01LogY ^ 2) 1 4 q11EdgeS003G007082F01LogH2 q11EdgeS003G007082F01LogH1 q11EdgeS003G007082F01LogH2_exact hBridge32
theorem q11EdgeS003G007082F01LogH0_exact : hsum (q11EdgeS003G007082F01LogY ^ 2) 0 6 = q11EdgeS003G007082F01LogH0 := by
  have hBridge1 : q11EdgeS003G007082F01LogY = N3.frac (-30248221589) (1069263406187) := rfl
  have hInt2 : (1069263406187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1069263406187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1143324231810625349878969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-30248221589 : Int) * (-30248221589 : Int) * (1143324231810625349878969 : Int) = (914954909297245684921 : Int) * 1069263406187 * 1069263406187 := rfl
  have hBridge6 : (q11EdgeS003G007082F01LogY * q11EdgeS003G007082F01LogY) = N3.frac (914954909297245684921) (1143324231810625349878969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082F01LogY ^ 2) = (q11EdgeS003G007082F01LogY * q11EdgeS003G007082F01LogY) := pow_two q11EdgeS003G007082F01LogY
  have hBridge8 : (q11EdgeS003G007082F01LogY ^ 2) = N3.frac (914954909297245684921) (1143324231810625349878969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G007082F01LogH0 = N3.frac (6771208220434510885868041539322813690238983040343724999878016698663595524732922236526574464472146705147312811653809237992332) (6769401595889760713331166687442876207123866471619736402606710296870730503284350737327115853839388394496770776388265239666785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G007082F01LogH1 = N3.frac (1974550359140426190074848119372009788975061836482685444701819565074579671265469361646020929255759107) (5920806545986870486806703426490974791180755515789718900225632415381964922080977531161582904284460265) := rfl
  have hInt19 : (1143324231810625349878969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5920806545986870486806703426490974791180755515789718900225632415381964922080977531161582904284460265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6769401595889760713331166687442876207123866471619736402606710296870730503284350737327115853839388394496770776388265239666785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (914954909297245684921 : Int) * (1974550359140426190074848119372009788975061836482685444701819565074579671265469361646020929255759107 : Int) * (6769401595889760713331166687442876207123866471619736402606710296870730503284350737327115853839388394496770776388265239666785 : Int) = (1806624544750172536874851879937483115116568723988597271306401792865021448571499199458610632758310650542035265543998325547 : Int) * 1143324231810625349878969 * 5920806545986870486806703426490974791180755515789718900225632415381964922080977531161582904284460265 := rfl
  have hBridge23 : ((q11EdgeS003G007082F01LogY ^ 2) * q11EdgeS003G007082F01LogH1) = N3.frac (1806624544750172536874851879937483115116568723988597271306401792865021448571499199458610632758310650542035265543998325547) (6769401595889760713331166687442876207123866471619736402606710296870730503284350737327115853839388394496770776388265239666785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6769401595889760713331166687442876207123866471619736402606710296870730503284350737327115853839388394496770776388265239666785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6769401595889760713331166687442876207123866471619736402606710296870730503284350737327115853839388394496770776388265239666785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6769401595889760713331166687442876207123866471619736402606710296870730503284350737327115853839388394496770776388265239666785 + (1806624544750172536874851879937483115116568723988597271306401792865021448571499199458610632758310650542035265543998325547 : Int) * 1) * (6769401595889760713331166687442876207123866471619736402606710296870730503284350737327115853839388394496770776388265239666785 : Int) = (6771208220434510885868041539322813690238983040343724999878016698663595524732922236526574464472146705147312811653809237992332 : Int) * 1 * 6769401595889760713331166687442876207123866471619736402606710296870730503284350737327115853839388394496770776388265239666785 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G007082F01LogY ^ 2) * q11EdgeS003G007082F01LogH1)) = N3.frac (6771208220434510885868041539322813690238983040343724999878016698663595524732922236526574464472146705147312811653809237992332) (6769401595889760713331166687442876207123866471619736402606710296870730503284350737327115853839388394496770776388265239666785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6769401595889760713331166687442876207123866471619736402606710296870730503284350737327115853839388394496770776388265239666785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6769401595889760713331166687442876207123866471619736402606710296870730503284350737327115853839388394496770776388265239666785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6771208220434510885868041539322813690238983040343724999878016698663595524732922236526574464472146705147312811653809237992332 : Int) * 6769401595889760713331166687442876207123866471619736402606710296870730503284350737327115853839388394496770776388265239666785 = (6771208220434510885868041539322813690238983040343724999878016698663595524732922236526574464472146705147312811653809237992332 : Int) * 6769401595889760713331166687442876207123866471619736402606710296870730503284350737327115853839388394496770776388265239666785 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G007082F01LogY ^ 2) * q11EdgeS003G007082F01LogH1)) = q11EdgeS003G007082F01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G007082F01LogY ^ 2) 0 5 q11EdgeS003G007082F01LogH1 q11EdgeS003G007082F01LogH0 q11EdgeS003G007082F01LogH1_exact hBridge32
theorem q11EdgeS003G007082F01LogP0_exact : (q11EdgeS003G007082F01LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G007082F01LogP0 := by
  have hBridge1 : q11EdgeS003G007082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G007082F01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G007082F01LogP1_exact : (q11EdgeS003G007082F01LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G007082F01LogP1 := by
  have hBridge1 : q11EdgeS003G007082F01LogP1 = N3.frac (914954909297245684921) (1143324231810625349878969) := rfl
  have hBridge2 : q11EdgeS003G007082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G007082F01LogY = N3.frac (-30248221589) (1069263406187) := rfl
  have hInt4 : (1069263406187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1069263406187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1143324231810625349878969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-30248221589 : Int) * (-30248221589 : Int) * (1143324231810625349878969 : Int) = (914954909297245684921 : Int) * 1069263406187 * 1069263406187 := rfl
  have hBridge8 : (q11EdgeS003G007082F01LogY * q11EdgeS003G007082F01LogY) = N3.frac (914954909297245684921) (1143324231810625349878969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G007082F01LogY ^ 2) = (q11EdgeS003G007082F01LogY * q11EdgeS003G007082F01LogY) := pow_two q11EdgeS003G007082F01LogY
  have hBridge10 : (q11EdgeS003G007082F01LogY ^ 2) = N3.frac (914954909297245684921) (1143324231810625349878969) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1143324231810625349878969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1143324231810625349878969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (914954909297245684921 : Int) * (1143324231810625349878969 : Int) = (914954909297245684921 : Int) * 1 * 1143324231810625349878969 := rfl
  have hBridge15 : (q11EdgeS003G007082F01LogP0 * (q11EdgeS003G007082F01LogY ^ 2)) = N3.frac (914954909297245684921) (1143324231810625349878969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1143324231810625349878969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1143324231810625349878969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (914954909297245684921 : Int) * 1143324231810625349878969 = (914954909297245684921 : Int) * 1143324231810625349878969 := rfl
  have hBridge19 : (q11EdgeS003G007082F01LogP0 * (q11EdgeS003G007082F01LogY ^ 2)) = q11EdgeS003G007082F01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G007082F01LogY ^ 2) 0 q11EdgeS003G007082F01LogP0 q11EdgeS003G007082F01LogP1 q11EdgeS003G007082F01LogP0_exact hBridge19
theorem q11EdgeS003G007082F01LogP2_exact : (q11EdgeS003G007082F01LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G007082F01LogP2 := by
  have hBridge1 : q11EdgeS003G007082F01LogP2 = N3.frac (837142486047131078283427451582154406776241) (1307190299045356571216069807862078906542948502961) := rfl
  have hBridge2 : q11EdgeS003G007082F01LogP1 = N3.frac (914954909297245684921) (1143324231810625349878969) := rfl
  have hBridge3 : q11EdgeS003G007082F01LogY = N3.frac (-30248221589) (1069263406187) := rfl
  have hInt4 : (1069263406187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1069263406187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1143324231810625349878969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-30248221589 : Int) * (-30248221589 : Int) * (1143324231810625349878969 : Int) = (914954909297245684921 : Int) * 1069263406187 * 1069263406187 := rfl
  have hBridge8 : (q11EdgeS003G007082F01LogY * q11EdgeS003G007082F01LogY) = N3.frac (914954909297245684921) (1143324231810625349878969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G007082F01LogY ^ 2) = (q11EdgeS003G007082F01LogY * q11EdgeS003G007082F01LogY) := pow_two q11EdgeS003G007082F01LogY
  have hBridge10 : (q11EdgeS003G007082F01LogY ^ 2) = N3.frac (914954909297245684921) (1143324231810625349878969) := hBridge9.trans hBridge8
  have hInt11 : (1143324231810625349878969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1143324231810625349878969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1307190299045356571216069807862078906542948502961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (914954909297245684921 : Int) * (914954909297245684921 : Int) * (1307190299045356571216069807862078906542948502961 : Int) = (837142486047131078283427451582154406776241 : Int) * 1143324231810625349878969 * 1143324231810625349878969 := rfl
  have hBridge15 : (q11EdgeS003G007082F01LogP1 * (q11EdgeS003G007082F01LogY ^ 2)) = N3.frac (837142486047131078283427451582154406776241) (1307190299045356571216069807862078906542948502961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1307190299045356571216069807862078906542948502961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1307190299045356571216069807862078906542948502961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (837142486047131078283427451582154406776241 : Int) * 1307190299045356571216069807862078906542948502961 = (837142486047131078283427451582154406776241 : Int) * 1307190299045356571216069807862078906542948502961 := rfl
  have hBridge19 : (q11EdgeS003G007082F01LogP1 * (q11EdgeS003G007082F01LogY ^ 2)) = q11EdgeS003G007082F01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G007082F01LogY ^ 2) 1 q11EdgeS003G007082F01LogP1 q11EdgeS003G007082F01LogP2 q11EdgeS003G007082F01LogP1_exact hBridge19
theorem q11EdgeS003G007082F01LogP3_exact : (q11EdgeS003G007082F01LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G007082F01LogP3 := by
  have hBridge1 : q11EdgeS003G007082F01LogP3 = N3.frac (765947627390123577083433403421874653084855619260051199634761961) (1494542344486333929428446035249297082336315786049126196097937061088127209) := rfl
  have hBridge2 : q11EdgeS003G007082F01LogP2 = N3.frac (837142486047131078283427451582154406776241) (1307190299045356571216069807862078906542948502961) := rfl
  have hBridge3 : q11EdgeS003G007082F01LogY = N3.frac (-30248221589) (1069263406187) := rfl
  have hInt4 : (1069263406187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1069263406187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1143324231810625349878969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-30248221589 : Int) * (-30248221589 : Int) * (1143324231810625349878969 : Int) = (914954909297245684921 : Int) * 1069263406187 * 1069263406187 := rfl
  have hBridge8 : (q11EdgeS003G007082F01LogY * q11EdgeS003G007082F01LogY) = N3.frac (914954909297245684921) (1143324231810625349878969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G007082F01LogY ^ 2) = (q11EdgeS003G007082F01LogY * q11EdgeS003G007082F01LogY) := pow_two q11EdgeS003G007082F01LogY
  have hBridge10 : (q11EdgeS003G007082F01LogY ^ 2) = N3.frac (914954909297245684921) (1143324231810625349878969) := hBridge9.trans hBridge8
  have hInt11 : (1307190299045356571216069807862078906542948502961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1143324231810625349878969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1494542344486333929428446035249297082336315786049126196097937061088127209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (837142486047131078283427451582154406776241 : Int) * (914954909297245684921 : Int) * (1494542344486333929428446035249297082336315786049126196097937061088127209 : Int) = (765947627390123577083433403421874653084855619260051199634761961 : Int) * 1307190299045356571216069807862078906542948502961 * 1143324231810625349878969 := rfl
  have hBridge15 : (q11EdgeS003G007082F01LogP2 * (q11EdgeS003G007082F01LogY ^ 2)) = N3.frac (765947627390123577083433403421874653084855619260051199634761961) (1494542344486333929428446035249297082336315786049126196097937061088127209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1494542344486333929428446035249297082336315786049126196097937061088127209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1494542344486333929428446035249297082336315786049126196097937061088127209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (765947627390123577083433403421874653084855619260051199634761961 : Int) * 1494542344486333929428446035249297082336315786049126196097937061088127209 = (765947627390123577083433403421874653084855619260051199634761961 : Int) * 1494542344486333929428446035249297082336315786049126196097937061088127209 := rfl
  have hBridge19 : (q11EdgeS003G007082F01LogP2 * (q11EdgeS003G007082F01LogY ^ 2)) = q11EdgeS003G007082F01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G007082F01LogY ^ 2) 2 q11EdgeS003G007082F01LogP2 q11EdgeS003G007082F01LogP3 q11EdgeS003G007082F01LogP2_exact hBridge19
theorem q11EdgeS003G007082F01LogP4_exact : (q11EdgeS003G007082F01LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G007082F01LogP4 := by
  have hBridge1 : q11EdgeS003G007082F01LogP4 = N3.frac (700807541945171052086319477376417313385085878768235966776513981312379073138242090081) (1708746477918288740781155390040685365420131461988374862979980495059730136242706358199591025767521) := rfl
  have hBridge2 : q11EdgeS003G007082F01LogP3 = N3.frac (765947627390123577083433403421874653084855619260051199634761961) (1494542344486333929428446035249297082336315786049126196097937061088127209) := rfl
  have hBridge3 : q11EdgeS003G007082F01LogY = N3.frac (-30248221589) (1069263406187) := rfl
  have hInt4 : (1069263406187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1069263406187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1143324231810625349878969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-30248221589 : Int) * (-30248221589 : Int) * (1143324231810625349878969 : Int) = (914954909297245684921 : Int) * 1069263406187 * 1069263406187 := rfl
  have hBridge8 : (q11EdgeS003G007082F01LogY * q11EdgeS003G007082F01LogY) = N3.frac (914954909297245684921) (1143324231810625349878969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G007082F01LogY ^ 2) = (q11EdgeS003G007082F01LogY * q11EdgeS003G007082F01LogY) := pow_two q11EdgeS003G007082F01LogY
  have hBridge10 : (q11EdgeS003G007082F01LogY ^ 2) = N3.frac (914954909297245684921) (1143324231810625349878969) := hBridge9.trans hBridge8
  have hInt11 : (1494542344486333929428446035249297082336315786049126196097937061088127209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1143324231810625349878969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1708746477918288740781155390040685365420131461988374862979980495059730136242706358199591025767521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (765947627390123577083433403421874653084855619260051199634761961 : Int) * (914954909297245684921 : Int) * (1708746477918288740781155390040685365420131461988374862979980495059730136242706358199591025767521 : Int) = (700807541945171052086319477376417313385085878768235966776513981312379073138242090081 : Int) * 1494542344486333929428446035249297082336315786049126196097937061088127209 * 1143324231810625349878969 := rfl
  have hBridge15 : (q11EdgeS003G007082F01LogP3 * (q11EdgeS003G007082F01LogY ^ 2)) = N3.frac (700807541945171052086319477376417313385085878768235966776513981312379073138242090081) (1708746477918288740781155390040685365420131461988374862979980495059730136242706358199591025767521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1708746477918288740781155390040685365420131461988374862979980495059730136242706358199591025767521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1708746477918288740781155390040685365420131461988374862979980495059730136242706358199591025767521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (700807541945171052086319477376417313385085878768235966776513981312379073138242090081 : Int) * 1708746477918288740781155390040685365420131461988374862979980495059730136242706358199591025767521 = (700807541945171052086319477376417313385085878768235966776513981312379073138242090081 : Int) * 1708746477918288740781155390040685365420131461988374862979980495059730136242706358199591025767521 := rfl
  have hBridge19 : (q11EdgeS003G007082F01LogP3 * (q11EdgeS003G007082F01LogY ^ 2)) = q11EdgeS003G007082F01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G007082F01LogY ^ 2) 3 q11EdgeS003G007082F01LogP3 q11EdgeS003G007082F01LogP4 q11EdgeS003G007082F01LogP3_exact hBridge19
theorem q11EdgeS003G007082F01LogP5_exact : (q11EdgeS003G007082F01LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G007082F01LogP5 := by
  have hBridge1 : q11EdgeS003G007082F01LogP5 = N3.frac (641207300975269680754367503573767660781051660615848924133401844872326994348635348000995080613037425368601) (1953651254225039166906541612537626611002558866268322194114490706167598990846854469647075282493329983981752027817681165849) := rfl
  have hBridge2 : q11EdgeS003G007082F01LogP4 = N3.frac (700807541945171052086319477376417313385085878768235966776513981312379073138242090081) (1708746477918288740781155390040685365420131461988374862979980495059730136242706358199591025767521) := rfl
  have hBridge3 : q11EdgeS003G007082F01LogY = N3.frac (-30248221589) (1069263406187) := rfl
  have hInt4 : (1069263406187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1069263406187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1143324231810625349878969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-30248221589 : Int) * (-30248221589 : Int) * (1143324231810625349878969 : Int) = (914954909297245684921 : Int) * 1069263406187 * 1069263406187 := rfl
  have hBridge8 : (q11EdgeS003G007082F01LogY * q11EdgeS003G007082F01LogY) = N3.frac (914954909297245684921) (1143324231810625349878969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G007082F01LogY ^ 2) = (q11EdgeS003G007082F01LogY * q11EdgeS003G007082F01LogY) := pow_two q11EdgeS003G007082F01LogY
  have hBridge10 : (q11EdgeS003G007082F01LogY ^ 2) = N3.frac (914954909297245684921) (1143324231810625349878969) := hBridge9.trans hBridge8
  have hInt11 : (1708746477918288740781155390040685365420131461988374862979980495059730136242706358199591025767521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1143324231810625349878969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1953651254225039166906541612537626611002558866268322194114490706167598990846854469647075282493329983981752027817681165849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (700807541945171052086319477376417313385085878768235966776513981312379073138242090081 : Int) * (914954909297245684921 : Int) * (1953651254225039166906541612537626611002558866268322194114490706167598990846854469647075282493329983981752027817681165849 : Int) = (641207300975269680754367503573767660781051660615848924133401844872326994348635348000995080613037425368601 : Int) * 1708746477918288740781155390040685365420131461988374862979980495059730136242706358199591025767521 * 1143324231810625349878969 := rfl
  have hBridge15 : (q11EdgeS003G007082F01LogP4 * (q11EdgeS003G007082F01LogY ^ 2)) = N3.frac (641207300975269680754367503573767660781051660615848924133401844872326994348635348000995080613037425368601) (1953651254225039166906541612537626611002558866268322194114490706167598990846854469647075282493329983981752027817681165849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1953651254225039166906541612537626611002558866268322194114490706167598990846854469647075282493329983981752027817681165849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1953651254225039166906541612537626611002558866268322194114490706167598990846854469647075282493329983981752027817681165849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (641207300975269680754367503573767660781051660615848924133401844872326994348635348000995080613037425368601 : Int) * 1953651254225039166906541612537626611002558866268322194114490706167598990846854469647075282493329983981752027817681165849 = (641207300975269680754367503573767660781051660615848924133401844872326994348635348000995080613037425368601 : Int) * 1953651254225039166906541612537626611002558866268322194114490706167598990846854469647075282493329983981752027817681165849 := rfl
  have hBridge19 : (q11EdgeS003G007082F01LogP4 * (q11EdgeS003G007082F01LogY ^ 2)) = q11EdgeS003G007082F01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G007082F01LogY ^ 2) 4 q11EdgeS003G007082F01LogP4 q11EdgeS003G007082F01LogP5 q11EdgeS003G007082F01LogP4_exact hBridge19
theorem q11EdgeS003G007082F01LogP6_exact : (q11EdgeS003G007082F01LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G007082F01LogP6 := by
  have hBridge1 : q11EdgeS003G007082F01LogP6 = N3.frac (586675767904559585359811198123410745418999474640456627016667042957486059485298998338671196169976292668096537478205225132565521) (2233656819462707637945961326511294900132649076614682957754293982959222738609342091234862716151333400596828277652592837019113488694951902966129681) := rfl
  have hBridge2 : q11EdgeS003G007082F01LogP5 = N3.frac (641207300975269680754367503573767660781051660615848924133401844872326994348635348000995080613037425368601) (1953651254225039166906541612537626611002558866268322194114490706167598990846854469647075282493329983981752027817681165849) := rfl
  have hBridge3 : q11EdgeS003G007082F01LogY = N3.frac (-30248221589) (1069263406187) := rfl
  have hInt4 : (1069263406187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1069263406187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1143324231810625349878969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-30248221589 : Int) * (-30248221589 : Int) * (1143324231810625349878969 : Int) = (914954909297245684921 : Int) * 1069263406187 * 1069263406187 := rfl
  have hBridge8 : (q11EdgeS003G007082F01LogY * q11EdgeS003G007082F01LogY) = N3.frac (914954909297245684921) (1143324231810625349878969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G007082F01LogY ^ 2) = (q11EdgeS003G007082F01LogY * q11EdgeS003G007082F01LogY) := pow_two q11EdgeS003G007082F01LogY
  have hBridge10 : (q11EdgeS003G007082F01LogY ^ 2) = N3.frac (914954909297245684921) (1143324231810625349878969) := hBridge9.trans hBridge8
  have hInt11 : (1953651254225039166906541612537626611002558866268322194114490706167598990846854469647075282493329983981752027817681165849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1143324231810625349878969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2233656819462707637945961326511294900132649076614682957754293982959222738609342091234862716151333400596828277652592837019113488694951902966129681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (641207300975269680754367503573767660781051660615848924133401844872326994348635348000995080613037425368601 : Int) * (914954909297245684921 : Int) * (2233656819462707637945961326511294900132649076614682957754293982959222738609342091234862716151333400596828277652592837019113488694951902966129681 : Int) = (586675767904559585359811198123410745418999474640456627016667042957486059485298998338671196169976292668096537478205225132565521 : Int) * 1953651254225039166906541612537626611002558866268322194114490706167598990846854469647075282493329983981752027817681165849 * 1143324231810625349878969 := rfl
  have hBridge15 : (q11EdgeS003G007082F01LogP5 * (q11EdgeS003G007082F01LogY ^ 2)) = N3.frac (586675767904559585359811198123410745418999474640456627016667042957486059485298998338671196169976292668096537478205225132565521) (2233656819462707637945961326511294900132649076614682957754293982959222738609342091234862716151333400596828277652592837019113488694951902966129681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2233656819462707637945961326511294900132649076614682957754293982959222738609342091234862716151333400596828277652592837019113488694951902966129681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2233656819462707637945961326511294900132649076614682957754293982959222738609342091234862716151333400596828277652592837019113488694951902966129681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (586675767904559585359811198123410745418999474640456627016667042957486059485298998338671196169976292668096537478205225132565521 : Int) * 2233656819462707637945961326511294900132649076614682957754293982959222738609342091234862716151333400596828277652592837019113488694951902966129681 = (586675767904559585359811198123410745418999474640456627016667042957486059485298998338671196169976292668096537478205225132565521 : Int) * 2233656819462707637945961326511294900132649076614682957754293982959222738609342091234862716151333400596828277652592837019113488694951902966129681 := rfl
  have hBridge19 : (q11EdgeS003G007082F01LogP5 * (q11EdgeS003G007082F01LogY ^ 2)) = q11EdgeS003G007082F01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G007082F01LogY ^ 2) 5 q11EdgeS003G007082F01LogP5 q11EdgeS003G007082F01LogP6 q11EdgeS003G007082F01LogP5_exact hBridge19
def q11EdgeS003G007082F01LogPositive : QI := ⟨((1493134559835 : Rat) / 549755813888), ((373283639959 : Rat) / 137438953472)⟩
theorem q11EdgeS003G007082F01LogPositive_exact : logPos q11EdgeS003G007082F01LogArgument q11EdgeS003G007082F01LogK = q11EdgeS003G007082F01LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G007082F01LogArgument q11EdgeS003G007082F01LogK q11EdgeS003G007082F01LogDown q11EdgeS003G007082F01LogUp q11EdgeS003G007082F01LogY q11EdgeS003G007082F01LogH0 q11EdgeS003G007082F01LogP6 q11EdgeS003G007082F01LogPositive
    q11EdgeS003G007082F01LogDown_exact q11EdgeS003G007082F01LogUp_exact q11EdgeS003G007082F01LogY_exact q11EdgeS003G007082F01LogH0_exact q11EdgeS003G007082F01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G007082F01LogDown = N3.frac (519507592299) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G007082F01LogUp = N3.frac (1039015184599) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G007082F01LogY = N3.frac (-30248221589) (1069263406187) := rfl
  have hBridge7 : q11EdgeS003G007082F01LogH0 = N3.frac (6771208220434510885868041539322813690238983040343724999878016698663595524732922236526574464472146705147312811653809237992332) (6769401595889760713331166687442876207123866471619736402606710296870730503284350737327115853839388394496770776388265239666785) := rfl
  have hBridge8 : q11EdgeS003G007082F01LogP6 = N3.frac (586675767904559585359811198123410745418999474640456627016667042957486059485298998338671196169976292668096537478205225132565521) (2233656819462707637945961326511294900132649076614682957754293982959222738609342091234862716151333400596828277652592837019113488694951902966129681) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (519507592299 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 519507592298 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G007082F01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1069263406187 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1069263406186 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-30248221589 : Int) * 1 < (0 : Int) * 1069263406187 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30248221588 rfl
  have hBridge16 : q11EdgeS003G007082F01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G007082F01LogY) = N3.frac (30248221589) (1069263406187) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-30248221589) (1069263406187))
  have hInt18 : (1069263406187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6769401595889760713331166687442876207123866471619736402606710296870730503284350737327115853839388394496770776388265239666785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7238273408268799239292858151561835414217444778065484712866329037774723265164745660007176821913073276324454406133077003782118433987398795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-30248221589 : Int) * (6771208220434510885868041539322813690238983040343724999878016698663595524732922236526574464472146705147312811653809237992332 : Int) * (7238273408268799239292858151561835414217444778065484712866329037774723265164745660007176821913073276324454406133077003782118433987398795 : Int) = (-204817006676961443138569209094893125505311565370329920521989247071018677599590161853961294088462501455812164814803043386727295818855548 : Int) * 1069263406187 * 6769401595889760713331166687442876207123866471619736402606710296870730503284350737327115853839388394496770776388265239666785 := rfl
  have hBridge22 : (q11EdgeS003G007082F01LogY * q11EdgeS003G007082F01LogH0) = N3.frac (-204817006676961443138569209094893125505311565370329920521989247071018677599590161853961294088462501455812164814803043386727295818855548) (7238273408268799239292858151561835414217444778065484712866329037774723265164745660007176821913073276324454406133077003782118433987398795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (7238273408268799239292858151561835414217444778065484712866329037774723265164745660007176821913073276324454406133077003782118433987398795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7238273408268799239292858151561835414217444778065484712866329037774723265164745660007176821913073276324454406133077003782118433987398795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-204817006676961443138569209094893125505311565370329920521989247071018677599590161853961294088462501455812164814803043386727295818855548 : Int) * (7238273408268799239292858151561835414217444778065484712866329037774723265164745660007176821913073276324454406133077003782118433987398795 : Int) = (-409634013353922886277138418189786251010623130740659841043978494142037355199180323707922588176925002911624329629606086773454591637711096 : Int) * 1 * 7238273408268799239292858151561835414217444778065484712866329037774723265164745660007176821913073276324454406133077003782118433987398795 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G007082F01LogY * q11EdgeS003G007082F01LogH0)) = N3.frac (-409634013353922886277138418189786251010623130740659841043978494142037355199180323707922588176925002911624329629606086773454591637711096) (7238273408268799239292858151561835414217444778065484712866329037774723265164745660007176821913073276324454406133077003782118433987398795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1069263406187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2233656819462707637945961326511294900132649076614682957754293982959222738609342091234862716151333400596828277652592837019113488694951902966129681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2388367499031515684171839780225640050443878349788576226345456208444337439411447480012899024875305291284026382871531989563295036545080989157701331198419736347 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (30248221589 : Int) * (586675767904559585359811198123410745418999474640456627016667042957486059485298998338671196169976292668096537478205225132565521 : Int) * (2388367499031515684171839780225640050443878349788576226345456208444337439411447480012899024875305291284026382871531989563295036545080989157701331198419736347 : Int) = (17745898628473852541417529416040509195897562759599118158143668711611420233689759389667869209561131009501300096484394907827473779269232869 : Int) * 1069263406187 * 2233656819462707637945961326511294900132649076614682957754293982959222738609342091234862716151333400596828277652592837019113488694951902966129681 := rfl
  have hBridge32 : ((-q11EdgeS003G007082F01LogY) * q11EdgeS003G007082F01LogP6) = N3.frac (17745898628473852541417529416040509195897562759599118158143668711611420233689759389667869209561131009501300096484394907827473779269232869) (2388367499031515684171839780225640050443878349788576226345456208444337439411447480012899024875305291284026382871531989563295036545080989157701331198419736347) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1069263406187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1069263406187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1143324231810625349878969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-30248221589 : Int) * (-30248221589 : Int) * (1143324231810625349878969 : Int) = (914954909297245684921 : Int) * 1069263406187 * 1069263406187 := rfl
  have hBridge37 : (q11EdgeS003G007082F01LogY * q11EdgeS003G007082F01LogY) = N3.frac (914954909297245684921) (1143324231810625349878969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G007082F01LogY ^ 2) = (q11EdgeS003G007082F01LogY * q11EdgeS003G007082F01LogY) := pow_two q11EdgeS003G007082F01LogY
  have hBridge39 : (q11EdgeS003G007082F01LogY ^ 2) = N3.frac (914954909297245684921) (1143324231810625349878969) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1143324231810625349878969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1143324231810625349878969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 1143324231810625349878969 - (914954909297245684921 : Int) * 1) * (1143324231810625349878969 : Int) = (1142409276901328104194048 : Int) * 1 * 1143324231810625349878969 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G007082F01LogY ^ 2)) = N3.frac (1142409276901328104194048) (1143324231810625349878969) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (2388367499031515684171839780225640050443878349788576226345456208444337439411447480012899024875305291284026382871531989563295036545080989157701331198419736347 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1143324231810625349878969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (2386456187692487907954693232881002238978870270340752166063844643349160805505666443581725824375434589801297701618088046574764553542293510579638168446643994624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1142409276901328104194048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (17745898628473852541417529416040509195897562759599118158143668711611420233689759389667869209561131009501300096484394907827473779269232869 : Int) * 1143324231810625349878969 * (2386456187692487907954693232881002238978870270340752166063844643349160805505666443581725824375434589801297701618088046574764553542293510579638168446643994624 : Int) = (17745898628473852541417529416040509195897562759599118158143668711611420233689759389667869209561131009501300096484394907827473779269232869 : Int) * 2388367499031515684171839780225640050443878349788576226345456208444337439411447480012899024875305291284026382871531989563295036545080989157701331198419736347 * (1142409276901328104194048 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G007082F01LogY) * q11EdgeS003G007082F01LogP6) / ((1 : Rat) - (q11EdgeS003G007082F01LogY ^ 2))) = N3.frac (17745898628473852541417529416040509195897562759599118158143668711611420233689759389667869209561131009501300096484394907827473779269232869) (2386456187692487907954693232881002238978870270340752166063844643349160805505666443581725824375434589801297701618088046574764553542293510579638168446643994624) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2386456187692487907954693232881002238978870270340752166063844643349160805505666443581725824375434589801297701618088046574764553542293510579638168446643994624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1193228093846243953977346616440501119489435135170376083031922321674580402752833221790862912187717294900648850809044023287382276771146755289819084223321997312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (17745898628473852541417529416040509195897562759599118158143668711611420233689759389667869209561131009501300096484394907827473779269232869 : Int) * (1193228093846243953977346616440501119489435135170376083031922321674580402752833221790862912187717294900648850809044023287382276771146755289819084223321997312 : Int) = (17745898628473852541417529416040509195897562759599118158143668711611420233689759389667869209561131009501300096484394907827473779269232869 : Int) * 1 * 2386456187692487907954693232881002238978870270340752166063844643349160805505666443581725824375434589801297701618088046574764553542293510579638168446643994624 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G007082F01LogY) * q11EdgeS003G007082F01LogP6) / ((1 : Rat) - (q11EdgeS003G007082F01LogY ^ 2)))) = N3.frac (17745898628473852541417529416040509195897562759599118158143668711611420233689759389667869209561131009501300096484394907827473779269232869) (1193228093846243953977346616440501119489435135170376083031922321674580402752833221790862912187717294900648850809044023287382276771146755289819084223321997312) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge61 : (q11EdgeS003G007082F01LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS003G007082F01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G007082F01LogK : Rat) = N3.frac (4) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (4 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G007082F01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((1039015184599 : Int) * 549755813888 - (519507592299 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS003G007082F01LogUp - q11EdgeS003G007082F01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1039015184598 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (519507592299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (1039015184598 : Int) = (1 : Int) * 1099511627776 * (519507592299 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G007082F01LogUp - q11EdgeS003G007082F01LogDown) / q11EdgeS003G007082F01LogDown) = N3.frac (1) (1039015184598) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (7238273408268799239292858151561835414217444778065484712866329037774723265164745660007176821913073276324454406133077003782118433987398795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1193228093846243953977346616440501119489435135170376083031922321674580402752833221790862912187717294900648850809044023287382276771146755289819084223321997312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (459392816130803922281278447329592931003432527040594791967290093844713455059840790389482221192271158536749807561481948965642176556891500786580347425978968965120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-409634013353922886277138418189786251010623130740659841043978494142037355199180323707922588176925002911624329629606086773454591637711096 : Int) * 1193228093846243953977346616440501119489435135170376083031922321674580402752833221790862912187717294900648850809044023287382276771146755289819084223321997312 - (17745898628473852541417529416040509195897562759599118158143668711611420233689759389667869209561131009501300096484394907827473779269232869 : Int) * 7238273408268799239292858151561835414217444778065484712866329037774723265164745660007176821913073276324454406133077003782118433987398795) * (459392816130803922281278447329592931003432527040594791967290093844713455059840790389482221192271158536749807561481948965642176556891500786580347425978968965120 : Int) = (-25998316499435779170242542791388086498482723750723108567890506282637283473928090470122579437009763593784475990749280844567677783038508373716589052549573918821 : Int) * 7238273408268799239292858151561835414217444778065484712866329037774723265164745660007176821913073276324454406133077003782118433987398795 * 1193228093846243953977346616440501119489435135170376083031922321674580402752833221790862912187717294900648850809044023287382276771146755289819084223321997312 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G007082F01LogY * q11EdgeS003G007082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS003G007082F01LogY) * q11EdgeS003G007082F01LogP6) / ((1 : Rat) - (q11EdgeS003G007082F01LogY ^ 2))))) = N3.frac (-25998316499435779170242542791388086498482723750723108567890506282637283473928090470122579437009763593784475990749280844567677783038508373716589052549573918821) (459392816130803922281278447329592931003432527040594791967290093844713455059840790389482221192271158536749807561481948965642176556891500786580347425978968965120) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G007082F01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (459392816130803922281278447329592931003432527040594791967290093844713455059840790389482221192271158536749807561481948965642176556891500786580347425978968965120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (43811112988548652866485447628936093426078083709773520657280930885764451509460524596164915198542705396342259174488253494800775199593687132509264700506112000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-25998316499435779170242542791388086498482723750723108567890506282637283473928090470122579437009763593784475990749280844567677783038508373716589052549573918821 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 459392816130803922281278447329592931003432527040594791967290093844713455059840790389482221192271158536749807561481948965642176556891500786580347425978968965120) * (43811112988548652866485447628936093426078083709773520657280930885764451509460524596164915198542705396342259174488253494800775199593687132509264700506112000000000000000000000 : Int) = (118990805109291518265516921184610950372560652401792223768489541750939241849968107312429708116799550142120988843888092535334048571906485709003737453552024505060710770762923691 : Int) * 459392816130803922281278447329592931003432527040594791967290093844713455059840790389482221192271158536749807561481948965642176556891500786580347425978968965120 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G007082F01LogY * q11EdgeS003G007082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS003G007082F01LogY) * q11EdgeS003G007082F01LogP6) / ((1 : Rat) - (q11EdgeS003G007082F01LogY ^ 2))))) + ((q11EdgeS003G007082F01LogK : Rat) * L2.lo)) = N3.frac (118990805109291518265516921184610950372560652401792223768489541750939241849968107312429708116799550142120988843888092535334048571906485709003737453552024505060710770762923691) (43811112988548652866485447628936093426078083709773520657280930885764451509460524596164915198542705396342259174488253494800775199593687132509264700506112000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (7238273408268799239292858151561835414217444778065484712866329037774723265164745660007176821913073276324454406133077003782118433987398795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1193228093846243953977346616440501119489435135170376083031922321674580402752833221790862912187717294900648850809044023287382276771146755289819084223321997312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (459392816130803922281278447329592931003432527040594791967290093844713455059840790389482221192271158536749807561481948965642176556891500786580347425978968965120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-409634013353922886277138418189786251010623130740659841043978494142037355199180323707922588176925002911624329629606086773454591637711096 : Int) * 1193228093846243953977346616440501119489435135170376083031922321674580402752833221790862912187717294900648850809044023287382276771146755289819084223321997312 + (17745898628473852541417529416040509195897562759599118158143668711611420233689759389667869209561131009501300096484394907827473779269232869 : Int) * 7238273408268799239292858151561835414217444778065484712866329037774723265164745660007176821913073276324454406133077003782118433987398795) * (459392816130803922281278447329592931003432527040594791967290093844713455059840790389482221192271158536749807561481948965642176556891500786580347425978968965120 : Int) = (-25998316499435779156578200847463220041591226100371916487049382957745962492157465562181785857068648863740216699387209967251676708745524294689434242512264609691 : Int) * 7238273408268799239292858151561835414217444778065484712866329037774723265164745660007176821913073276324454406133077003782118433987398795 * 1193228093846243953977346616440501119489435135170376083031922321674580402752833221790862912187717294900648850809044023287382276771146755289819084223321997312 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G007082F01LogY * q11EdgeS003G007082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G007082F01LogY) * q11EdgeS003G007082F01LogP6) / ((1 : Rat) - (q11EdgeS003G007082F01LogY ^ 2))))) = N3.frac (-25998316499435779156578200847463220041591226100371916487049382957745962492157465562181785857068648863740216699387209967251676708745524294689434242512264609691) (459392816130803922281278447329592931003432527040594791967290093844713455059840790389482221192271158536749807561481948965642176556891500786580347425978968965120) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (459392816130803922281278447329592931003432527040594791967290093844713455059840790389482221192271158536749807561481948965642176556891500786580347425978968965120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1039015184598 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (17014548745585330454862164715910849296423426927429436739529262734989387224438547792203045229343376242101844724499331443171932465070055584688161015776998850560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-25998316499435779156578200847463220041591226100371916487049382957745962492157465562181785857068648863740216699387209967251676708745524294689434242512264609691 : Int) * 1039015184598 + (1 : Int) * 459392816130803922281278447329592931003432527040594791967290093844713455059840790389482221192271158536749807561481948965642176556891500786580347425978968965120) * (17014548745585330454862164715910849296423426927429436739529262734989387224438547792203045229343376242101844724499331443171932465070055584688161015776998850560 : Int) = (-962900611073838393088465539885987900706269229698950763057083788235516920674504276438689132201218430238724277622517516675159888607644871104145505172547843713 : Int) * 459392816130803922281278447329592931003432527040594791967290093844713455059840790389482221192271158536749807561481948965642176556891500786580347425978968965120 * 1039015184598 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G007082F01LogY * q11EdgeS003G007082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G007082F01LogY) * q11EdgeS003G007082F01LogP6) / ((1 : Rat) - (q11EdgeS003G007082F01LogY ^ 2))))) + ((q11EdgeS003G007082F01LogUp - q11EdgeS003G007082F01LogDown) / q11EdgeS003G007082F01LogDown)) = N3.frac (-962900611073838393088465539885987900706269229698950763057083788235516920674504276438689132201218430238724277622517516675159888607644871104145505172547843713) (17014548745585330454862164715910849296423426927429436739529262734989387224438547792203045229343376242101844724499331443171932465070055584688161015776998850560) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G007082F01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (17014548745585330454862164715910849296423426927429436739529262734989387224438547792203045229343376242101844724499331443171932465070055584688161015776998850560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (1622633814390690846906868430701336793558447544806426691010404847620905611461500910969070933279359459123787376832898277585213896281247671574417211129856000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-962900611073838393088465539885987900706269229698950763057083788235516920674504276438689132201218430238724277622517516675159888607644871104145505172547843713 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 17014548745585330454862164715910849296423426927429436739529262734989387224438547792203045229343376242101844724499331443171932465070055584688161015776998850560) * (1622633814390690846906868430701336793558447544806426691010404847620905611461500910969070933279359459123787376832898277585213896281247671574417211129856000000000000000000000 : Int) = (4407066855901247565398457336283562793898123828982553263035667812978848246836864387773724884000101018966192419827067049209417107102543075836359162366217240990185631509494607 : Int) * 17014548745585330454862164715910849296423426927429436739529262734989387224438547792203045229343376242101844724499331443171932465070055584688161015776998850560 * 125000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G007082F01LogY * q11EdgeS003G007082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G007082F01LogY) * q11EdgeS003G007082F01LogP6) / ((1 : Rat) - (q11EdgeS003G007082F01LogY ^ 2))))) + ((q11EdgeS003G007082F01LogUp - q11EdgeS003G007082F01LogDown) / q11EdgeS003G007082F01LogDown)) + ((q11EdgeS003G007082F01LogK : Rat) * L2.hi)) = N3.frac (4407066855901247565398457336283562793898123828982553263035667812978848246836864387773724884000101018966192419827067049209417107102543075836359162366217240990185631509494607) (1622633814390690846906868430701336793558447544806426691010404847620905611461500910969070933279359459123787376832898277585213896281247671574417211129856000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (43811112988548652866485447628936093426078083709773520657280930885764451509460524596164915198542705396342259174488253494800775199593687132509264700506112000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (2986269119670 : Int) * 43811112988548652866485447628936093426078083709773520657280930885764451509460524596164915198542705396342259174488253494800775199593687132509264700506112000000000000000000000 ≤ (118990805109291518265516921184610950372560652401792223768489541750939241849968107312429708116799550142120988843888092535334048571906485709003737453552024505060710770762923691 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17806443665026444034607711225443306917152627135887775297597039196691782369653400990504797432823841860115285634342663888939670670532291523330370965119809265077816880284041216 rfl
  have hInt115 : (118990805109291518265516921184610950372560652401792223768489541750939241849968107312429708116799550142120988843888092535334048571906485709003737453552024505060710770762923691 : Int) * 1099511627776 < ((2986269119670 : Int)+1) * 43811112988548652866485447628936093426078083709773520657280930885764451509460524596164915198542705396342259174488253494800775199593687132509264700506112000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26004669323522208831877736403492786508925456573885745359683891689072669139807123605660117765718863536226973540145589605861104529061395609178893735386302734922183119715958783 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G007082F01LogY * q11EdgeS003G007082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS003G007082F01LogY) * q11EdgeS003G007082F01LogP6) / ((1 : Rat) - (q11EdgeS003G007082F01LogY ^ 2))))) + ((q11EdgeS003G007082F01LogK : Rat) * L2.lo))) = N3.frac (2986269119670) 1099511627776 := root129_rdn_cert (2986269119670 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (1622633814390690846906868430701336793558447544806426691010404847620905611461500910969070933279359459123787376832898277585213896281247671574417211129856000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((2986269119672 : Int)-1) * 1622633814390690846906868430701336793558447544806426691010404847620905611461500910969070933279359459123787376832898277585213896281247671574417211129856000000000000000000000 < (4407066855901247565398457336283562793898123828982553263035667812978848246836864387773724884000101018966192419827067049209417107102543075836359162366217240990185631509494607 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 753975490323417982526858208969518402501821478128194389390676262364313016881916536840700399595237406729388224250403604420683443939659573025378087757297741410931341663404031 rfl
  have hInt119 : (4407066855901247565398457336283562793898123828982553263035667812978848246836864387773724884000101018966192419827067049209417107102543075836359162366217240990185631509494607 : Int) * 1099511627776 ≤ (2986269119672 : Int) * 1622633814390690846906868430701336793558447544806426691010404847620905611461500910969070933279359459123787376832898277585213896281247671574417211129856000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 868658324067272864380010221731818391056626066678232301619728585256592594579584374128370533684122052394399152582494673164530452341588098549039123372558258589068658336595968 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G007082F01LogY * q11EdgeS003G007082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G007082F01LogY) * q11EdgeS003G007082F01LogP6) / ((1 : Rat) - (q11EdgeS003G007082F01LogY ^ 2))))) + ((q11EdgeS003G007082F01LogUp - q11EdgeS003G007082F01LogDown) / q11EdgeS003G007082F01LogDown)) + ((q11EdgeS003G007082F01LogK : Rat) * L2.hi))) = N3.frac (2986269119672) 1099511627776 := root129_rup_cert (2986269119672 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G007082F01LogPositive.lo = N3.frac (1493134559835) (549755813888) := rfl
  have hBridge122 : q11EdgeS003G007082F01LogPositive.hi = N3.frac (373283639959) (137438953472) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (2986269119670 : Int) * 549755813888 = (1493134559835 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G007082F01LogY * q11EdgeS003G007082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS003G007082F01LogY) * q11EdgeS003G007082F01LogP6) / ((1 : Rat) - (q11EdgeS003G007082F01LogY ^ 2))))) + ((q11EdgeS003G007082F01LogK : Rat) * L2.lo))) = q11EdgeS003G007082F01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (2986269119672 : Int) * 137438953472 = (373283639959 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G007082F01LogY * q11EdgeS003G007082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G007082F01LogY) * q11EdgeS003G007082F01LogP6) / ((1 : Rat) - (q11EdgeS003G007082F01LogY ^ 2))))) + ((q11EdgeS003G007082F01LogUp - q11EdgeS003G007082F01LogDown) / q11EdgeS003G007082F01LogDown)) + ((q11EdgeS003G007082F01LogK : Rat) * L2.hi))) = q11EdgeS003G007082F01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G007082F01LogValue : QI := ⟨((1493134559835 : Rat) / 549755813888), ((373283639959 : Rat) / 137438953472)⟩
theorem q11EdgeS003G007082F01LogValue_exact : logI q11EdgeS003G007082F01LogArgument = q11EdgeS003G007082F01LogValue := by
  refine q11LogI082_exact q11EdgeS003G007082F01LogArgument q11EdgeS003G007082F01LogK q11EdgeS003G007082F01LogPositive q11EdgeS003G007082F01LogValue q11EdgeS003G007082F01LogK_exact q11EdgeS003G007082F01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G007082F01LogArgument = N3.frac (385302444842916306662272662055731481719682681) (25483537475869766202967303309095342025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25483537475869766202967303309095342025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25483537475869766202967303309095342024999999 rfl
  have hInt7 : (0 : Int) * 25483537475869766202967303309095342025000000 < (385302444842916306662272662055731481719682681 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 385302444842916306662272662055731481719682680 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G007082F01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G007082F01LogPositive.lo = N3.frac (1493134559835) (549755813888) := rfl
  have hBridge10 : q11EdgeS003G007082F01LogPositive.hi = N3.frac (373283639959) (137438953472) := rfl
  have hBridge11 : q11EdgeS003G007082F01LogValue.lo = N3.frac (1493134559835) (549755813888) := rfl
  have hBridge12 : q11EdgeS003G007082F01LogValue.hi = N3.frac (373283639959) (137438953472) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1493134559835 : Int) * 549755813888 = (1493134559835 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS003G007082F01LogPositive.lo = q11EdgeS003G007082F01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (373283639959 : Int) * 137438953472 = (373283639959 : Int) * 137438953472 := rfl
  have hBridge20 : q11EdgeS003G007082F01LogPositive.hi = q11EdgeS003G007082F01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G007082F01AtanMagnitude : Rat := ((19596955309427643895541 : Rat) / 1123293124350000000000)
def q11EdgeS003G007082F01AtanReduced : Rat := ((1123293124350000000000 : Rat) / 19596955309427643895541)
def q11EdgeS003G007082F01AtanRatio : Rat := ((1123293124350000000000 : Rat) / 19596955309427643895541)
def q11EdgeS003G007082F01AtanDown : Rat := ((31511881109 : Rat) / 549755813888)
def q11EdgeS003G007082F01AtanUp : Rat := ((63023762219 : Rat) / 1099511627776)
def q11EdgeS003G007082F01AtanIndex : Nat := 0
theorem q11EdgeS003G007082F01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G007082F01AtanArgument = q11EdgeS003G007082F01AtanMagnitude := by
  have hBridge1 : q11EdgeS003G007082F01AtanArgument = N3.frac (19596955309427643895541) (1123293124350000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1123293124350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1123293124349999999999 rfl
  have hInt5 : (0 : Int) * 1123293124350000000000 ≤ (19596955309427643895541 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19596955309427643895541 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G007082F01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G007082F01AtanMagnitude = N3.frac (19596955309427643895541) (1123293124350000000000) := rfl
  have hInt8 : (1123293124350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1123293124350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (19596955309427643895541 : Int) * 1123293124350000000000 = (19596955309427643895541 : Int) * 1123293124350000000000 := rfl
  have hBridge11 : q11EdgeS003G007082F01AtanArgument = q11EdgeS003G007082F01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G007082F01AtanReduced_exact : q11AtanPArg082 q11EdgeS003G007082F01AtanMagnitude = q11EdgeS003G007082F01AtanReduced := by
  have hBridge1 : q11EdgeS003G007082F01AtanMagnitude = N3.frac (19596955309427643895541) (1123293124350000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1123293124350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1123293124349999999999 rfl
  have hInt5 : (1 : Int) * 1123293124350000000000 < (19596955309427643895541 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18473662185077643895540 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G007082F01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1123293124350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (19596955309427643895541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (19596955309427643895541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1123293124350000000000 * (19596955309427643895541 : Int) = (1123293124350000000000 : Int) * 1 * (19596955309427643895541 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G007082F01AtanMagnitude) = N3.frac (1123293124350000000000) (19596955309427643895541) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G007082F01AtanReduced = N3.frac (1123293124350000000000) (19596955309427643895541) := rfl
  have hInt14 : (19596955309427643895541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (19596955309427643895541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1123293124350000000000 : Int) * 19596955309427643895541 = (1123293124350000000000 : Int) * 19596955309427643895541 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G007082F01AtanMagnitude) = q11EdgeS003G007082F01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G007082F01AtanIndex_exact : atIdx q11EdgeS003G007082F01AtanReduced = q11EdgeS003G007082F01AtanIndex := by
  have hBridge1 : q11EdgeS003G007082F01AtanReduced = N3.frac (1123293124350000000000) (19596955309427643895541) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (19596955309427643895541 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19596955309427643895540 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (1123293124350000000000 : Int) * 8 < (1 : Int) * 19596955309427643895541 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10610610314627643895540 rfl
  have hBridge13 : q11EdgeS003G007082F01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS003G007082F01AtanIndex]
theorem q11EdgeS003G007082F01AtanRatio_exact : (q11EdgeS003G007082F01AtanReduced - (q11EdgeS003G007082F01AtanIndex : Rat) / 4) / (1 + q11EdgeS003G007082F01AtanReduced * ((q11EdgeS003G007082F01AtanIndex : Rat) / 4)) = q11EdgeS003G007082F01AtanRatio := by
  have hBridge1 : q11EdgeS003G007082F01AtanReduced = N3.frac (1123293124350000000000) (19596955309427643895541) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS003G007082F01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS003G007082F01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS003G007082F01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G007082F01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (19596955309427643895541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19596955309427643895541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1123293124350000000000 : Int) * 1 - (0 : Int) * 19596955309427643895541) * (19596955309427643895541 : Int) = (1123293124350000000000 : Int) * 19596955309427643895541 * 1 := rfl
  have hBridge16 : (q11EdgeS003G007082F01AtanReduced - ((q11EdgeS003G007082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (1123293124350000000000) (19596955309427643895541) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (19596955309427643895541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1123293124350000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 19596955309427643895541 * 1 := rfl
  have hBridge22 : (q11EdgeS003G007082F01AtanReduced * ((q11EdgeS003G007082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G007082F01AtanReduced * ((q11EdgeS003G007082F01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (19596955309427643895541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19596955309427643895541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1123293124350000000000 : Int) * 1 * (19596955309427643895541 : Int) = (1123293124350000000000 : Int) * 19596955309427643895541 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G007082F01AtanReduced - ((q11EdgeS003G007082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G007082F01AtanReduced * ((q11EdgeS003G007082F01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1123293124350000000000) (19596955309427643895541) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G007082F01AtanRatio = N3.frac (1123293124350000000000) (19596955309427643895541) := rfl
  have hInt35 : (19596955309427643895541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (19596955309427643895541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (1123293124350000000000 : Int) * 19596955309427643895541 = (1123293124350000000000 : Int) * 19596955309427643895541 := rfl
  have hBridge38 : ((q11EdgeS003G007082F01AtanReduced - ((q11EdgeS003G007082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G007082F01AtanReduced * ((q11EdgeS003G007082F01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G007082F01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G007082F01AtanDown_exact : rdn q11EdgeS003G007082F01AtanRatio = q11EdgeS003G007082F01AtanDown := by
  have hBridge1 : q11EdgeS003G007082F01AtanRatio = N3.frac (1123293124350000000000) (19596955309427643895541) := rfl
  have hInt2 : 0 < (19596955309427643895541 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (63023762218 : Int) * 19596955309427643895541 ≤ (1123293124350000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5516839397044785530062 rfl
  have hInt4 : (1123293124350000000000 : Int) * 1099511627776 < ((63023762218 : Int)+1) * 19596955309427643895541 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14080115912382858365478 rfl
  have hBridge5 : (rdn q11EdgeS003G007082F01AtanRatio) = N3.frac (63023762218) 1099511627776 := root129_rdn_cert (63023762218 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G007082F01AtanDown = N3.frac (31511881109) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (63023762218 : Int) * 549755813888 = (31511881109 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G007082F01AtanRatio) = q11EdgeS003G007082F01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G007082F01AtanUp_exact : rup q11EdgeS003G007082F01AtanRatio = q11EdgeS003G007082F01AtanUp := by
  have hBridge1 : q11EdgeS003G007082F01AtanRatio = N3.frac (1123293124350000000000) (19596955309427643895541) := rfl
  have hInt2 : 0 < (19596955309427643895541 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((63023762219 : Int)-1) * 19596955309427643895541 < (1123293124350000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5516839397044785530061 rfl
  have hInt4 : (1123293124350000000000 : Int) * 1099511627776 ≤ (63023762219 : Int) * 19596955309427643895541 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14080115912382858365479 rfl
  have hBridge5 : (rup q11EdgeS003G007082F01AtanRatio) = N3.frac (63023762219) 1099511627776 := root129_rup_cert (63023762219 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G007082F01AtanUp = N3.frac (63023762219) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (63023762219 : Int) * 1099511627776 = (63023762219 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G007082F01AtanRatio) = q11EdgeS003G007082F01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G007082F01AtanH0 : Rat := ((8728238213686834111422805362632466798371897206088749929687470547100171832883903168701295606994606999961827990047282445117 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS003G007082F01AtanH1 : Rat := ((9618019536804676243121986027260514639647544110219179811282820967487913743796906087242075636589403 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS003G007082F01AtanH2 : Rat := ((19086856660883431543225233136488109680960166444821041285075765431730013517 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS003G007082F01AtanH3 : Rat := ((9019994614022834768102853584422075843529737934479 : Rat) / (693 * 2 ^ 156))
def q11EdgeS003G007082F01AtanH4 : Rat := ((3315609016080980470813055 : Rat) / (99 * 2 ^ 78))
def q11EdgeS003G007082F01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G007082F01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G007082F01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G007082F01AtanP1 : Rat := ((992998651027751069881 : Rat) / (1 * 2 ^ 78))
def q11EdgeS003G007082F01AtanP2 : Rat := ((986046320942933350912049582941540145354161 : Rat) / (1 * 2 ^ 156))
def q11EdgeS003G007082F01AtanP3 : Rat := ((979142666547209705796965152740347759260173376348301219405124841 : Rat) / (1 * 2 ^ 234))
def q11EdgeS003G007082F01AtanP4 : Rat := ((972287347045094322233313574096307308967644150055449253238161409334938623712120013921 : Rat) / (1 * 2 ^ 312))
def q11EdgeS003G007082F01AtanP5 : Rat := ((965480024027129512257700197732154718867243339208314834440581283441314343320343113655135226703980363813401 : Rat) / (1 * 2 ^ 390))
def q11EdgeS003G007082F01AtanP6 : Rat := ((958720361453180296689670690844963779426069427246580817650987286299883297323092155220659426655572460607963345099088494795275281 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS003G007082F01AtanH6_exact : hsum (-q11EdgeS003G007082F01AtanDown ^ 2) 6 0 = q11EdgeS003G007082F01AtanH6 := by
  have hBridge1 : q11EdgeS003G007082F01AtanDown = N3.frac (31511881109) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (31511881109 : Int) * (31511881109 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (992998651027751069881 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G007082F01AtanDown * q11EdgeS003G007082F01AtanDown) = N3.frac (992998651027751069881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082F01AtanDown ^ 2) = (q11EdgeS003G007082F01AtanDown * q11EdgeS003G007082F01AtanDown) := pow_two q11EdgeS003G007082F01AtanDown
  have hBridge8 : (q11EdgeS003G007082F01AtanDown ^ 2) = N3.frac (992998651027751069881) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G007082F01AtanDown ^ 2)) = N3.frac (-992998651027751069881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (992998651027751069881) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G007082F01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G007082F01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G007082F01AtanH5_exact : hsum (-q11EdgeS003G007082F01AtanDown ^ 2) 5 1 = q11EdgeS003G007082F01AtanH5 := by
  have hBridge1 : q11EdgeS003G007082F01AtanDown = N3.frac (31511881109) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (31511881109 : Int) * (31511881109 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (992998651027751069881 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G007082F01AtanDown * q11EdgeS003G007082F01AtanDown) = N3.frac (992998651027751069881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082F01AtanDown ^ 2) = (q11EdgeS003G007082F01AtanDown * q11EdgeS003G007082F01AtanDown) := pow_two q11EdgeS003G007082F01AtanDown
  have hBridge8 : (q11EdgeS003G007082F01AtanDown ^ 2) = N3.frac (992998651027751069881) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G007082F01AtanDown ^ 2)) = N3.frac (-992998651027751069881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (992998651027751069881) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G007082F01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G007082F01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-992998651027751069881 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G007082F01AtanDown ^ 2)) * q11EdgeS003G007082F01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G007082F01AtanDown ^ 2)) * q11EdgeS003G007082F01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G007082F01AtanDown ^ 2)) * q11EdgeS003G007082F01AtanH6)) = q11EdgeS003G007082F01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G007082F01AtanDown ^ 2) 5 0 q11EdgeS003G007082F01AtanH6 q11EdgeS003G007082F01AtanH5 q11EdgeS003G007082F01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_0c1c45a683766b12 : q11EdgeS003G007082F01AtanH4 = N3.frac (3315609016080980470813055) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G007082F01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G007082F01AtanH4_exact : hsum (-q11EdgeS003G007082F01AtanDown ^ 2) 4 2 = q11EdgeS003G007082F01AtanH4 := by
  have hBridge1 : q11EdgeS003G007082F01AtanDown = N3.frac (31511881109) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (31511881109 : Int) * (31511881109 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (992998651027751069881 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G007082F01AtanDown * q11EdgeS003G007082F01AtanDown) = N3.frac (992998651027751069881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082F01AtanDown ^ 2) = (q11EdgeS003G007082F01AtanDown * q11EdgeS003G007082F01AtanDown) := pow_two q11EdgeS003G007082F01AtanDown
  have hBridge8 : (q11EdgeS003G007082F01AtanDown ^ 2) = N3.frac (992998651027751069881) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G007082F01AtanDown ^ 2)) = N3.frac (-992998651027751069881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (992998651027751069881) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G007082F01AtanH4 = N3.frac (3315609016080980470813055) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_0c1c45a683766b12
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G007082F01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-992998651027751069881 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-992998651027751069881 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G007082F01AtanDown ^ 2)) * q11EdgeS003G007082F01AtanH5) = N3.frac (-992998651027751069881) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-992998651027751069881 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3315609016080980470813055 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G007082F01AtanDown ^ 2)) * q11EdgeS003G007082F01AtanH5)) = N3.frac (3315609016080980470813055) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3315609016080980470813055 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3315609016080980470813055 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G007082F01AtanDown ^ 2)) * q11EdgeS003G007082F01AtanH5)) = q11EdgeS003G007082F01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G007082F01AtanDown ^ 2) 4 1 q11EdgeS003G007082F01AtanH5 q11EdgeS003G007082F01AtanH4 q11EdgeS003G007082F01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_90500351d499c9f8 : q11EdgeS003G007082F01AtanH3 = N3.frac (9019994614022834768102853584422075843529737934479) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G007082F01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G007082F01AtanH3_exact : hsum (-q11EdgeS003G007082F01AtanDown ^ 2) 3 3 = q11EdgeS003G007082F01AtanH3 := by
  have hBridge1 : q11EdgeS003G007082F01AtanDown = N3.frac (31511881109) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (31511881109 : Int) * (31511881109 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (992998651027751069881 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G007082F01AtanDown * q11EdgeS003G007082F01AtanDown) = N3.frac (992998651027751069881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082F01AtanDown ^ 2) = (q11EdgeS003G007082F01AtanDown * q11EdgeS003G007082F01AtanDown) := pow_two q11EdgeS003G007082F01AtanDown
  have hBridge8 : (q11EdgeS003G007082F01AtanDown ^ 2) = N3.frac (992998651027751069881) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G007082F01AtanDown ^ 2)) = N3.frac (-992998651027751069881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (992998651027751069881) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G007082F01AtanH3 = N3.frac (9019994614022834768102853584422075843529737934479) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_90500351d499c9f8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G007082F01AtanH4 = N3.frac (3315609016080980470813055) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_0c1c45a683766b12
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-992998651027751069881 : Int) * (3315609016080980470813055 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-3292395280303862611778045429989334370192096455 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G007082F01AtanDown ^ 2)) * q11EdgeS003G007082F01AtanH4) = N3.frac (-3292395280303862611778045429989334370192096455) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-3292395280303862611778045429989334370192096455 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9019994614022834768102853584422075843529737934479 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G007082F01AtanDown ^ 2)) * q11EdgeS003G007082F01AtanH4)) = N3.frac (9019994614022834768102853584422075843529737934479) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9019994614022834768102853584422075843529737934479 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9019994614022834768102853584422075843529737934479 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G007082F01AtanDown ^ 2)) * q11EdgeS003G007082F01AtanH4)) = q11EdgeS003G007082F01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G007082F01AtanDown ^ 2) 3 2 q11EdgeS003G007082F01AtanH4 q11EdgeS003G007082F01AtanH3 q11EdgeS003G007082F01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_3a234a479584794c : q11EdgeS003G007082F01AtanH2 = N3.frac (19086856660883431543225233136488109680960166444821041285075765431730013517) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G007082F01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G007082F01AtanH2_exact : hsum (-q11EdgeS003G007082F01AtanDown ^ 2) 2 4 = q11EdgeS003G007082F01AtanH2 := by
  have hBridge1 : q11EdgeS003G007082F01AtanDown = N3.frac (31511881109) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (31511881109 : Int) * (31511881109 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (992998651027751069881 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G007082F01AtanDown * q11EdgeS003G007082F01AtanDown) = N3.frac (992998651027751069881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082F01AtanDown ^ 2) = (q11EdgeS003G007082F01AtanDown * q11EdgeS003G007082F01AtanDown) := pow_two q11EdgeS003G007082F01AtanDown
  have hBridge8 : (q11EdgeS003G007082F01AtanDown ^ 2) = N3.frac (992998651027751069881) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G007082F01AtanDown ^ 2)) = N3.frac (-992998651027751069881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (992998651027751069881) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G007082F01AtanH2 = N3.frac (19086856660883431543225233136488109680960166444821041285075765431730013517) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_3a234a479584794c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G007082F01AtanH3 = N3.frac (9019994614022834768102853584422075843529737934479) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_90500351d499c9f8
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-992998651027751069881 : Int) * (9019994614022834768102853584422075843529737934479 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-8956842484002255108782022748760974646861525207054049166950343328326999 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G007082F01AtanDown ^ 2)) * q11EdgeS003G007082F01AtanH3) = N3.frac (-8956842484002255108782022748760974646861525207054049166950343328326999) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-8956842484002255108782022748760974646861525207054049166950343328326999 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19086856660883431543225233136488109680960166444821041285075765431730013517 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G007082F01AtanDown ^ 2)) * q11EdgeS003G007082F01AtanH3)) = N3.frac (19086856660883431543225233136488109680960166444821041285075765431730013517) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19086856660883431543225233136488109680960166444821041285075765431730013517 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19086856660883431543225233136488109680960166444821041285075765431730013517 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G007082F01AtanDown ^ 2)) * q11EdgeS003G007082F01AtanH3)) = q11EdgeS003G007082F01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G007082F01AtanDown ^ 2) 2 3 q11EdgeS003G007082F01AtanH3 q11EdgeS003G007082F01AtanH2 q11EdgeS003G007082F01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_d3cb98532baedbed : q11EdgeS003G007082F01AtanH1 = N3.frac (9618019536804676243121986027260514639647544110219179811282820967487913743796906087242075636589403) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G007082F01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G007082F01AtanH1_exact : hsum (-q11EdgeS003G007082F01AtanDown ^ 2) 1 5 = q11EdgeS003G007082F01AtanH1 := by
  have hBridge1 : q11EdgeS003G007082F01AtanDown = N3.frac (31511881109) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (31511881109 : Int) * (31511881109 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (992998651027751069881 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G007082F01AtanDown * q11EdgeS003G007082F01AtanDown) = N3.frac (992998651027751069881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082F01AtanDown ^ 2) = (q11EdgeS003G007082F01AtanDown * q11EdgeS003G007082F01AtanDown) := pow_two q11EdgeS003G007082F01AtanDown
  have hBridge8 : (q11EdgeS003G007082F01AtanDown ^ 2) = N3.frac (992998651027751069881) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G007082F01AtanDown ^ 2)) = N3.frac (-992998651027751069881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (992998651027751069881) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G007082F01AtanH1 = N3.frac (9618019536804676243121986027260514639647544110219179811282820967487913743796906087242075636589403) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_d3cb98532baedbed
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G007082F01AtanH2 = N3.frac (19086856660883431543225233136488109680960166444821041285075765431730013517) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_3a234a479584794c
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-992998651027751069881 : Int) * (19086856660883431543225233136488109680960166444821041285075765431730013517 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-18953222916617292683678311121644314907626684007124678126683161553741659627468269306835341581477 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G007082F01AtanDown ^ 2)) * q11EdgeS003G007082F01AtanH2) = N3.frac (-18953222916617292683678311121644314907626684007124678126683161553741659627468269306835341581477) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-18953222916617292683678311121644314907626684007124678126683161553741659627468269306835341581477 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9618019536804676243121986027260514639647544110219179811282820967487913743796906087242075636589403 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G007082F01AtanDown ^ 2)) * q11EdgeS003G007082F01AtanH2)) = N3.frac (9618019536804676243121986027260514639647544110219179811282820967487913743796906087242075636589403) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9618019536804676243121986027260514639647544110219179811282820967487913743796906087242075636589403 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9618019536804676243121986027260514639647544110219179811282820967487913743796906087242075636589403 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G007082F01AtanDown ^ 2)) * q11EdgeS003G007082F01AtanH2)) = q11EdgeS003G007082F01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G007082F01AtanDown ^ 2) 1 4 q11EdgeS003G007082F01AtanH2 q11EdgeS003G007082F01AtanH1 q11EdgeS003G007082F01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_829c7a71f52dc298 : q11EdgeS003G007082F01AtanH0 = N3.frac (8728238213686834111422805362632466798371897206088749929687470547100171832883903168701295606994606999961827990047282445117) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G007082F01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G007082F01AtanH0_exact : hsum (-q11EdgeS003G007082F01AtanDown ^ 2) 0 6 = q11EdgeS003G007082F01AtanH0 := by
  have hBridge1 : q11EdgeS003G007082F01AtanDown = N3.frac (31511881109) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (31511881109 : Int) * (31511881109 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (992998651027751069881 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G007082F01AtanDown * q11EdgeS003G007082F01AtanDown) = N3.frac (992998651027751069881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082F01AtanDown ^ 2) = (q11EdgeS003G007082F01AtanDown * q11EdgeS003G007082F01AtanDown) := pow_two q11EdgeS003G007082F01AtanDown
  have hBridge8 : (q11EdgeS003G007082F01AtanDown ^ 2) = N3.frac (992998651027751069881) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G007082F01AtanDown ^ 2)) = N3.frac (-992998651027751069881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (992998651027751069881) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G007082F01AtanH0 = N3.frac (8728238213686834111422805362632466798371897206088749929687470547100171832883903168701295606994606999961827990047282445117) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_829c7a71f52dc298
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G007082F01AtanH1 = N3.frac (9618019536804676243121986027260514639647544110219179811282820967487913743796906087242075636589403) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_d3cb98532baedbed
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-992998651027751069881 : Int) * (9618019536804676243121986027260514639647544110219179811282820967487913743796906087242075636589403 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-9550680425605598692194569975380999042585774529667523396742998225359427163318256485932077688671892543449833083157071043 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G007082F01AtanDown ^ 2)) * q11EdgeS003G007082F01AtanH1) = N3.frac (-9550680425605598692194569975380999042585774529667523396742998225359427163318256485932077688671892543449833083157071043) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-9550680425605598692194569975380999042585774529667523396742998225359427163318256485932077688671892543449833083157071043 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8728238213686834111422805362632466798371897206088749929687470547100171832883903168701295606994606999961827990047282445117 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G007082F01AtanDown ^ 2)) * q11EdgeS003G007082F01AtanH1)) = N3.frac (8728238213686834111422805362632466798371897206088749929687470547100171832883903168701295606994606999961827990047282445117) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8728238213686834111422805362632466798371897206088749929687470547100171832883903168701295606994606999961827990047282445117 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8728238213686834111422805362632466798371897206088749929687470547100171832883903168701295606994606999961827990047282445117 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G007082F01AtanDown ^ 2)) * q11EdgeS003G007082F01AtanH1)) = q11EdgeS003G007082F01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G007082F01AtanDown ^ 2) 0 5 q11EdgeS003G007082F01AtanH1 q11EdgeS003G007082F01AtanH0 q11EdgeS003G007082F01AtanH1_exact hBridge33
theorem q11EdgeS003G007082F01AtanP0_exact : (q11EdgeS003G007082F01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G007082F01AtanP0 := by
  have hBridge1 : q11EdgeS003G007082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G007082F01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_121b858586ed9f68 : q11EdgeS003G007082F01AtanP1 = N3.frac (992998651027751069881) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G007082F01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G007082F01AtanP1_exact : (q11EdgeS003G007082F01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G007082F01AtanP1 := by
  have hBridge1 : q11EdgeS003G007082F01AtanP1 = N3.frac (992998651027751069881) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_121b858586ed9f68
  have hBridge2 : q11EdgeS003G007082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G007082F01AtanDown = N3.frac (31511881109) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (31511881109 : Int) * (31511881109 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (992998651027751069881 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G007082F01AtanDown * q11EdgeS003G007082F01AtanDown) = N3.frac (992998651027751069881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G007082F01AtanDown ^ 2) = (q11EdgeS003G007082F01AtanDown * q11EdgeS003G007082F01AtanDown) := pow_two q11EdgeS003G007082F01AtanDown
  have hBridge10 : (q11EdgeS003G007082F01AtanDown ^ 2) = N3.frac (992998651027751069881) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (992998651027751069881 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (992998651027751069881 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G007082F01AtanP0 * (q11EdgeS003G007082F01AtanDown ^ 2)) = N3.frac (992998651027751069881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (992998651027751069881 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (992998651027751069881 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G007082F01AtanP0 * (q11EdgeS003G007082F01AtanDown ^ 2)) = q11EdgeS003G007082F01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G007082F01AtanDown ^ 2) 0 q11EdgeS003G007082F01AtanP0 q11EdgeS003G007082F01AtanP1 q11EdgeS003G007082F01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_832396b7bdd486d4 : q11EdgeS003G007082F01AtanP2 = N3.frac (986046320942933350912049582941540145354161) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G007082F01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G007082F01AtanP2_exact : (q11EdgeS003G007082F01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G007082F01AtanP2 := by
  have hBridge1 : q11EdgeS003G007082F01AtanP2 = N3.frac (986046320942933350912049582941540145354161) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_832396b7bdd486d4
  have hBridge2 : q11EdgeS003G007082F01AtanP1 = N3.frac (992998651027751069881) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_121b858586ed9f68
  have hBridge3 : q11EdgeS003G007082F01AtanDown = N3.frac (31511881109) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (31511881109 : Int) * (31511881109 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (992998651027751069881 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G007082F01AtanDown * q11EdgeS003G007082F01AtanDown) = N3.frac (992998651027751069881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G007082F01AtanDown ^ 2) = (q11EdgeS003G007082F01AtanDown * q11EdgeS003G007082F01AtanDown) := pow_two q11EdgeS003G007082F01AtanDown
  have hBridge10 : (q11EdgeS003G007082F01AtanDown ^ 2) = N3.frac (992998651027751069881) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (992998651027751069881 : Int) * (992998651027751069881 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (986046320942933350912049582941540145354161 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G007082F01AtanP1 * (q11EdgeS003G007082F01AtanDown ^ 2)) = N3.frac (986046320942933350912049582941540145354161) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (986046320942933350912049582941540145354161 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (986046320942933350912049582941540145354161 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G007082F01AtanP1 * (q11EdgeS003G007082F01AtanDown ^ 2)) = q11EdgeS003G007082F01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G007082F01AtanDown ^ 2) 1 q11EdgeS003G007082F01AtanP1 q11EdgeS003G007082F01AtanP2 q11EdgeS003G007082F01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_9a416584042c08a7 : q11EdgeS003G007082F01AtanP3 = N3.frac (979142666547209705796965152740347759260173376348301219405124841) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G007082F01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G007082F01AtanP3_exact : (q11EdgeS003G007082F01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G007082F01AtanP3 := by
  have hBridge1 : q11EdgeS003G007082F01AtanP3 = N3.frac (979142666547209705796965152740347759260173376348301219405124841) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_9a416584042c08a7
  have hBridge2 : q11EdgeS003G007082F01AtanP2 = N3.frac (986046320942933350912049582941540145354161) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_832396b7bdd486d4
  have hBridge3 : q11EdgeS003G007082F01AtanDown = N3.frac (31511881109) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (31511881109 : Int) * (31511881109 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (992998651027751069881 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G007082F01AtanDown * q11EdgeS003G007082F01AtanDown) = N3.frac (992998651027751069881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G007082F01AtanDown ^ 2) = (q11EdgeS003G007082F01AtanDown * q11EdgeS003G007082F01AtanDown) := pow_two q11EdgeS003G007082F01AtanDown
  have hBridge10 : (q11EdgeS003G007082F01AtanDown ^ 2) = N3.frac (992998651027751069881) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (986046320942933350912049582941540145354161 : Int) * (992998651027751069881 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (979142666547209705796965152740347759260173376348301219405124841 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G007082F01AtanP2 * (q11EdgeS003G007082F01AtanDown ^ 2)) = N3.frac (979142666547209705796965152740347759260173376348301219405124841) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (979142666547209705796965152740347759260173376348301219405124841 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (979142666547209705796965152740347759260173376348301219405124841 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G007082F01AtanP2 * (q11EdgeS003G007082F01AtanDown ^ 2)) = q11EdgeS003G007082F01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G007082F01AtanDown ^ 2) 2 q11EdgeS003G007082F01AtanP2 q11EdgeS003G007082F01AtanP3 q11EdgeS003G007082F01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_440d2414654e98a7 : q11EdgeS003G007082F01AtanP4 = N3.frac (972287347045094322233313574096307308967644150055449253238161409334938623712120013921) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G007082F01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G007082F01AtanP4_exact : (q11EdgeS003G007082F01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G007082F01AtanP4 := by
  have hBridge1 : q11EdgeS003G007082F01AtanP4 = N3.frac (972287347045094322233313574096307308967644150055449253238161409334938623712120013921) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_440d2414654e98a7
  have hBridge2 : q11EdgeS003G007082F01AtanP3 = N3.frac (979142666547209705796965152740347759260173376348301219405124841) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_9a416584042c08a7
  have hBridge3 : q11EdgeS003G007082F01AtanDown = N3.frac (31511881109) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (31511881109 : Int) * (31511881109 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (992998651027751069881 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G007082F01AtanDown * q11EdgeS003G007082F01AtanDown) = N3.frac (992998651027751069881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G007082F01AtanDown ^ 2) = (q11EdgeS003G007082F01AtanDown * q11EdgeS003G007082F01AtanDown) := pow_two q11EdgeS003G007082F01AtanDown
  have hBridge10 : (q11EdgeS003G007082F01AtanDown ^ 2) = N3.frac (992998651027751069881) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (979142666547209705796965152740347759260173376348301219405124841 : Int) * (992998651027751069881 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (972287347045094322233313574096307308967644150055449253238161409334938623712120013921 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G007082F01AtanP3 * (q11EdgeS003G007082F01AtanDown ^ 2)) = N3.frac (972287347045094322233313574096307308967644150055449253238161409334938623712120013921) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (972287347045094322233313574096307308967644150055449253238161409334938623712120013921 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (972287347045094322233313574096307308967644150055449253238161409334938623712120013921 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G007082F01AtanP3 * (q11EdgeS003G007082F01AtanDown ^ 2)) = q11EdgeS003G007082F01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G007082F01AtanDown ^ 2) 3 q11EdgeS003G007082F01AtanP3 q11EdgeS003G007082F01AtanP4 q11EdgeS003G007082F01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_380c90faa6ffb207 : q11EdgeS003G007082F01AtanP5 = N3.frac (965480024027129512257700197732154718867243339208314834440581283441314343320343113655135226703980363813401) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G007082F01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G007082F01AtanP5_exact : (q11EdgeS003G007082F01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G007082F01AtanP5 := by
  have hBridge1 : q11EdgeS003G007082F01AtanP5 = N3.frac (965480024027129512257700197732154718867243339208314834440581283441314343320343113655135226703980363813401) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_380c90faa6ffb207
  have hBridge2 : q11EdgeS003G007082F01AtanP4 = N3.frac (972287347045094322233313574096307308967644150055449253238161409334938623712120013921) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_440d2414654e98a7
  have hBridge3 : q11EdgeS003G007082F01AtanDown = N3.frac (31511881109) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (31511881109 : Int) * (31511881109 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (992998651027751069881 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G007082F01AtanDown * q11EdgeS003G007082F01AtanDown) = N3.frac (992998651027751069881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G007082F01AtanDown ^ 2) = (q11EdgeS003G007082F01AtanDown * q11EdgeS003G007082F01AtanDown) := pow_two q11EdgeS003G007082F01AtanDown
  have hBridge10 : (q11EdgeS003G007082F01AtanDown ^ 2) = N3.frac (992998651027751069881) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (972287347045094322233313574096307308967644150055449253238161409334938623712120013921 : Int) * (992998651027751069881 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (965480024027129512257700197732154718867243339208314834440581283441314343320343113655135226703980363813401 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G007082F01AtanP4 * (q11EdgeS003G007082F01AtanDown ^ 2)) = N3.frac (965480024027129512257700197732154718867243339208314834440581283441314343320343113655135226703980363813401) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (965480024027129512257700197732154718867243339208314834440581283441314343320343113655135226703980363813401 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (965480024027129512257700197732154718867243339208314834440581283441314343320343113655135226703980363813401 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G007082F01AtanP4 * (q11EdgeS003G007082F01AtanDown ^ 2)) = q11EdgeS003G007082F01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G007082F01AtanDown ^ 2) 4 q11EdgeS003G007082F01AtanP4 q11EdgeS003G007082F01AtanP5 q11EdgeS003G007082F01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_92577b71279a1eb8 : q11EdgeS003G007082F01AtanP6 = N3.frac (958720361453180296689670690844963779426069427246580817650987286299883297323092155220659426655572460607963345099088494795275281) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G007082F01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G007082F01AtanP6_exact : (q11EdgeS003G007082F01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G007082F01AtanP6 := by
  have hBridge1 : q11EdgeS003G007082F01AtanP6 = N3.frac (958720361453180296689670690844963779426069427246580817650987286299883297323092155220659426655572460607963345099088494795275281) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_92577b71279a1eb8
  have hBridge2 : q11EdgeS003G007082F01AtanP5 = N3.frac (965480024027129512257700197732154718867243339208314834440581283441314343320343113655135226703980363813401) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_380c90faa6ffb207
  have hBridge3 : q11EdgeS003G007082F01AtanDown = N3.frac (31511881109) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (31511881109 : Int) * (31511881109 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (992998651027751069881 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G007082F01AtanDown * q11EdgeS003G007082F01AtanDown) = N3.frac (992998651027751069881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G007082F01AtanDown ^ 2) = (q11EdgeS003G007082F01AtanDown * q11EdgeS003G007082F01AtanDown) := pow_two q11EdgeS003G007082F01AtanDown
  have hBridge10 : (q11EdgeS003G007082F01AtanDown ^ 2) = N3.frac (992998651027751069881) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (965480024027129512257700197732154718867243339208314834440581283441314343320343113655135226703980363813401 : Int) * (992998651027751069881 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (958720361453180296689670690844963779426069427246580817650987286299883297323092155220659426655572460607963345099088494795275281 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G007082F01AtanP5 * (q11EdgeS003G007082F01AtanDown ^ 2)) = N3.frac (958720361453180296689670690844963779426069427246580817650987286299883297323092155220659426655572460607963345099088494795275281) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (958720361453180296689670690844963779426069427246580817650987286299883297323092155220659426655572460607963345099088494795275281 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (958720361453180296689670690844963779426069427246580817650987286299883297323092155220659426655572460607963345099088494795275281 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G007082F01AtanP5 * (q11EdgeS003G007082F01AtanDown ^ 2)) = q11EdgeS003G007082F01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G007082F01AtanDown ^ 2) 5 q11EdgeS003G007082F01AtanP5 q11EdgeS003G007082F01AtanP6 q11EdgeS003G007082F01AtanP5_exact hBridge19
def q11EdgeS003G007082F01AtanSeries : QI := ⟨((1080647203642080498286425162429137012736002434081053198032489465010429044145138226624684555997476375098329983642562582310027594374093791363185315180951087731 : Rat) / (45045 * 2 ^ 507)), ((1080647203659246132874929786203695217975084471315302153587216296739112401306794497881667528273096617461064674208545518617721774322550187393806047559874008461 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS003G007082F01AtanShifted : QI := ⟨((1080647203642080498286425162429137012736002434081053198032489465010429044145138226624684555997476375098329983642562582310027594374093791363185315180951087731 : Rat) / (45045 * 2 ^ 507)), ((1080647203659246132874929786203695217975084471315302153587216296739112401306794497881667528273096617461064674208545518617721774322550187393806047559874008461 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS003G007082F01AtanPositive : QI := ⟨((544851497817424582242783929013519569528476515398360516367133046749150038834564659451624833770423110817754395734190110058352882794683587927385078059630453492024625725882471 : Rat) / (859165191650390625 * 2 ^ 507)), ((544851497817751990741221286857518945825117260186838460664811993472051376713072505930078523236239824611901000413366973958983178776812360659275398929542275649870233434931097 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS003G007082F01AtanValue : QI := ⟨((1664153950931 : Rat) / 1099511627776), ((1664153950933 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_83a67cdd8de8e694 : q11EdgeS003G007082F01AtanSeries.lo = N3.frac (1080647203642080498286425162429137012736002434081053198032489465010429044145138226624684555997476375098329983642562582310027594374093791363185315180951087731) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G007082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b63522a65b220e9e : q11EdgeS003G007082F01AtanSeries.hi = N3.frac (1080647203659246132874929786203695217975084471315302153587216296739112401306794497881667528273096617461064674208545518617721774322550187393806047559874008461) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G007082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G007082F01AtanSeries_exact : atser q11EdgeS003G007082F01AtanRatio = q11EdgeS003G007082F01AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G007082F01AtanRatio q11EdgeS003G007082F01AtanDown q11EdgeS003G007082F01AtanUp q11EdgeS003G007082F01AtanH0 q11EdgeS003G007082F01AtanP6 q11EdgeS003G007082F01AtanSeries
    q11EdgeS003G007082F01AtanDown_exact q11EdgeS003G007082F01AtanUp_exact q11EdgeS003G007082F01AtanH0_exact q11EdgeS003G007082F01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G007082F01AtanDown = N3.frac (31511881109) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G007082F01AtanUp = N3.frac (63023762219) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G007082F01AtanH0 = N3.frac (8728238213686834111422805362632466798371897206088749929687470547100171832883903168701295606994606999961827990047282445117) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_829c7a71f52dc298
  have hBridge7 : q11EdgeS003G007082F01AtanP6 = N3.frac (958720361453180296689670690844963779426069427246580817650987286299883297323092155220659426655572460607963345099088494795275281) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_92577b71279a1eb8
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (31511881109 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 31511881109 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G007082F01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (31511881109 : Int) * (8728238213686834111422805362632466798371897206088749929687470547100171832883903168701295606994606999961827990047282445117 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (275043204880730053077761101418521925013685099525037958686743681407159799511308173251983597101878044586976291160678399699069721594753 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G007082F01AtanDown * q11EdgeS003G007082F01AtanH0) = N3.frac (275043204880730053077761101418521925013685099525037958686743681407159799511308173251983597101878044586976291160678399699069721594753) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (31511881109 : Int) * (958720361453180296689670690844963779426069427246580817650987286299883297323092155220659426655572460607963345099088494795275281 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (30211082046890123979226249078268393368685600046573979952577920022352466985820177955563993513350504871012726789392414472258479949798566629 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G007082F01AtanDown * q11EdgeS003G007082F01AtanP6) = N3.frac (30211082046890123979226249078268393368685600046573979952577920022352466985820177955563993513350504871012726789392414472258479949798566629) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (30211082046890123979226249078268393368685600046573979952577920022352466985820177955563993513350504871012726789392414472258479949798566629 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (30211082046890123979226249078268393368685600046573979952577920022352466985820177955563993513350504871012726789392414472258479949798566629 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G007082F01AtanDown * q11EdgeS003G007082F01AtanP6) / (13 : Rat)) = N3.frac (30211082046890123979226249078268393368685600046573979952577920022352466985820177955563993513350504871012726789392414472258479949798566629) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((275043204880730053077761101418521925013685099525037958686743681407159799511308173251983597101878044586976291160678399699069721594753 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (30211082046890123979226249078268393368685600046573979952577920022352466985820177955563993513350504871012726789392414472258479949798566629 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1080647203642080498286425162429137012736002434081053198032489465010429044145138226624684555997476375098329983642562582310027594374093791363185315180951087731 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G007082F01AtanDown * q11EdgeS003G007082F01AtanH0) - ((q11EdgeS003G007082F01AtanDown * q11EdgeS003G007082F01AtanP6) / (13 : Rat))) = N3.frac (1080647203642080498286425162429137012736002434081053198032489465010429044145138226624684555997476375098329983642562582310027594374093791363185315180951087731) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((275043204880730053077761101418521925013685099525037958686743681407159799511308173251983597101878044586976291160678399699069721594753 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (30211082046890123979226249078268393368685600046573979952577920022352466985820177955563993513350504871012726789392414472258479949798566629 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1080647203642080707649223747377696188773908546481019243023697787768110115510123981527280767731309607156805031161561338428224244863526084114451367285017826701 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G007082F01AtanDown * q11EdgeS003G007082F01AtanH0) + ((q11EdgeS003G007082F01AtanDown * q11EdgeS003G007082F01AtanP6) / (13 : Rat))) = N3.frac (1080647203642080707649223747377696188773908546481019243023697787768110115510123981527280767731309607156805031161561338428224244863526084114451367285017826701) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((63023762219 : Int) * 549755813888 - (31511881109 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS003G007082F01AtanUp - q11EdgeS003G007082F01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((1080647203642080707649223747377696188773908546481019243023697787768110115510123981527280767731309607156805031161561338428224244863526084114451367285017826701 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1080647203659246132874929786203695217975084471315302153587216296739112401306794497881667528273096617461064674208545518617721774322550187393806047559874008461 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G007082F01AtanDown * q11EdgeS003G007082F01AtanH0) + ((q11EdgeS003G007082F01AtanDown * q11EdgeS003G007082F01AtanP6) / (13 : Rat))) + (q11EdgeS003G007082F01AtanUp - q11EdgeS003G007082F01AtanDown)) = N3.frac (1080647203659246132874929786203695217975084471315302153587216296739112401306794497881667528273096617461064674208545518617721774322550187393806047559874008461) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G007082F01AtanSeries.lo = N3.frac (1080647203642080498286425162429137012736002434081053198032489465010429044145138226624684555997476375098329983642562582310027594374093791363185315180951087731) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_83a67cdd8de8e694
  have hBridge52 : q11EdgeS003G007082F01AtanSeries.hi = N3.frac (1080647203659246132874929786203695217975084471315302153587216296739112401306794497881667528273096617461064674208545518617721774322550187393806047559874008461) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b63522a65b220e9e
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (1080647203642080498286425162429137012736002434081053198032489465010429044145138226624684555997476375098329983642562582310027594374093791363185315180951087731 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1080647203642080498286425162429137012736002434081053198032489465010429044145138226624684555997476375098329983642562582310027594374093791363185315180951087731 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G007082F01AtanDown * q11EdgeS003G007082F01AtanH0) - ((q11EdgeS003G007082F01AtanDown * q11EdgeS003G007082F01AtanP6) / (13 : Rat))) = q11EdgeS003G007082F01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (1080647203659246132874929786203695217975084471315302153587216296739112401306794497881667528273096617461064674208545518617721774322550187393806047559874008461 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1080647203659246132874929786203695217975084471315302153587216296739112401306794497881667528273096617461064674208545518617721774322550187393806047559874008461 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G007082F01AtanDown * q11EdgeS003G007082F01AtanH0) + ((q11EdgeS003G007082F01AtanDown * q11EdgeS003G007082F01AtanP6) / (13 : Rat))) + (q11EdgeS003G007082F01AtanUp - q11EdgeS003G007082F01AtanDown)) = q11EdgeS003G007082F01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_ce1ec502861b8b83 : q11EdgeS003G007082F01AtanShifted.lo = N3.frac (1080647203642080498286425162429137012736002434081053198032489465010429044145138226624684555997476375098329983642562582310027594374093791363185315180951087731) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G007082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_12f37f67a41a4d1a : q11EdgeS003G007082F01AtanShifted.hi = N3.frac (1080647203659246132874929786203695217975084471315302153587216296739112401306794497881667528273096617461064674208545518617721774322550187393806047559874008461) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G007082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G007082F01AtanShifted_exact : atanS q11EdgeS003G007082F01AtanReduced = q11EdgeS003G007082F01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G007082F01AtanReduced q11EdgeS003G007082F01AtanRatio q11EdgeS003G007082F01AtanIndex q11EdgeS003G007082F01AtanSeries q11EdgeS003G007082F01AtanShifted
    q11EdgeS003G007082F01AtanIndex_exact q11EdgeS003G007082F01AtanRatio_exact q11EdgeS003G007082F01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G007082F01AtanSeries.lo = N3.frac (1080647203642080498286425162429137012736002434081053198032489465010429044145138226624684555997476375098329983642562582310027594374093791363185315180951087731) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_83a67cdd8de8e694
  have hBridge5 : q11EdgeS003G007082F01AtanSeries.hi = N3.frac (1080647203659246132874929786203695217975084471315302153587216296739112401306794497881667528273096617461064674208545518617721774322550187393806047559874008461) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b63522a65b220e9e
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (1080647203642080498286425162429137012736002434081053198032489465010429044145138226624684555997476375098329983642562582310027594374093791363185315180951087731 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1080647203642080498286425162429137012736002434081053198032489465010429044145138226624684555997476375098329983642562582310027594374093791363185315180951087731 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS003G007082F01AtanSeries.lo) = N3.frac (1080647203642080498286425162429137012736002434081053198032489465010429044145138226624684555997476375098329983642562582310027594374093791363185315180951087731) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (1080647203659246132874929786203695217975084471315302153587216296739112401306794497881667528273096617461064674208545518617721774322550187393806047559874008461 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1080647203659246132874929786203695217975084471315302153587216296739112401306794497881667528273096617461064674208545518617721774322550187393806047559874008461 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS003G007082F01AtanSeries.hi) = N3.frac (1080647203659246132874929786203695217975084471315302153587216296739112401306794497881667528273096617461064674208545518617721774322550187393806047559874008461) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS003G007082F01AtanShifted.lo = N3.frac (1080647203642080498286425162429137012736002434081053198032489465010429044145138226624684555997476375098329983642562582310027594374093791363185315180951087731) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ce1ec502861b8b83
  have hBridge17 : q11EdgeS003G007082F01AtanShifted.hi = N3.frac (1080647203659246132874929786203695217975084471315302153587216296739112401306794497881667528273096617461064674208545518617721774322550187393806047559874008461) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_12f37f67a41a4d1a
  have hInt18 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (1080647203642080498286425162429137012736002434081053198032489465010429044145138226624684555997476375098329983642562582310027594374093791363185315180951087731 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1080647203642080498286425162429137012736002434081053198032489465010429044145138226624684555997476375098329983642562582310027594374093791363185315180951087731 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS003G007082F01AtanSeries.lo) = q11EdgeS003G007082F01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (1080647203659246132874929786203695217975084471315302153587216296739112401306794497881667528273096617461064674208545518617721774322550187393806047559874008461 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1080647203659246132874929786203695217975084471315302153587216296739112401306794497881667528273096617461064674208545518617721774322550187393806047559874008461 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS003G007082F01AtanSeries.hi) = q11EdgeS003G007082F01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS003G007082F01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_ac37050c1953f079 : q11EdgeS003G007082F01AtanPositive.lo = N3.frac (544851497817424582242783929013519569528476515398360516367133046749150038834564659451624833770423110817754395734190110058352882794683587927385078059630453492024625725882471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G007082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b4b4fb713e0bb22b : q11EdgeS003G007082F01AtanPositive.hi = N3.frac (544851497817751990741221286857518945825117260186838460664811993472051376713072505930078523236239824611901000413366973958983178776812360659275398929542275649870233434931097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G007082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G007082F01AtanPositive_exact : atanP q11EdgeS003G007082F01AtanMagnitude = q11EdgeS003G007082F01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G007082F01AtanMagnitude q11EdgeS003G007082F01AtanReduced q11EdgeS003G007082F01AtanShifted q11EdgeS003G007082F01AtanPositive
    q11EdgeS003G007082F01AtanReduced_exact q11EdgeS003G007082F01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G007082F01AtanMagnitude = N3.frac (19596955309427643895541) (1123293124350000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1123293124350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1123293124349999999999 rfl
  have hInt7 : (1 : Int) * 1123293124350000000000 < (19596955309427643895541 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18473662185077643895540 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G007082F01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G007082F01AtanShifted.lo = N3.frac (1080647203642080498286425162429137012736002434081053198032489465010429044145138226624684555997476375098329983642562582310027594374093791363185315180951087731) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ce1ec502861b8b83
  have hBridge24 : q11EdgeS003G007082F01AtanShifted.hi = N3.frac (1080647203659246132874929786203695217975084471315302153587216296739112401306794497881667528273096617461064674208545518617721774322550187393806047559874008461) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_12f37f67a41a4d1a
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (1080647203659246132874929786203695217975084471315302153587216296739112401306794497881667528273096617461064674208545518617721774322550187393806047559874008461 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (544851497817424582242783929013519569528476515398360516367133046749150038834564659451624833770423110817754395734190110058352882794683587927385078059630453492024625725882471 : Int) * 100000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G007082F01AtanShifted.hi) = N3.frac (544851497817424582242783929013519569528476515398360516367133046749150038834564659451624833770423110817754395734190110058352882794683587927385078059630453492024625725882471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (1080647203642080498286425162429137012736002434081053198032489465010429044145138226624684555997476375098329983642562582310027594374093791363185315180951087731 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (544851497817751990741221286857518945825117260186838460664811993472051376713072505930078523236239824611901000413366973958983178776812360659275398929542275649870233434931097 : Int) * 200000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G007082F01AtanShifted.lo) = N3.frac (544851497817751990741221286857518945825117260186838460664811993472051376713072505930078523236239824611901000413366973958983178776812360659275398929542275649870233434931097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G007082F01AtanPositive.lo = N3.frac (544851497817424582242783929013519569528476515398360516367133046749150038834564659451624833770423110817754395734190110058352882794683587927385078059630453492024625725882471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ac37050c1953f079
  have hBridge46 : q11EdgeS003G007082F01AtanPositive.hi = N3.frac (544851497817751990741221286857518945825117260186838460664811993472051376713072505930078523236239824611901000413366973958983178776812360659275398929542275649870233434931097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b4b4fb713e0bb22b
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (544851497817424582242783929013519569528476515398360516367133046749150038834564659451624833770423110817754395734190110058352882794683587927385078059630453492024625725882471 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (544851497817424582242783929013519569528476515398360516367133046749150038834564659451624833770423110817754395734190110058352882794683587927385078059630453492024625725882471 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G007082F01AtanShifted.hi) = q11EdgeS003G007082F01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (544851497817751990741221286857518945825117260186838460664811993472051376713072505930078523236239824611901000413366973958983178776812360659275398929542275649870233434931097 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (544851497817751990741221286857518945825117260186838460664811993472051376713072505930078523236239824611901000413366973958983178776812360659275398929542275649870233434931097 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G007082F01AtanShifted.lo) = q11EdgeS003G007082F01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G007082F01AtanValue_exact : atanI q11EdgeS003G007082F01AtanArgument = q11EdgeS003G007082F01AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G007082F01AtanArgument q11EdgeS003G007082F01AtanMagnitude q11EdgeS003G007082F01AtanPositive q11EdgeS003G007082F01AtanValue
    q11EdgeS003G007082F01AtanMagnitude_exact q11EdgeS003G007082F01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G007082F01AtanArgument = N3.frac (19596955309427643895541) (1123293124350000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1123293124350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1123293124349999999999 rfl
  have hInt7 : (0 : Int) * 1123293124350000000000 ≤ (19596955309427643895541 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19596955309427643895541 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G007082F01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G007082F01AtanPositive.lo = N3.frac (544851497817424582242783929013519569528476515398360516367133046749150038834564659451624833770423110817754395734190110058352882794683587927385078059630453492024625725882471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ac37050c1953f079
  have hBridge10 : q11EdgeS003G007082F01AtanPositive.hi = N3.frac (544851497817751990741221286857518945825117260186838460664811993472051376713072505930078523236239824611901000413366973958983178776812360659275398929542275649870233434931097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b4b4fb713e0bb22b
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1664153950931 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (544851497817424582242783929013519569528476515398360516367133046749150038834564659451624833770423110817754395734190110058352882794683587927385078059630453492024625725882471 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 17469301713813250384250278506449663932424596635493059066810118324523016216238124793400853998231857919374578498343064167715674711998057355849791861648465742201263275114496 rfl
  have hInt13 : (544851497817424582242783929013519569528476515398360516367133046749150038834564659451624833770423110817754395734190110058352882794683587927385078059630453492024625725882471 : Int) * 1099511627776 < ((1664153950931 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 342515756715585456975964882366595267248236147905546622188743738306068650920110911643896268337755331433315096029308164832797487693054207121902121041826734257798736724885503 rfl
  have hBridge14 : (rdn q11EdgeS003G007082F01AtanPositive.lo) = N3.frac (1664153950931) 1099511627776 := root129_rdn_cert (1664153950931 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1664153950933 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (544851497817751990741221286857518945825117260186838460664811993472051376713072505930078523236239824611901000413366973958983178776812360659275398929542275649870233434931097 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 17473694348969818448391223481620675816137196309689187753687089940260156592814504349062624731490960152016783151521282858282024392834918053789801317222207210190240871350271 rfl
  have hInt17 : (544851497817751990741221286857518945825117260186838460664811993472051376713072505930078523236239824611901000413366973958983178776812360659275398929542275649870233434931097 : Int) * 1099511627776 ≤ (1664153950933 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 342511364080428888911823937391424255364523548231350493501866766690331510543534532088234497604496229200672891376129946142231138012217346423962111586252992789809759128649728 rfl
  have hBridge18 : (rup q11EdgeS003G007082F01AtanPositive.hi) = N3.frac (1664153950933) 1099511627776 := root129_rup_cert (1664153950933 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G007082F01AtanValue.lo = N3.frac (1664153950931) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G007082F01AtanValue.hi = N3.frac (1664153950933) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1664153950931 : Int) * 1099511627776 = (1664153950931 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G007082F01AtanPositive.lo) = q11EdgeS003G007082F01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1664153950933 : Int) * 1099511627776 = (1664153950933 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G007082F01AtanPositive.hi) = q11EdgeS003G007082F01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G007082F01 : EV := ⟨⟨((474589529057 : Rat) / 274877906944), ((1898358116233 : Rat) / 1099511627776)⟩, ⟨((1493134559835 : Rat) / 1099511627776), ((373283639959 : Rat) / 274877906944)⟩, ⟨((1664153950931 : Rat) / 1099511627776), ((1664153950933 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G007082F01AtU_exact : edge q11EdgeS003G007082F01U q11EdgeS003G007082Y = q11EdgeS003G007082F01 := by
  refine q11Edge082_exact q11EdgeS003G007082F01U q11EdgeS003G007082Y q11EdgeS003G007082F01LogArgument q11EdgeS003G007082F01AtanArgument q11EdgeS003G007082F01LogValue q11EdgeS003G007082F01AtanValue q11EdgeS003G007082F01
    q11EdgeS003G007082F01LogArgument_exact q11EdgeS003G007082F01AtanArgument_exact q11EdgeS003G007082F01LogValue_exact q11EdgeS003G007082F01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G007082F01U = N3.frac (19596955309427643895541) (5048122173231326045000) := rfl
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
  have hInt18 : (0 : Int) * 5048122173231326045000 ≤ (19596955309427643895541 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19596955309427643895541 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G007082F01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1009624434646265209 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1009624434646265208 rfl
  have hInt22 : (0 : Int) * 1009624434646265209 ≤ (224658624870000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 224658624870000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G007082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G007082F01LogValue.lo = N3.frac (1493134559835) (549755813888) := rfl
  have hBridge25 : q11EdgeS003G007082F01LogValue.hi = N3.frac (373283639959) (137438953472) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1493134559835 : Int) * (1099511627776 : Int) = (1493134559835 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G007082F01LogValue.lo) = N3.frac (1493134559835) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (373283639959 : Int) * (274877906944 : Int) = (373283639959 : Int) * 2 * 137438953472 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G007082F01LogValue.hi) = N3.frac (373283639959) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G007082F01AtanValue.lo = N3.frac (1664153950931) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G007082F01AtanValue.hi = N3.frac (1664153950933) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1493134559835 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (393622932059 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G007082F01LogValue.lo) - (1 : Rat)) = N3.frac (393622932059) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5048122173231326045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5550469027901693953532934225920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (19596955309427643895541 : Int) * (393622932059 : Int) * (5550469027901693953532934225920000 : Int) = (7713811008326096795270981136048919 : Int) * 5048122173231326045000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS003G007082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G007082F01LogValue.lo) - (1 : Rat))) = N3.frac (7713811008326096795270981136048919) (5550469027901693953532934225920000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1009624434646265209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8672607856096396802395209728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (224658624870000000 : Int) * (1664153950931 : Int) * (8672607856096396802395209728 : Int) = (2920832329594811845734140625 : Int) * 1009624434646265209 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G007082Y * q11EdgeS003G007082F01AtanValue.lo) = N3.frac (2920832329594811845734140625) (8672607856096396802395209728) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5550469027901693953532934225920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8672607856096396802395209728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5550469027901693953532934225920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((7713811008326096795270981136048919 : Int) * 8672607856096396802395209728 + (2920832329594811845734140625 : Int) * 5550469027901693953532934225920000) * (5550469027901693953532934225920000 : Int) = (9583143699266776376540831136048919 : Int) * 5550469027901693953532934225920000 * 8672607856096396802395209728 := rfl
  have hBridge57 : ((q11EdgeS003G007082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G007082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G007082Y * q11EdgeS003G007082F01AtanValue.lo)) = N3.frac (9583143699266776376540831136048919) (5550469027901693953532934225920000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((373283639959 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (98405733015 : Int) * 274877906944 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G007082F01LogValue.hi) - (1 : Rat)) = N3.frac (98405733015) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5048122173231326045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (277523451395084697676646711296000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (19596955309427643895541 : Int) * (98405733015 : Int) * (277523451395084697676646711296000 : Int) = (385690550417284687529020438997223 : Int) * 5048122173231326045000 * 274877906944 := rfl
  have hBridge67 : (q11EdgeS003G007082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G007082F01LogValue.hi) - (1 : Rat))) = N3.frac (385690550417284687529020438997223) (277523451395084697676646711296000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1009624434646265209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8672607856096396802395209728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (224658624870000000 : Int) * (1664153950933 : Int) * (8672607856096396802395209728 : Int) = (2920832329598322136747734375 : Int) * 1009624434646265209 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G007082Y * q11EdgeS003G007082F01AtanValue.hi) = N3.frac (2920832329598322136747734375) (8672607856096396802395209728) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (277523451395084697676646711296000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8672607856096396802395209728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (277523451395084697676646711296000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((385690550417284687529020438997223 : Int) * 8672607856096396802395209728 + (2920832329598322136747734375 : Int) * 277523451395084697676646711296000) * (277523451395084697676646711296000 : Int) = (479157184964430995904947938997223 : Int) * 277523451395084697676646711296000 * 8672607856096396802395209728 := rfl
  have hBridge77 : ((q11EdgeS003G007082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G007082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G007082Y * q11EdgeS003G007082F01AtanValue.hi)) = N3.frac (479157184964430995904947938997223) (277523451395084697676646711296000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5550469027901693953532934225920000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (1898358116228 : Int) * 5550469027901693953532934225920000 ≤ (9583143699266776376540831136048919 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2813406247633560050171672625414144 rfl
  have hInt80 : (9583143699266776376540831136048919 : Int) * 1099511627776 < ((1898358116228 : Int)+1) * 5550469027901693953532934225920000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2737062780268133903361261600505855 rfl
  have hBridge81 : (rdn ((q11EdgeS003G007082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G007082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G007082Y * q11EdgeS003G007082F01AtanValue.lo))) = N3.frac (1898358116228) 1099511627776 := root129_rdn_cert (1898358116228 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (277523451395084697676646711296000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((1898358116233 : Int)-1) * 277523451395084697676646711296000 < (479157184964430995904947938997223 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 231437903549820664920494516994047 rfl
  have hInt84 : (479157184964430995904947938997223 : Int) * 1099511627776 ≤ (1898358116233 : Int) * 277523451395084697676646711296000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 46085547845264032756152194301952 rfl
  have hBridge85 : (rup ((q11EdgeS003G007082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G007082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G007082Y * q11EdgeS003G007082F01AtanValue.hi))) = N3.frac (1898358116233) 1099511627776 := root129_rup_cert (1898358116233 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G007082F01.g.lo = N3.frac (474589529057) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1898358116228 : Int) * 274877906944 = (474589529057 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G007082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G007082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G007082Y * q11EdgeS003G007082F01AtanValue.lo))) = q11EdgeS003G007082F01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G007082F01.g.hi = N3.frac (1898358116233) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1898358116233 : Int) * 1099511627776 = (1898358116233 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G007082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G007082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G007082Y * q11EdgeS003G007082F01AtanValue.hi))) = q11EdgeS003G007082F01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G007082F01.l.lo = N3.frac (1493134559835) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1493134559835 : Int) * 1099511627776 = (1493134559835 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G007082F01LogValue.lo) = q11EdgeS003G007082F01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G007082F01.l.hi = N3.frac (373283639959) (274877906944) := rfl
  have hInt102 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (373283639959 : Int) * 274877906944 = (373283639959 : Int) * 274877906944 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G007082F01LogValue.hi) = q11EdgeS003G007082F01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G007082F01.a.lo = N3.frac (1664153950931) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1664153950931 : Int) * 1099511627776 = (1664153950931 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G007082F01AtanValue.lo = q11EdgeS003G007082F01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G007082F01.a.hi = N3.frac (1664153950933) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1664153950933 : Int) * 1099511627776 = (1664153950933 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G007082F01AtanValue.hi = q11EdgeS003G007082F01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G007082F01_exact : edge (q11EdgeS003G007082X + frequencyEdge 1) q11EdgeS003G007082Y = q11EdgeS003G007082F01 := by
  rw [q11EdgeS003G007082F01U_exact]
  exact q11EdgeS003G007082F01AtU_exact

end Li2Lean.P0.Q11Data
end
