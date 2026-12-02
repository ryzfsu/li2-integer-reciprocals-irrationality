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
def q11EdgeS003G007082F03U : Rat := ((29693199655890295985541 : Rat) / 5048122173231326045000)
def q11EdgeS003G007082F03LogArgument : Rat := ((882947893247775576490142939318580420481062681 : Rat) / 25483537475869766202967303309095342025000000)
def q11EdgeS003G007082F03AtanArgument : Rat := ((9897733218630098661847 : Rat) / 374431041450000000000)
theorem q11EdgeS003G007082F03U_exact : q11EdgeS003G007082X + frequencyEdge 3 = q11EdgeS003G007082F03U := by
  have hBridge1 : q11EdgeS003G007082X = N3.frac (12024772049580654828041) (5048122173231326045000) := rfl
  have hBridge2 : frequencyEdge 3 = N3.frac (7) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5048122173231326045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5048122173231326045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12024772049580654828041 : Int) * 2 + (7 : Int) * 5048122173231326045000) * (5048122173231326045000 : Int) = (29693199655890295985541 : Int) * 5048122173231326045000 * 2 := rfl
  have hBridge7 : (q11EdgeS003G007082X + frequencyEdge 3) = N3.frac (29693199655890295985541) (5048122173231326045000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G007082F03U = N3.frac (29693199655890295985541) (5048122173231326045000) := rfl
  have hInt9 : (5048122173231326045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5048122173231326045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (29693199655890295985541 : Int) * 5048122173231326045000 = (29693199655890295985541 : Int) * 5048122173231326045000 := rfl
  have hBridge12 : (q11EdgeS003G007082X + frequencyEdge 3) = q11EdgeS003G007082F03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G007082F03LogArgument_exact : q11EdgeS003G007082F03U ^ 2 + q11EdgeS003G007082Y ^ 2 = q11EdgeS003G007082F03LogArgument := by
  have hBridge1 : q11EdgeS003G007082F03U = N3.frac (29693199655890295985541) (5048122173231326045000) := rfl
  have hInt2 : (5048122173231326045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5048122173231326045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25483537475869766202967303309095342025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (29693199655890295985541 : Int) * (29693199655890295985541 : Int) * (25483537475869766202967303309095342025000000 : Int) = (881686105804563591927220439318580420481062681 : Int) * 5048122173231326045000 * 5048122173231326045000 := rfl
  have hBridge6 : (q11EdgeS003G007082F03U * q11EdgeS003G007082F03U) = N3.frac (881686105804563591927220439318580420481062681) (25483537475869766202967303309095342025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082F03U ^ 2) = (q11EdgeS003G007082F03U * q11EdgeS003G007082F03U) := pow_two q11EdgeS003G007082F03U
  have hBridge8 : (q11EdgeS003G007082F03U ^ 2) = N3.frac (881686105804563591927220439318580420481062681) (25483537475869766202967303309095342025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((881686105804563591927220439318580420481062681 : Int) * 1019341499034790648118692132363813681 + (50471497728479382516900000000000000 : Int) * 25483537475869766202967303309095342025000000) * (25483537475869766202967303309095342025000000 : Int) = (882947893247775576490142939318580420481062681 : Int) * 25483537475869766202967303309095342025000000 * 1019341499034790648118692132363813681 := rfl
  have hBridge21 : ((q11EdgeS003G007082F03U ^ 2) + (q11EdgeS003G007082Y ^ 2)) = N3.frac (882947893247775576490142939318580420481062681) (25483537475869766202967303309095342025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G007082F03LogArgument = N3.frac (882947893247775576490142939318580420481062681) (25483537475869766202967303309095342025000000) := rfl
  have hInt23 : (25483537475869766202967303309095342025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25483537475869766202967303309095342025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (882947893247775576490142939318580420481062681 : Int) * 25483537475869766202967303309095342025000000 = (882947893247775576490142939318580420481062681 : Int) * 25483537475869766202967303309095342025000000 := rfl
  have hBridge26 : ((q11EdgeS003G007082F03U ^ 2) + (q11EdgeS003G007082Y ^ 2)) = q11EdgeS003G007082F03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G007082F03AtanArgument_exact : q11EdgeS003G007082F03U / q11EdgeS003G007082Y = q11EdgeS003G007082F03AtanArgument := by
  have hBridge1 : q11EdgeS003G007082F03U = N3.frac (29693199655890295985541) (5048122173231326045000) := rfl
  have hBridge2 : q11EdgeS003G007082Y = N3.frac (224658624870000000) (1009624434646265209) := rfl
  have hInt3 : (5048122173231326045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1009624434646265209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (374431041450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (224658624870000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (29693199655890295985541 : Int) * 1009624434646265209 * (374431041450000000000 : Int) = (9897733218630098661847 : Int) * 5048122173231326045000 * (224658624870000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G007082F03U / q11EdgeS003G007082Y) = N3.frac (9897733218630098661847) (374431041450000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G007082F03AtanArgument = N3.frac (9897733218630098661847) (374431041450000000000) := rfl
  have hInt10 : (374431041450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (374431041450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (9897733218630098661847 : Int) * 374431041450000000000 = (9897733218630098661847 : Int) * 374431041450000000000 := rfl
  have hBridge13 : (q11EdgeS003G007082F03U / q11EdgeS003G007082Y) = q11EdgeS003G007082F03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G007082F03LogK : Int := 5
def q11EdgeS003G007082F03LogDown : Rat := ((1190488511781 : Rat) / 1099511627776)
def q11EdgeS003G007082F03LogUp : Rat := ((595244255891 : Rat) / 549755813888)
def q11EdgeS003G007082F03LogY : Rat := ((90976884005 : Rat) / 2290000139557)
theorem q11EdgeS003G007082F03LogK_exact : logRed q11EdgeS003G007082F03LogArgument = q11EdgeS003G007082F03LogK := by
  have hBridge1 : q11EdgeS003G007082F03LogArgument = N3.frac (882947893247775576490142939318580420481062681) (25483537475869766202967303309095342025000000) := rfl
  have hInt2 : (25483537475869766202967303309095342025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (8381288659727836676328322904276434823847721 : Int) * 882947893247775576490142939318580420481062681 + (-290393010460789331608674268343112239071667816 : Int) * 25483537475869766202967303309095342025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G007082F03LogArgument.num = (882947893247775576490142939318580420481062681 : Int) ∧ q11EdgeS003G007082F03LogArgument.den = (25483537475869766202967303309095342025000000 : Nat) := N3.canonical hInt2 (8381288659727836676328322904276434823847721) (-290393010460789331608674268343112239071667816) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 149 ≤ 882947893247775576490142939318580420481062681 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (882947893247775576490142939318580420481062681 : Nat) < 2 ^ (149 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 882947893247775576490142939318580420481062681 = 149 := N3.log2 hInt5 hInt6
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
  have hInt21 : (882947893247775576490142939318580420481062681 : Int) * 1 * (815473199227832518494953705891050944800000000 : Int) = (882947893247775576490142939318580420481062681 : Int) * 25483537475869766202967303309095342025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS003G007082F03LogArgument / pow2z (5 : Int)) = N3.frac (882947893247775576490142939318580420481062681) (815473199227832518494953705891050944800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (815473199227832518494953705891050944800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 815473199227832518494953705891050944799999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (882947893247775576490142939318580420481062681 : Int) * 3 ≤ (4 : Int) * 815473199227832518494953705891050944800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 613049117168003344509386005608462517756811957 rfl
  have hBridge42 : (q11EdgeS003G007082F03LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (815473199227832518494953705891050944800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 815473199227832518494953705891050944799999999 rfl
  have hInt45 : (2 : Int) * 815473199227832518494953705891050944800000000 ≤ (882947893247775576490142939318580420481062681 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1017897281287661692480521406173639371843188043 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G007082F03LogArgument / pow2z (5 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (149 : Int) - 144 = 5 := rfl
  have he : (Nat.log2 q11EdgeS003G007082F03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G007082F03LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 882947893247775576490142939318580420481062681 : Int) - (Nat.log2 25483537475869766202967303309095342025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G007082F03LogArgument (5) he hBridge42 hBridge46
theorem q11EdgeS003G007082F03LogDown_exact : rdn (q11EdgeS003G007082F03LogArgument / pow2z q11EdgeS003G007082F03LogK) = q11EdgeS003G007082F03LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G007082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS003G007082F03LogK]
  have hBridge8 : pow2z q11EdgeS003G007082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G007082F03LogArgument = N3.frac (882947893247775576490142939318580420481062681) (25483537475869766202967303309095342025000000) := rfl
  have hInt10 : (25483537475869766202967303309095342025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (815473199227832518494953705891050944800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (882947893247775576490142939318580420481062681 : Int) * 1 * (815473199227832518494953705891050944800000000 : Int) = (882947893247775576490142939318580420481062681 : Int) * 25483537475869766202967303309095342025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS003G007082F03LogArgument / pow2z q11EdgeS003G007082F03LogK) = N3.frac (882947893247775576490142939318580420481062681) (815473199227832518494953705891050944800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (815473199227832518494953705891050944800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1190488511781 : Int) * 815473199227832518494953705891050944800000000 ≤ (882947893247775576490142939318580420481062681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 218350100439264744357538563689776679796627456 rfl
  have hInt18 : (882947893247775576490142939318580420481062681 : Int) * 1099511627776 < ((1190488511781 : Int)+1) * 815473199227832518494953705891050944800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 597123098788567774137415142201274265003372543 rfl
  have hBridge19 : (rdn (q11EdgeS003G007082F03LogArgument / pow2z q11EdgeS003G007082F03LogK)) = N3.frac (1190488511781) 1099511627776 := root129_rdn_cert (1190488511781 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G007082F03LogDown = N3.frac (1190488511781) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1190488511781 : Int) * 1099511627776 = (1190488511781 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G007082F03LogArgument / pow2z q11EdgeS003G007082F03LogK)) = q11EdgeS003G007082F03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G007082F03LogUp_exact : rup (q11EdgeS003G007082F03LogArgument / pow2z q11EdgeS003G007082F03LogK) = q11EdgeS003G007082F03LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G007082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS003G007082F03LogK]
  have hBridge8 : pow2z q11EdgeS003G007082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G007082F03LogArgument = N3.frac (882947893247775576490142939318580420481062681) (25483537475869766202967303309095342025000000) := rfl
  have hInt10 : (25483537475869766202967303309095342025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (815473199227832518494953705891050944800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (882947893247775576490142939318580420481062681 : Int) * 1 * (815473199227832518494953705891050944800000000 : Int) = (882947893247775576490142939318580420481062681 : Int) * 25483537475869766202967303309095342025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS003G007082F03LogArgument / pow2z q11EdgeS003G007082F03LogK) = N3.frac (882947893247775576490142939318580420481062681) (815473199227832518494953705891050944800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (815473199227832518494953705891050944800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1190488511782 : Int)-1) * 815473199227832518494953705891050944800000000 < (882947893247775576490142939318580420481062681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 218350100439264744357538563689776679796627455 rfl
  have hInt18 : (882947893247775576490142939318580420481062681 : Int) * 1099511627776 ≤ (1190488511782 : Int) * 815473199227832518494953705891050944800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 597123098788567774137415142201274265003372544 rfl
  have hBridge19 : (rup (q11EdgeS003G007082F03LogArgument / pow2z q11EdgeS003G007082F03LogK)) = N3.frac (1190488511782) 1099511627776 := root129_rup_cert (1190488511782 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G007082F03LogUp = N3.frac (595244255891) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1190488511782 : Int) * 549755813888 = (595244255891 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G007082F03LogArgument / pow2z q11EdgeS003G007082F03LogK)) = q11EdgeS003G007082F03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G007082F03LogY_exact : logCoordinate q11EdgeS003G007082F03LogDown = q11EdgeS003G007082F03LogY := by
  have hBridge1 : q11EdgeS003G007082F03LogDown = N3.frac (1190488511781) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1190488511781 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (90976884005 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G007082F03LogDown - (1 : Rat)) = N3.frac (90976884005) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1190488511781 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2290000139557 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G007082F03LogDown + (1 : Rat)) = N3.frac (2290000139557) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2290000139557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2290000139557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (90976884005 : Int) * 1099511627776 * (2290000139557 : Int) = (90976884005 : Int) * 1099511627776 * (2290000139557 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G007082F03LogDown - (1 : Rat)) / (q11EdgeS003G007082F03LogDown + (1 : Rat))) = N3.frac (90976884005) (2290000139557) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G007082F03LogDown = ((q11EdgeS003G007082F03LogDown - (1 : Rat)) / (q11EdgeS003G007082F03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G007082F03LogDown = N3.frac (90976884005) (2290000139557) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G007082F03LogY = N3.frac (90976884005) (2290000139557) := rfl
  have hInt23 : (2290000139557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2290000139557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (90976884005 : Int) * 2290000139557 = (90976884005 : Int) * 2290000139557 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G007082F03LogDown = q11EdgeS003G007082F03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G007082F03LogH0 : Rat := ((392842912517892568276591623382923181767493354619432356448246841656909675093274044712389727172028169039801311340314054745561476 : Rat) / 392636150070038754680109715651900302535803642301220256675851864225294984788850722839043703678711509780107441010619584837968651)
def q11EdgeS003G007082F03LogH1 : Rat := ((24980984456223742674237832033486908978763436003801793154234264678527278378668933411619157874999546913 : Rat) / 74871970827032348478969582236752305006500206443502945493080363812844695254429036242632476048926500099)
def q11EdgeS003G007082F03LogH2 : Rat := ((14293486621563348493676128337834602966019449131532046029643955197862025775776 : Rat) / 71386855419757118159530801214525906278960572103527966758970646506913693593255)
def q11EdgeS003G007082F03LogH3 : Rat := ((2725905009697640751169091477740589943950169297388799 : Rat) / 19057909919031885340933130967317146169090014992750693)
def q11EdgeS003G007082F03LogH4 : Rat := ((57759598171691207261278964 : Rat) / 519165963277936868139468651)
def q11EdgeS003G007082F03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G007082F03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G007082F03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G007082F03LogP1 : Rat := ((8276793423259224840025 : Rat) / 5244100639171079476156249)
def q11EdgeS003G007082F03LogP2 : Rat := ((68505309371307157831061491828835986842000625 : Rat) / 27500591513754524301490809476648118570115461750001)
def q11EdgeS003G007082F03LogP3 : Rat := ((567004294062773626711592931991372278834853166532969991966575015625 : Rat) / 144215869534862864968749093362678598543354691118238316684789184862451906249)
def q11EdgeS003G007082F03LogP4 : Rat := ((4692977412058504300126280048051578114813218975591994247654184755216783177947552500390625 : Rat) / 756282533606387358373430123603558636429295014580837833263438018311562578327566022652853293423500001)
def q11EdgeS003G007082F03LogP5 : Rat := ((38842804579629925601384217054310435238211309340399863292141118648924012221146205577678895335613423515634765625 : Rat) / 3966021717879179340203128440928285884200036790921416734099513780053484694836875988273168724027388987677852939501207927656249)
def q11EdgeS003G007082F03LogP6 : Rat := ((321493869485624267794793112248842519764358302744153506117403681252714061700246407053146366582720135778912474191229479580468994140625 : Rat) / 20798217025696587020673901007099978598470199657508253608568482384159841135003425713053370191861168130240880383806965874324604350817712224533885250001)
theorem q11EdgeS003G007082F03LogH6_exact : hsum (q11EdgeS003G007082F03LogY ^ 2) 6 0 = q11EdgeS003G007082F03LogH6 := by
  have hBridge1 : q11EdgeS003G007082F03LogY = N3.frac (90976884005) (2290000139557) := rfl
  have hInt2 : (2290000139557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2290000139557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5244100639171079476156249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (90976884005 : Int) * (90976884005 : Int) * (5244100639171079476156249 : Int) = (8276793423259224840025 : Int) * 2290000139557 * 2290000139557 := rfl
  have hBridge6 : (q11EdgeS003G007082F03LogY * q11EdgeS003G007082F03LogY) = N3.frac (8276793423259224840025) (5244100639171079476156249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082F03LogY ^ 2) = (q11EdgeS003G007082F03LogY * q11EdgeS003G007082F03LogY) := pow_two q11EdgeS003G007082F03LogY
  have hBridge8 : (q11EdgeS003G007082F03LogY ^ 2) = N3.frac (8276793423259224840025) (5244100639171079476156249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G007082F03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G007082F03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G007082F03LogH5_exact : hsum (q11EdgeS003G007082F03LogY ^ 2) 5 1 = q11EdgeS003G007082F03LogH5 := by
  have hBridge1 : q11EdgeS003G007082F03LogY = N3.frac (90976884005) (2290000139557) := rfl
  have hInt2 : (2290000139557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2290000139557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5244100639171079476156249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (90976884005 : Int) * (90976884005 : Int) * (5244100639171079476156249 : Int) = (8276793423259224840025 : Int) * 2290000139557 * 2290000139557 := rfl
  have hBridge6 : (q11EdgeS003G007082F03LogY * q11EdgeS003G007082F03LogY) = N3.frac (8276793423259224840025) (5244100639171079476156249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082F03LogY ^ 2) = (q11EdgeS003G007082F03LogY * q11EdgeS003G007082F03LogY) := pow_two q11EdgeS003G007082F03LogY
  have hBridge8 : (q11EdgeS003G007082F03LogY ^ 2) = N3.frac (8276793423259224840025) (5244100639171079476156249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G007082F03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G007082F03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5244100639171079476156249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8276793423259224840025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5244100639171079476156249 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G007082F03LogY ^ 2) * q11EdgeS003G007082F03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G007082F03LogY ^ 2) * q11EdgeS003G007082F03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G007082F03LogY ^ 2) * q11EdgeS003G007082F03LogH6)) = q11EdgeS003G007082F03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G007082F03LogY ^ 2) 5 0 q11EdgeS003G007082F03LogH6 q11EdgeS003G007082F03LogH5 q11EdgeS003G007082F03LogH6_exact hBridge32
theorem q11EdgeS003G007082F03LogH4_exact : hsum (q11EdgeS003G007082F03LogY ^ 2) 4 2 = q11EdgeS003G007082F03LogH4 := by
  have hBridge1 : q11EdgeS003G007082F03LogY = N3.frac (90976884005) (2290000139557) := rfl
  have hInt2 : (2290000139557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2290000139557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5244100639171079476156249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (90976884005 : Int) * (90976884005 : Int) * (5244100639171079476156249 : Int) = (8276793423259224840025 : Int) * 2290000139557 * 2290000139557 := rfl
  have hBridge6 : (q11EdgeS003G007082F03LogY * q11EdgeS003G007082F03LogY) = N3.frac (8276793423259224840025) (5244100639171079476156249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082F03LogY ^ 2) = (q11EdgeS003G007082F03LogY * q11EdgeS003G007082F03LogY) := pow_two q11EdgeS003G007082F03LogY
  have hBridge8 : (q11EdgeS003G007082F03LogY ^ 2) = N3.frac (8276793423259224840025) (5244100639171079476156249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G007082F03LogH4 = N3.frac (57759598171691207261278964) (519165963277936868139468651) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G007082F03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5244100639171079476156249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (57685107030881874237718739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8276793423259224840025 : Int) * (1 : Int) * (57685107030881874237718739 : Int) = (8276793423259224840025 : Int) * 5244100639171079476156249 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G007082F03LogY ^ 2) * q11EdgeS003G007082F03LogH5) = N3.frac (8276793423259224840025) (57685107030881874237718739) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (57685107030881874237718739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (519165963277936868139468651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 57685107030881874237718739 + (8276793423259224840025 : Int) * 9) * (519165963277936868139468651 : Int) = (57759598171691207261278964 : Int) * 9 * 57685107030881874237718739 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G007082F03LogY ^ 2) * q11EdgeS003G007082F03LogH5)) = N3.frac (57759598171691207261278964) (519165963277936868139468651) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (519165963277936868139468651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (519165963277936868139468651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (57759598171691207261278964 : Int) * 519165963277936868139468651 = (57759598171691207261278964 : Int) * 519165963277936868139468651 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G007082F03LogY ^ 2) * q11EdgeS003G007082F03LogH5)) = q11EdgeS003G007082F03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G007082F03LogY ^ 2) 4 1 q11EdgeS003G007082F03LogH5 q11EdgeS003G007082F03LogH4 q11EdgeS003G007082F03LogH5_exact hBridge32
theorem q11EdgeS003G007082F03LogH3_exact : hsum (q11EdgeS003G007082F03LogY ^ 2) 3 3 = q11EdgeS003G007082F03LogH3 := by
  have hBridge1 : q11EdgeS003G007082F03LogY = N3.frac (90976884005) (2290000139557) := rfl
  have hInt2 : (2290000139557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2290000139557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5244100639171079476156249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (90976884005 : Int) * (90976884005 : Int) * (5244100639171079476156249 : Int) = (8276793423259224840025 : Int) * 2290000139557 * 2290000139557 := rfl
  have hBridge6 : (q11EdgeS003G007082F03LogY * q11EdgeS003G007082F03LogY) = N3.frac (8276793423259224840025) (5244100639171079476156249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082F03LogY ^ 2) = (q11EdgeS003G007082F03LogY * q11EdgeS003G007082F03LogY) := pow_two q11EdgeS003G007082F03LogY
  have hBridge8 : (q11EdgeS003G007082F03LogY ^ 2) = N3.frac (8276793423259224840025) (5244100639171079476156249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G007082F03LogH3 = N3.frac (2725905009697640751169091477740589943950169297388799) (19057909919031885340933130967317146169090014992750693) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G007082F03LogH4 = N3.frac (57759598171691207261278964) (519165963277936868139468651) := rfl
  have hInt19 : (5244100639171079476156249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (519165963277936868139468651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2722558559861697905847590138188163738441430713250099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8276793423259224840025 : Int) * (57759598171691207261278964 : Int) * (2722558559861697905847590138188163738441430713250099 : Int) = (478064262277549331643048507489457929819797734100 : Int) * 5244100639171079476156249 * 519165963277936868139468651 := rfl
  have hBridge23 : ((q11EdgeS003G007082F03LogY ^ 2) * q11EdgeS003G007082F03LogH4) = N3.frac (478064262277549331643048507489457929819797734100) (2722558559861697905847590138188163738441430713250099) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2722558559861697905847590138188163738441430713250099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (19057909919031885340933130967317146169090014992750693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2722558559861697905847590138188163738441430713250099 + (478064262277549331643048507489457929819797734100 : Int) * 7) * (19057909919031885340933130967317146169090014992750693 : Int) = (2725905009697640751169091477740589943950169297388799 : Int) * 7 * 2722558559861697905847590138188163738441430713250099 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G007082F03LogY ^ 2) * q11EdgeS003G007082F03LogH4)) = N3.frac (2725905009697640751169091477740589943950169297388799) (19057909919031885340933130967317146169090014992750693) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (19057909919031885340933130967317146169090014992750693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19057909919031885340933130967317146169090014992750693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2725905009697640751169091477740589943950169297388799 : Int) * 19057909919031885340933130967317146169090014992750693 = (2725905009697640751169091477740589943950169297388799 : Int) * 19057909919031885340933130967317146169090014992750693 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G007082F03LogY ^ 2) * q11EdgeS003G007082F03LogH4)) = q11EdgeS003G007082F03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G007082F03LogY ^ 2) 3 2 q11EdgeS003G007082F03LogH4 q11EdgeS003G007082F03LogH3 q11EdgeS003G007082F03LogH4_exact hBridge32
theorem q11EdgeS003G007082F03LogH2_exact : hsum (q11EdgeS003G007082F03LogY ^ 2) 2 4 = q11EdgeS003G007082F03LogH2 := by
  have hBridge1 : q11EdgeS003G007082F03LogY = N3.frac (90976884005) (2290000139557) := rfl
  have hInt2 : (2290000139557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2290000139557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5244100639171079476156249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (90976884005 : Int) * (90976884005 : Int) * (5244100639171079476156249 : Int) = (8276793423259224840025 : Int) * 2290000139557 * 2290000139557 := rfl
  have hBridge6 : (q11EdgeS003G007082F03LogY * q11EdgeS003G007082F03LogY) = N3.frac (8276793423259224840025) (5244100639171079476156249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082F03LogY ^ 2) = (q11EdgeS003G007082F03LogY * q11EdgeS003G007082F03LogY) := pow_two q11EdgeS003G007082F03LogY
  have hBridge8 : (q11EdgeS003G007082F03LogY ^ 2) = N3.frac (8276793423259224840025) (5244100639171079476156249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G007082F03LogH2 = N3.frac (14293486621563348493676128337834602966019449131532046029643955197862025775776) (71386855419757118159530801214525906278960572103527966758970646506913693593255) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G007082F03LogH3 = N3.frac (2725905009697640751169091477740589943950169297388799) (19057909919031885340933130967317146169090014992750693) := rfl
  have hInt19 : (5244100639171079476156249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (19057909919031885340933130967317146169090014992750693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14277371083951423631906160242905181255792114420705593351794129301382738718651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8276793423259224840025 : Int) * (2725905009697640751169091477740589943950169297388799 : Int) * (14277371083951423631906160242905181255792114420705593351794129301382738718651 : Int) = (3223107522384972353993618985884342045466942165290535569965179295857411425 : Int) * 5244100639171079476156249 * 19057909919031885340933130967317146169090014992750693 := rfl
  have hBridge23 : ((q11EdgeS003G007082F03LogY ^ 2) * q11EdgeS003G007082F03LogH3) = N3.frac (3223107522384972353993618985884342045466942165290535569965179295857411425) (14277371083951423631906160242905181255792114420705593351794129301382738718651) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14277371083951423631906160242905181255792114420705593351794129301382738718651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (71386855419757118159530801214525906278960572103527966758970646506913693593255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 14277371083951423631906160242905181255792114420705593351794129301382738718651 + (3223107522384972353993618985884342045466942165290535569965179295857411425 : Int) * 5) * (71386855419757118159530801214525906278960572103527966758970646506913693593255 : Int) = (14293486621563348493676128337834602966019449131532046029643955197862025775776 : Int) * 5 * 14277371083951423631906160242905181255792114420705593351794129301382738718651 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G007082F03LogY ^ 2) * q11EdgeS003G007082F03LogH3)) = N3.frac (14293486621563348493676128337834602966019449131532046029643955197862025775776) (71386855419757118159530801214525906278960572103527966758970646506913693593255) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (71386855419757118159530801214525906278960572103527966758970646506913693593255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (71386855419757118159530801214525906278960572103527966758970646506913693593255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (14293486621563348493676128337834602966019449131532046029643955197862025775776 : Int) * 71386855419757118159530801214525906278960572103527966758970646506913693593255 = (14293486621563348493676128337834602966019449131532046029643955197862025775776 : Int) * 71386855419757118159530801214525906278960572103527966758970646506913693593255 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G007082F03LogY ^ 2) * q11EdgeS003G007082F03LogH3)) = q11EdgeS003G007082F03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G007082F03LogY ^ 2) 2 3 q11EdgeS003G007082F03LogH3 q11EdgeS003G007082F03LogH2 q11EdgeS003G007082F03LogH3_exact hBridge32
theorem q11EdgeS003G007082F03LogH1_exact : hsum (q11EdgeS003G007082F03LogY ^ 2) 1 5 = q11EdgeS003G007082F03LogH1 := by
  have hBridge1 : q11EdgeS003G007082F03LogY = N3.frac (90976884005) (2290000139557) := rfl
  have hInt2 : (2290000139557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2290000139557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5244100639171079476156249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (90976884005 : Int) * (90976884005 : Int) * (5244100639171079476156249 : Int) = (8276793423259224840025 : Int) * 2290000139557 * 2290000139557 := rfl
  have hBridge6 : (q11EdgeS003G007082F03LogY * q11EdgeS003G007082F03LogY) = N3.frac (8276793423259224840025) (5244100639171079476156249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082F03LogY ^ 2) = (q11EdgeS003G007082F03LogY * q11EdgeS003G007082F03LogY) := pow_two q11EdgeS003G007082F03LogY
  have hBridge8 : (q11EdgeS003G007082F03LogY ^ 2) = N3.frac (8276793423259224840025) (5244100639171079476156249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G007082F03LogH1 = N3.frac (24980984456223742674237832033486908978763436003801793154234264678527278378668933411619157874999546913) (74871970827032348478969582236752305006500206443502945493080363812844695254429036242632476048926500099) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G007082F03LogH2 = N3.frac (14293486621563348493676128337834602966019449131532046029643955197862025775776) (71386855419757118159530801214525906278960572103527966758970646506913693593255) := rfl
  have hInt19 : (5244100639171079476156249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (71386855419757118159530801214525906278960572103527966758970646506913693593255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (74871970827032348478969582236752305006500206443502945493080363812844695254429036242632476048926500099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8276793423259224840025 : Int) * (14293486621563348493676128337834602966019449131532046029643955197862025775776 : Int) * (74871970827032348478969582236752305006500206443502945493080363812844695254429036242632476048926500099 : Int) = (23660847212959847914637954569473976596700522634144656540810074245713293859254664074999192024046880 : Int) * 5244100639171079476156249 * 71386855419757118159530801214525906278960572103527966758970646506913693593255 := rfl
  have hBridge23 : ((q11EdgeS003G007082F03LogY ^ 2) * q11EdgeS003G007082F03LogH2) = N3.frac (23660847212959847914637954569473976596700522634144656540810074245713293859254664074999192024046880) (74871970827032348478969582236752305006500206443502945493080363812844695254429036242632476048926500099) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (74871970827032348478969582236752305006500206443502945493080363812844695254429036242632476048926500099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (74871970827032348478969582236752305006500206443502945493080363812844695254429036242632476048926500099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 74871970827032348478969582236752305006500206443502945493080363812844695254429036242632476048926500099 + (23660847212959847914637954569473976596700522634144656540810074245713293859254664074999192024046880 : Int) * 3) * (74871970827032348478969582236752305006500206443502945493080363812844695254429036242632476048926500099 : Int) = (24980984456223742674237832033486908978763436003801793154234264678527278378668933411619157874999546913 : Int) * 3 * 74871970827032348478969582236752305006500206443502945493080363812844695254429036242632476048926500099 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G007082F03LogY ^ 2) * q11EdgeS003G007082F03LogH2)) = N3.frac (24980984456223742674237832033486908978763436003801793154234264678527278378668933411619157874999546913) (74871970827032348478969582236752305006500206443502945493080363812844695254429036242632476048926500099) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (74871970827032348478969582236752305006500206443502945493080363812844695254429036242632476048926500099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (74871970827032348478969582236752305006500206443502945493080363812844695254429036242632476048926500099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (24980984456223742674237832033486908978763436003801793154234264678527278378668933411619157874999546913 : Int) * 74871970827032348478969582236752305006500206443502945493080363812844695254429036242632476048926500099 = (24980984456223742674237832033486908978763436003801793154234264678527278378668933411619157874999546913 : Int) * 74871970827032348478969582236752305006500206443502945493080363812844695254429036242632476048926500099 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G007082F03LogY ^ 2) * q11EdgeS003G007082F03LogH2)) = q11EdgeS003G007082F03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G007082F03LogY ^ 2) 1 4 q11EdgeS003G007082F03LogH2 q11EdgeS003G007082F03LogH1 q11EdgeS003G007082F03LogH2_exact hBridge32
theorem q11EdgeS003G007082F03LogH0_exact : hsum (q11EdgeS003G007082F03LogY ^ 2) 0 6 = q11EdgeS003G007082F03LogH0 := by
  have hBridge1 : q11EdgeS003G007082F03LogY = N3.frac (90976884005) (2290000139557) := rfl
  have hInt2 : (2290000139557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2290000139557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5244100639171079476156249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (90976884005 : Int) * (90976884005 : Int) * (5244100639171079476156249 : Int) = (8276793423259224840025 : Int) * 2290000139557 * 2290000139557 := rfl
  have hBridge6 : (q11EdgeS003G007082F03LogY * q11EdgeS003G007082F03LogY) = N3.frac (8276793423259224840025) (5244100639171079476156249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082F03LogY ^ 2) = (q11EdgeS003G007082F03LogY * q11EdgeS003G007082F03LogY) := pow_two q11EdgeS003G007082F03LogY
  have hBridge8 : (q11EdgeS003G007082F03LogY ^ 2) = N3.frac (8276793423259224840025) (5244100639171079476156249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G007082F03LogH0 = N3.frac (392842912517892568276591623382923181767493354619432356448246841656909675093274044712389727172028169039801311340314054745561476) (392636150070038754680109715651900302535803642301220256675851864225294984788850722839043703678711509780107441010619584837968651) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G007082F03LogH1 = N3.frac (24980984456223742674237832033486908978763436003801793154234264678527278378668933411619157874999546913) (74871970827032348478969582236752305006500206443502945493080363812844695254429036242632476048926500099) := rfl
  have hInt19 : (5244100639171079476156249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (74871970827032348478969582236752305006500206443502945493080363812844695254429036242632476048926500099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (392636150070038754680109715651900302535803642301220256675851864225294984788850722839043703678711509780107441010619584837968651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8276793423259224840025 : Int) * (24980984456223742674237832033486908978763436003801793154234264678527278378668933411619157874999546913 : Int) * (392636150070038754680109715651900302535803642301220256675851864225294984788850722839043703678711509780107441010619584837968651 : Int) = (206762447853813596481907731022879231689712318212099772394977431614690304423321873346023493316659259693870329694469907592825 : Int) * 5244100639171079476156249 * 74871970827032348478969582236752305006500206443502945493080363812844695254429036242632476048926500099 := rfl
  have hBridge23 : ((q11EdgeS003G007082F03LogY ^ 2) * q11EdgeS003G007082F03LogH1) = N3.frac (206762447853813596481907731022879231689712318212099772394977431614690304423321873346023493316659259693870329694469907592825) (392636150070038754680109715651900302535803642301220256675851864225294984788850722839043703678711509780107441010619584837968651) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (392636150070038754680109715651900302535803642301220256675851864225294984788850722839043703678711509780107441010619584837968651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (392636150070038754680109715651900302535803642301220256675851864225294984788850722839043703678711509780107441010619584837968651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 392636150070038754680109715651900302535803642301220256675851864225294984788850722839043703678711509780107441010619584837968651 + (206762447853813596481907731022879231689712318212099772394977431614690304423321873346023493316659259693870329694469907592825 : Int) * 1) * (392636150070038754680109715651900302535803642301220256675851864225294984788850722839043703678711509780107441010619584837968651 : Int) = (392842912517892568276591623382923181767493354619432356448246841656909675093274044712389727172028169039801311340314054745561476 : Int) * 1 * 392636150070038754680109715651900302535803642301220256675851864225294984788850722839043703678711509780107441010619584837968651 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G007082F03LogY ^ 2) * q11EdgeS003G007082F03LogH1)) = N3.frac (392842912517892568276591623382923181767493354619432356448246841656909675093274044712389727172028169039801311340314054745561476) (392636150070038754680109715651900302535803642301220256675851864225294984788850722839043703678711509780107441010619584837968651) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (392636150070038754680109715651900302535803642301220256675851864225294984788850722839043703678711509780107441010619584837968651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (392636150070038754680109715651900302535803642301220256675851864225294984788850722839043703678711509780107441010619584837968651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (392842912517892568276591623382923181767493354619432356448246841656909675093274044712389727172028169039801311340314054745561476 : Int) * 392636150070038754680109715651900302535803642301220256675851864225294984788850722839043703678711509780107441010619584837968651 = (392842912517892568276591623382923181767493354619432356448246841656909675093274044712389727172028169039801311340314054745561476 : Int) * 392636150070038754680109715651900302535803642301220256675851864225294984788850722839043703678711509780107441010619584837968651 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G007082F03LogY ^ 2) * q11EdgeS003G007082F03LogH1)) = q11EdgeS003G007082F03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G007082F03LogY ^ 2) 0 5 q11EdgeS003G007082F03LogH1 q11EdgeS003G007082F03LogH0 q11EdgeS003G007082F03LogH1_exact hBridge32
theorem q11EdgeS003G007082F03LogP0_exact : (q11EdgeS003G007082F03LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G007082F03LogP0 := by
  have hBridge1 : q11EdgeS003G007082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G007082F03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G007082F03LogP1_exact : (q11EdgeS003G007082F03LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G007082F03LogP1 := by
  have hBridge1 : q11EdgeS003G007082F03LogP1 = N3.frac (8276793423259224840025) (5244100639171079476156249) := rfl
  have hBridge2 : q11EdgeS003G007082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G007082F03LogY = N3.frac (90976884005) (2290000139557) := rfl
  have hInt4 : (2290000139557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2290000139557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5244100639171079476156249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (90976884005 : Int) * (90976884005 : Int) * (5244100639171079476156249 : Int) = (8276793423259224840025 : Int) * 2290000139557 * 2290000139557 := rfl
  have hBridge8 : (q11EdgeS003G007082F03LogY * q11EdgeS003G007082F03LogY) = N3.frac (8276793423259224840025) (5244100639171079476156249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G007082F03LogY ^ 2) = (q11EdgeS003G007082F03LogY * q11EdgeS003G007082F03LogY) := pow_two q11EdgeS003G007082F03LogY
  have hBridge10 : (q11EdgeS003G007082F03LogY ^ 2) = N3.frac (8276793423259224840025) (5244100639171079476156249) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5244100639171079476156249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5244100639171079476156249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (8276793423259224840025 : Int) * (5244100639171079476156249 : Int) = (8276793423259224840025 : Int) * 1 * 5244100639171079476156249 := rfl
  have hBridge15 : (q11EdgeS003G007082F03LogP0 * (q11EdgeS003G007082F03LogY ^ 2)) = N3.frac (8276793423259224840025) (5244100639171079476156249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5244100639171079476156249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5244100639171079476156249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8276793423259224840025 : Int) * 5244100639171079476156249 = (8276793423259224840025 : Int) * 5244100639171079476156249 := rfl
  have hBridge19 : (q11EdgeS003G007082F03LogP0 * (q11EdgeS003G007082F03LogY ^ 2)) = q11EdgeS003G007082F03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G007082F03LogY ^ 2) 0 q11EdgeS003G007082F03LogP0 q11EdgeS003G007082F03LogP1 q11EdgeS003G007082F03LogP0_exact hBridge19
theorem q11EdgeS003G007082F03LogP2_exact : (q11EdgeS003G007082F03LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G007082F03LogP2 := by
  have hBridge1 : q11EdgeS003G007082F03LogP2 = N3.frac (68505309371307157831061491828835986842000625) (27500591513754524301490809476648118570115461750001) := rfl
  have hBridge2 : q11EdgeS003G007082F03LogP1 = N3.frac (8276793423259224840025) (5244100639171079476156249) := rfl
  have hBridge3 : q11EdgeS003G007082F03LogY = N3.frac (90976884005) (2290000139557) := rfl
  have hInt4 : (2290000139557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2290000139557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5244100639171079476156249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (90976884005 : Int) * (90976884005 : Int) * (5244100639171079476156249 : Int) = (8276793423259224840025 : Int) * 2290000139557 * 2290000139557 := rfl
  have hBridge8 : (q11EdgeS003G007082F03LogY * q11EdgeS003G007082F03LogY) = N3.frac (8276793423259224840025) (5244100639171079476156249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G007082F03LogY ^ 2) = (q11EdgeS003G007082F03LogY * q11EdgeS003G007082F03LogY) := pow_two q11EdgeS003G007082F03LogY
  have hBridge10 : (q11EdgeS003G007082F03LogY ^ 2) = N3.frac (8276793423259224840025) (5244100639171079476156249) := hBridge9.trans hBridge8
  have hInt11 : (5244100639171079476156249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5244100639171079476156249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (27500591513754524301490809476648118570115461750001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8276793423259224840025 : Int) * (8276793423259224840025 : Int) * (27500591513754524301490809476648118570115461750001 : Int) = (68505309371307157831061491828835986842000625 : Int) * 5244100639171079476156249 * 5244100639171079476156249 := rfl
  have hBridge15 : (q11EdgeS003G007082F03LogP1 * (q11EdgeS003G007082F03LogY ^ 2)) = N3.frac (68505309371307157831061491828835986842000625) (27500591513754524301490809476648118570115461750001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (27500591513754524301490809476648118570115461750001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (27500591513754524301490809476648118570115461750001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (68505309371307157831061491828835986842000625 : Int) * 27500591513754524301490809476648118570115461750001 = (68505309371307157831061491828835986842000625 : Int) * 27500591513754524301490809476648118570115461750001 := rfl
  have hBridge19 : (q11EdgeS003G007082F03LogP1 * (q11EdgeS003G007082F03LogY ^ 2)) = q11EdgeS003G007082F03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G007082F03LogY ^ 2) 1 q11EdgeS003G007082F03LogP1 q11EdgeS003G007082F03LogP2 q11EdgeS003G007082F03LogP1_exact hBridge19
theorem q11EdgeS003G007082F03LogP3_exact : (q11EdgeS003G007082F03LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G007082F03LogP3 := by
  have hBridge1 : q11EdgeS003G007082F03LogP3 = N3.frac (567004294062773626711592931991372278834853166532969991966575015625) (144215869534862864968749093362678598543354691118238316684789184862451906249) := rfl
  have hBridge2 : q11EdgeS003G007082F03LogP2 = N3.frac (68505309371307157831061491828835986842000625) (27500591513754524301490809476648118570115461750001) := rfl
  have hBridge3 : q11EdgeS003G007082F03LogY = N3.frac (90976884005) (2290000139557) := rfl
  have hInt4 : (2290000139557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2290000139557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5244100639171079476156249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (90976884005 : Int) * (90976884005 : Int) * (5244100639171079476156249 : Int) = (8276793423259224840025 : Int) * 2290000139557 * 2290000139557 := rfl
  have hBridge8 : (q11EdgeS003G007082F03LogY * q11EdgeS003G007082F03LogY) = N3.frac (8276793423259224840025) (5244100639171079476156249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G007082F03LogY ^ 2) = (q11EdgeS003G007082F03LogY * q11EdgeS003G007082F03LogY) := pow_two q11EdgeS003G007082F03LogY
  have hBridge10 : (q11EdgeS003G007082F03LogY ^ 2) = N3.frac (8276793423259224840025) (5244100639171079476156249) := hBridge9.trans hBridge8
  have hInt11 : (27500591513754524301490809476648118570115461750001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5244100639171079476156249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (144215869534862864968749093362678598543354691118238316684789184862451906249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (68505309371307157831061491828835986842000625 : Int) * (8276793423259224840025 : Int) * (144215869534862864968749093362678598543354691118238316684789184862451906249 : Int) = (567004294062773626711592931991372278834853166532969991966575015625 : Int) * 27500591513754524301490809476648118570115461750001 * 5244100639171079476156249 := rfl
  have hBridge15 : (q11EdgeS003G007082F03LogP2 * (q11EdgeS003G007082F03LogY ^ 2)) = N3.frac (567004294062773626711592931991372278834853166532969991966575015625) (144215869534862864968749093362678598543354691118238316684789184862451906249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (144215869534862864968749093362678598543354691118238316684789184862451906249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (144215869534862864968749093362678598543354691118238316684789184862451906249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (567004294062773626711592931991372278834853166532969991966575015625 : Int) * 144215869534862864968749093362678598543354691118238316684789184862451906249 = (567004294062773626711592931991372278834853166532969991966575015625 : Int) * 144215869534862864968749093362678598543354691118238316684789184862451906249 := rfl
  have hBridge19 : (q11EdgeS003G007082F03LogP2 * (q11EdgeS003G007082F03LogY ^ 2)) = q11EdgeS003G007082F03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G007082F03LogY ^ 2) 2 q11EdgeS003G007082F03LogP2 q11EdgeS003G007082F03LogP3 q11EdgeS003G007082F03LogP2_exact hBridge19
theorem q11EdgeS003G007082F03LogP4_exact : (q11EdgeS003G007082F03LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G007082F03LogP4 := by
  have hBridge1 : q11EdgeS003G007082F03LogP4 = N3.frac (4692977412058504300126280048051578114813218975591994247654184755216783177947552500390625) (756282533606387358373430123603558636429295014580837833263438018311562578327566022652853293423500001) := rfl
  have hBridge2 : q11EdgeS003G007082F03LogP3 = N3.frac (567004294062773626711592931991372278834853166532969991966575015625) (144215869534862864968749093362678598543354691118238316684789184862451906249) := rfl
  have hBridge3 : q11EdgeS003G007082F03LogY = N3.frac (90976884005) (2290000139557) := rfl
  have hInt4 : (2290000139557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2290000139557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5244100639171079476156249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (90976884005 : Int) * (90976884005 : Int) * (5244100639171079476156249 : Int) = (8276793423259224840025 : Int) * 2290000139557 * 2290000139557 := rfl
  have hBridge8 : (q11EdgeS003G007082F03LogY * q11EdgeS003G007082F03LogY) = N3.frac (8276793423259224840025) (5244100639171079476156249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G007082F03LogY ^ 2) = (q11EdgeS003G007082F03LogY * q11EdgeS003G007082F03LogY) := pow_two q11EdgeS003G007082F03LogY
  have hBridge10 : (q11EdgeS003G007082F03LogY ^ 2) = N3.frac (8276793423259224840025) (5244100639171079476156249) := hBridge9.trans hBridge8
  have hInt11 : (144215869534862864968749093362678598543354691118238316684789184862451906249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5244100639171079476156249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (756282533606387358373430123603558636429295014580837833263438018311562578327566022652853293423500001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (567004294062773626711592931991372278834853166532969991966575015625 : Int) * (8276793423259224840025 : Int) * (756282533606387358373430123603558636429295014580837833263438018311562578327566022652853293423500001 : Int) = (4692977412058504300126280048051578114813218975591994247654184755216783177947552500390625 : Int) * 144215869534862864968749093362678598543354691118238316684789184862451906249 * 5244100639171079476156249 := rfl
  have hBridge15 : (q11EdgeS003G007082F03LogP3 * (q11EdgeS003G007082F03LogY ^ 2)) = N3.frac (4692977412058504300126280048051578114813218975591994247654184755216783177947552500390625) (756282533606387358373430123603558636429295014580837833263438018311562578327566022652853293423500001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (756282533606387358373430123603558636429295014580837833263438018311562578327566022652853293423500001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (756282533606387358373430123603558636429295014580837833263438018311562578327566022652853293423500001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4692977412058504300126280048051578114813218975591994247654184755216783177947552500390625 : Int) * 756282533606387358373430123603558636429295014580837833263438018311562578327566022652853293423500001 = (4692977412058504300126280048051578114813218975591994247654184755216783177947552500390625 : Int) * 756282533606387358373430123603558636429295014580837833263438018311562578327566022652853293423500001 := rfl
  have hBridge19 : (q11EdgeS003G007082F03LogP3 * (q11EdgeS003G007082F03LogY ^ 2)) = q11EdgeS003G007082F03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G007082F03LogY ^ 2) 3 q11EdgeS003G007082F03LogP3 q11EdgeS003G007082F03LogP4 q11EdgeS003G007082F03LogP3_exact hBridge19
theorem q11EdgeS003G007082F03LogP5_exact : (q11EdgeS003G007082F03LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G007082F03LogP5 := by
  have hBridge1 : q11EdgeS003G007082F03LogP5 = N3.frac (38842804579629925601384217054310435238211309340399863292141118648924012221146205577678895335613423515634765625) (3966021717879179340203128440928285884200036790921416734099513780053484694836875988273168724027388987677852939501207927656249) := rfl
  have hBridge2 : q11EdgeS003G007082F03LogP4 = N3.frac (4692977412058504300126280048051578114813218975591994247654184755216783177947552500390625) (756282533606387358373430123603558636429295014580837833263438018311562578327566022652853293423500001) := rfl
  have hBridge3 : q11EdgeS003G007082F03LogY = N3.frac (90976884005) (2290000139557) := rfl
  have hInt4 : (2290000139557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2290000139557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5244100639171079476156249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (90976884005 : Int) * (90976884005 : Int) * (5244100639171079476156249 : Int) = (8276793423259224840025 : Int) * 2290000139557 * 2290000139557 := rfl
  have hBridge8 : (q11EdgeS003G007082F03LogY * q11EdgeS003G007082F03LogY) = N3.frac (8276793423259224840025) (5244100639171079476156249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G007082F03LogY ^ 2) = (q11EdgeS003G007082F03LogY * q11EdgeS003G007082F03LogY) := pow_two q11EdgeS003G007082F03LogY
  have hBridge10 : (q11EdgeS003G007082F03LogY ^ 2) = N3.frac (8276793423259224840025) (5244100639171079476156249) := hBridge9.trans hBridge8
  have hInt11 : (756282533606387358373430123603558636429295014580837833263438018311562578327566022652853293423500001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5244100639171079476156249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3966021717879179340203128440928285884200036790921416734099513780053484694836875988273168724027388987677852939501207927656249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4692977412058504300126280048051578114813218975591994247654184755216783177947552500390625 : Int) * (8276793423259224840025 : Int) * (3966021717879179340203128440928285884200036790921416734099513780053484694836875988273168724027388987677852939501207927656249 : Int) = (38842804579629925601384217054310435238211309340399863292141118648924012221146205577678895335613423515634765625 : Int) * 756282533606387358373430123603558636429295014580837833263438018311562578327566022652853293423500001 * 5244100639171079476156249 := rfl
  have hBridge15 : (q11EdgeS003G007082F03LogP4 * (q11EdgeS003G007082F03LogY ^ 2)) = N3.frac (38842804579629925601384217054310435238211309340399863292141118648924012221146205577678895335613423515634765625) (3966021717879179340203128440928285884200036790921416734099513780053484694836875988273168724027388987677852939501207927656249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3966021717879179340203128440928285884200036790921416734099513780053484694836875988273168724027388987677852939501207927656249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3966021717879179340203128440928285884200036790921416734099513780053484694836875988273168724027388987677852939501207927656249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (38842804579629925601384217054310435238211309340399863292141118648924012221146205577678895335613423515634765625 : Int) * 3966021717879179340203128440928285884200036790921416734099513780053484694836875988273168724027388987677852939501207927656249 = (38842804579629925601384217054310435238211309340399863292141118648924012221146205577678895335613423515634765625 : Int) * 3966021717879179340203128440928285884200036790921416734099513780053484694836875988273168724027388987677852939501207927656249 := rfl
  have hBridge19 : (q11EdgeS003G007082F03LogP4 * (q11EdgeS003G007082F03LogY ^ 2)) = q11EdgeS003G007082F03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G007082F03LogY ^ 2) 4 q11EdgeS003G007082F03LogP4 q11EdgeS003G007082F03LogP5 q11EdgeS003G007082F03LogP4_exact hBridge19
theorem q11EdgeS003G007082F03LogP6_exact : (q11EdgeS003G007082F03LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G007082F03LogP6 := by
  have hBridge1 : q11EdgeS003G007082F03LogP6 = N3.frac (321493869485624267794793112248842519764358302744153506117403681252714061700246407053146366582720135778912474191229479580468994140625) (20798217025696587020673901007099978598470199657508253608568482384159841135003425713053370191861168130240880383806965874324604350817712224533885250001) := rfl
  have hBridge2 : q11EdgeS003G007082F03LogP5 = N3.frac (38842804579629925601384217054310435238211309340399863292141118648924012221146205577678895335613423515634765625) (3966021717879179340203128440928285884200036790921416734099513780053484694836875988273168724027388987677852939501207927656249) := rfl
  have hBridge3 : q11EdgeS003G007082F03LogY = N3.frac (90976884005) (2290000139557) := rfl
  have hInt4 : (2290000139557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2290000139557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5244100639171079476156249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (90976884005 : Int) * (90976884005 : Int) * (5244100639171079476156249 : Int) = (8276793423259224840025 : Int) * 2290000139557 * 2290000139557 := rfl
  have hBridge8 : (q11EdgeS003G007082F03LogY * q11EdgeS003G007082F03LogY) = N3.frac (8276793423259224840025) (5244100639171079476156249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G007082F03LogY ^ 2) = (q11EdgeS003G007082F03LogY * q11EdgeS003G007082F03LogY) := pow_two q11EdgeS003G007082F03LogY
  have hBridge10 : (q11EdgeS003G007082F03LogY ^ 2) = N3.frac (8276793423259224840025) (5244100639171079476156249) := hBridge9.trans hBridge8
  have hInt11 : (3966021717879179340203128440928285884200036790921416734099513780053484694836875988273168724027388987677852939501207927656249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5244100639171079476156249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (20798217025696587020673901007099978598470199657508253608568482384159841135003425713053370191861168130240880383806965874324604350817712224533885250001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (38842804579629925601384217054310435238211309340399863292141118648924012221146205577678895335613423515634765625 : Int) * (8276793423259224840025 : Int) * (20798217025696587020673901007099978598470199657508253608568482384159841135003425713053370191861168130240880383806965874324604350817712224533885250001 : Int) = (321493869485624267794793112248842519764358302744153506117403681252714061700246407053146366582720135778912474191229479580468994140625 : Int) * 3966021717879179340203128440928285884200036790921416734099513780053484694836875988273168724027388987677852939501207927656249 * 5244100639171079476156249 := rfl
  have hBridge15 : (q11EdgeS003G007082F03LogP5 * (q11EdgeS003G007082F03LogY ^ 2)) = N3.frac (321493869485624267794793112248842519764358302744153506117403681252714061700246407053146366582720135778912474191229479580468994140625) (20798217025696587020673901007099978598470199657508253608568482384159841135003425713053370191861168130240880383806965874324604350817712224533885250001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (20798217025696587020673901007099978598470199657508253608568482384159841135003425713053370191861168130240880383806965874324604350817712224533885250001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (20798217025696587020673901007099978598470199657508253608568482384159841135003425713053370191861168130240880383806965874324604350817712224533885250001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (321493869485624267794793112248842519764358302744153506117403681252714061700246407053146366582720135778912474191229479580468994140625 : Int) * 20798217025696587020673901007099978598470199657508253608568482384159841135003425713053370191861168130240880383806965874324604350817712224533885250001 = (321493869485624267794793112248842519764358302744153506117403681252714061700246407053146366582720135778912474191229479580468994140625 : Int) * 20798217025696587020673901007099978598470199657508253608568482384159841135003425713053370191861168130240880383806965874324604350817712224533885250001 := rfl
  have hBridge19 : (q11EdgeS003G007082F03LogP5 * (q11EdgeS003G007082F03LogY ^ 2)) = q11EdgeS003G007082F03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G007082F03LogY ^ 2) 5 q11EdgeS003G007082F03LogP5 q11EdgeS003G007082F03LogP6 q11EdgeS003G007082F03LogP5_exact hBridge19
def q11EdgeS003G007082F03LogPositive : QI := ⟨((487253186633 : Rat) / 137438953472), ((1949012746533 : Rat) / 549755813888)⟩
theorem q11EdgeS003G007082F03LogPositive_exact : logPos q11EdgeS003G007082F03LogArgument q11EdgeS003G007082F03LogK = q11EdgeS003G007082F03LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G007082F03LogArgument q11EdgeS003G007082F03LogK q11EdgeS003G007082F03LogDown q11EdgeS003G007082F03LogUp q11EdgeS003G007082F03LogY q11EdgeS003G007082F03LogH0 q11EdgeS003G007082F03LogP6 q11EdgeS003G007082F03LogPositive
    q11EdgeS003G007082F03LogDown_exact q11EdgeS003G007082F03LogUp_exact q11EdgeS003G007082F03LogY_exact q11EdgeS003G007082F03LogH0_exact q11EdgeS003G007082F03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G007082F03LogDown = N3.frac (1190488511781) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G007082F03LogUp = N3.frac (595244255891) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G007082F03LogY = N3.frac (90976884005) (2290000139557) := rfl
  have hBridge7 : q11EdgeS003G007082F03LogH0 = N3.frac (392842912517892568276591623382923181767493354619432356448246841656909675093274044712389727172028169039801311340314054745561476) (392636150070038754680109715651900302535803642301220256675851864225294984788850722839043703678711509780107441010619584837968651) := rfl
  have hBridge8 : q11EdgeS003G007082F03LogP6 = N3.frac (321493869485624267794793112248842519764358302744153506117403681252714061700246407053146366582720135778912474191229479580468994140625) (20798217025696587020673901007099978598470199657508253608568482384159841135003425713053370191861168130240880383806965874324604350817712224533885250001) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1190488511781 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1190488511780 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G007082F03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2290000139557 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2290000139556 rfl
  have hInt15 : (0 : Int) * 2290000139557 ≤ (90976884005 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 90976884005 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G007082F03LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2290000139557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (392636150070038754680109715651900302535803642301220256675851864225294984788850722839043703678711509780107441010619584837968651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (899136838455511943541849735734923280039240861858943296419096129987784130855960347479050408672671511686388210296772994397985612022391027607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (90976884005 : Int) * (392842912517892568276591623382923181767493354619432356448246841656909675093274044712389727172028169039801311340314054745561476 : Int) * (899136838455511943541849735734923280039240861858943296419096129987784130855960347479050408672671511686388210296772994397985612022391027607 : Int) = (35739624084326674671151018877262848005486773802820428411535966699028273517723030321476263795283203415326536130054642838858166190648591380 : Int) * 2290000139557 * 392636150070038754680109715651900302535803642301220256675851864225294984788850722839043703678711509780107441010619584837968651 := rfl
  have hBridge21 : (q11EdgeS003G007082F03LogY * q11EdgeS003G007082F03LogH0) = N3.frac (35739624084326674671151018877262848005486773802820428411535966699028273517723030321476263795283203415326536130054642838858166190648591380) (899136838455511943541849735734923280039240861858943296419096129987784130855960347479050408672671511686388210296772994397985612022391027607) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (899136838455511943541849735734923280039240861858943296419096129987784130855960347479050408672671511686388210296772994397985612022391027607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (899136838455511943541849735734923280039240861858943296419096129987784130855960347479050408672671511686388210296772994397985612022391027607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (35739624084326674671151018877262848005486773802820428411535966699028273517723030321476263795283203415326536130054642838858166190648591380 : Int) * (899136838455511943541849735734923280039240861858943296419096129987784130855960347479050408672671511686388210296772994397985612022391027607 : Int) = (71479248168653349342302037754525696010973547605640856823071933398056547035446060642952527590566406830653072260109285677716332381297182760 : Int) * 1 * 899136838455511943541849735734923280039240861858943296419096129987784130855960347479050408672671511686388210296772994397985612022391027607 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G007082F03LogY * q11EdgeS003G007082F03LogH0)) = N3.frac (71479248168653349342302037754525696010973547605640856823071933398056547035446060642952527590566406830653072260109285677716332381297182760) (899136838455511943541849735734923280039240861858943296419096129987784130855960347479050408672671511686388210296772994397985612022391027607) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2290000139557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (20798217025696587020673901007099978598470199657508253608568482384159841135003425713053370191861168130240880383806965874324604350817712224533885250001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (47627919891381957732481828150446553838348470482399554366501173510717732285352794160565299975951258883820656830944495575152080486491370381250062141777713834389557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (90976884005 : Int) * (321493869485624267794793112248842519764358302744153506117403681252714061700246407053146366582720135778912474191229479580468994140625 : Int) * (47627919891381957732481828150446553838348470482399554366501173510717732285352794160565299975951258883820656830944495575152080486491370381250062141777713834389557 : Int) = (29248510472512248026179950116035890616113945242013526717957092621088160282735730454392110862883338030135970489543040552128843743430665283203125 : Int) * 2290000139557 * 20798217025696587020673901007099978598470199657508253608568482384159841135003425713053370191861168130240880383806965874324604350817712224533885250001 := rfl
  have hBridge31 : (q11EdgeS003G007082F03LogY * q11EdgeS003G007082F03LogP6) = N3.frac (29248510472512248026179950116035890616113945242013526717957092621088160282735730454392110862883338030135970489543040552128843743430665283203125) (47627919891381957732481828150446553838348470482399554366501173510717732285352794160565299975951258883820656830944495575152080486491370381250062141777713834389557) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2290000139557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2290000139557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5244100639171079476156249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (90976884005 : Int) * (90976884005 : Int) * (5244100639171079476156249 : Int) = (8276793423259224840025 : Int) * 2290000139557 * 2290000139557 := rfl
  have hBridge36 : (q11EdgeS003G007082F03LogY * q11EdgeS003G007082F03LogY) = N3.frac (8276793423259224840025) (5244100639171079476156249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G007082F03LogY ^ 2) = (q11EdgeS003G007082F03LogY * q11EdgeS003G007082F03LogY) := pow_two q11EdgeS003G007082F03LogY
  have hBridge38 : (q11EdgeS003G007082F03LogY ^ 2) = N3.frac (8276793423259224840025) (5244100639171079476156249) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5244100639171079476156249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5244100639171079476156249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5244100639171079476156249 - (8276793423259224840025 : Int) * 1) * (5244100639171079476156249 : Int) = (5235823845747820251316224 : Int) * 1 * 5244100639171079476156249 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G007082F03LogY ^ 2)) = N3.frac (5235823845747820251316224) (5244100639171079476156249) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (47627919891381957732481828150446553838348470482399554366501173510717732285352794160565299975951258883820656830944495575152080486491370381250062141777713834389557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5244100639171079476156249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (47552748478542173153335218619440198142335573008051869781474210460208465304400636949344201298777719187032854308491815267071863413811753069861268353296800501727232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5235823845747820251316224 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (29248510472512248026179950116035890616113945242013526717957092621088160282735730454392110862883338030135970489543040552128843743430665283203125 : Int) * 5244100639171079476156249 * (47552748478542173153335218619440198142335573008051869781474210460208465304400636949344201298777719187032854308491815267071863413811753069861268353296800501727232 : Int) = (29248510472512248026179950116035890616113945242013526717957092621088160282735730454392110862883338030135970489543040552128843743430665283203125 : Int) * 47627919891381957732481828150446553838348470482399554366501173510717732285352794160565299975951258883820656830944495575152080486491370381250062141777713834389557 * (5235823845747820251316224 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G007082F03LogY * q11EdgeS003G007082F03LogP6) / ((1 : Rat) - (q11EdgeS003G007082F03LogY ^ 2))) = N3.frac (29248510472512248026179950116035890616113945242013526717957092621088160282735730454392110862883338030135970489543040552128843743430665283203125) (47552748478542173153335218619440198142335573008051869781474210460208465304400636949344201298777719187032854308491815267071863413811753069861268353296800501727232) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (47552748478542173153335218619440198142335573008051869781474210460208465304400636949344201298777719187032854308491815267071863413811753069861268353296800501727232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (23776374239271086576667609309720099071167786504025934890737105230104232652200318474672100649388859593516427154245907633535931706905876534930634176648400250863616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (29248510472512248026179950116035890616113945242013526717957092621088160282735730454392110862883338030135970489543040552128843743430665283203125 : Int) * (23776374239271086576667609309720099071167786504025934890737105230104232652200318474672100649388859593516427154245907633535931706905876534930634176648400250863616 : Int) = (29248510472512248026179950116035890616113945242013526717957092621088160282735730454392110862883338030135970489543040552128843743430665283203125 : Int) * 1 * 47552748478542173153335218619440198142335573008051869781474210460208465304400636949344201298777719187032854308491815267071863413811753069861268353296800501727232 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G007082F03LogY * q11EdgeS003G007082F03LogP6) / ((1 : Rat) - (q11EdgeS003G007082F03LogY ^ 2)))) = N3.frac (29248510472512248026179950116035890616113945242013526717957092621088160282735730454392110862883338030135970489543040552128843743430665283203125) (23776374239271086576667609309720099071167786504025934890737105230104232652200318474672100649388859593516427154245907633535931706905876534930634176648400250863616) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge60 : (q11EdgeS003G007082F03LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS003G007082F03LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS003G007082F03LogK : Rat) = N3.frac (5) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS003G007082F03LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((595244255891 : Int) * 1099511627776 - (1190488511781 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS003G007082F03LogUp - q11EdgeS003G007082F03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1190488511781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1190488511781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1190488511781 : Int) = (1 : Int) * 1099511627776 * (1190488511781 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G007082F03LogUp - q11EdgeS003G007082F03LogDown) / q11EdgeS003G007082F03LogDown) = N3.frac (1) (1190488511781) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (899136838455511943541849735734923280039240861858943296419096129987784130855960347479050408672671511686388210296772994397985612022391027607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (23776374239271086576667609309720099071167786504025934890737105230104232652200318474672100649388859593516427154245907633535931706905876534930634176648400250863616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (261540116631981952343343702406921089782845651544285283798108157531146559174203503221393107143277455528680698696704983968895248775964641884236975943132402759499776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((71479248168653349342302037754525696010973547605640856823071933398056547035446060642952527590566406830653072260109285677716332381297182760 : Int) * 23776374239271086576667609309720099071167786504025934890737105230104232652200318474672100649388859593516427154245907633535931706905876534930634176648400250863616 - (29248510472512248026179950116035890616113945242013526717957092621088160282735730454392110862883338030135970489543040552128843743430665283203125 : Int) * 899136838455511943541849735734923280039240861858943296419096129987784130855960347479050408672671511686388210296772994397985612022391027607) * (261540116631981952343343702406921089782845651544285283798108157531146559174203503221393107143277455528680698696704983968895248775964641884236975943132402759499776 : Int) = (20791819557642300642428449706658112121648197844806321305005261711136052533547624140741041759819124200826949860230759817526361206874484652608394856047092611493305 : Int) * 899136838455511943541849735734923280039240861858943296419096129987784130855960347479050408672671511686388210296772994397985612022391027607 * 23776374239271086576667609309720099071167786504025934890737105230104232652200318474672100649388859593516427154245907633535931706905876534930634176648400250863616 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G007082F03LogY * q11EdgeS003G007082F03LogH0)) - ((2 : Rat) * ((q11EdgeS003G007082F03LogY * q11EdgeS003G007082F03LogP6) / ((1 : Rat) - (q11EdgeS003G007082F03LogY ^ 2))))) = N3.frac (20791819557642300642428449706658112121648197844806321305005261711136052533547624140741041759819124200826949860230759817526361206874484652608394856047092611493305) (261540116631981952343343702406921089782845651544285283798108157531146559174203503221393107143277455528680698696704983968895248775964641884236975943132402759499776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G007082F03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (261540116631981952343343702406921089782845651544285283798108157531146559174203503221393107143277455528680698696704983968895248775964641884236975943132402759499776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (24942409194181628450712557068531140306744160799435165767489257577051788251324034044398604120567079117649145002050875088586354138943161190437028497994652057600000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((20791819557642300642428449706658112121648197844806321305005261711136052533547624140741041759819124200826949860230759817526361206874484652608394856047092611493305 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 261540116631981952343343702406921089782845651544285283798108157531146559174203503221393107143277455528680698696704983968895248775964641884236975943132402759499776) * (24942409194181628450712557068531140306744160799435165767489257577051788251324034044398604120567079117649145002050875088586354138943161190437028497994652057600000000000000000000 : Int) = (88426665476944928044615827206755412080029350553943443076075171558565396973143315660358446529194244733133007612983922025209637895899922853378838162632062554883865167807792047721 : Int) * 261540116631981952343343702406921089782845651544285283798108157531146559174203503221393107143277455528680698696704983968895248775964641884236975943132402759499776 * 200000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G007082F03LogY * q11EdgeS003G007082F03LogH0)) - ((2 : Rat) * ((q11EdgeS003G007082F03LogY * q11EdgeS003G007082F03LogP6) / ((1 : Rat) - (q11EdgeS003G007082F03LogY ^ 2))))) + ((q11EdgeS003G007082F03LogK : Rat) * L2.lo)) = N3.frac (88426665476944928044615827206755412080029350553943443076075171558565396973143315660358446529194244733133007612983922025209637895899922853378838162632062554883865167807792047721) (24942409194181628450712557068531140306744160799435165767489257577051788251324034044398604120567079117649145002050875088586354138943161190437028497994652057600000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (899136838455511943541849735734923280039240861858943296419096129987784130855960347479050408672671511686388210296772994397985612022391027607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (23776374239271086576667609309720099071167786504025934890737105230104232652200318474672100649388859593516427154245907633535931706905876534930634176648400250863616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (261540116631981952343343702406921089782845651544285283798108157531146559174203503221393107143277455528680698696704983968895248775964641884236975943132402759499776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((71479248168653349342302037754525696010973547605640856823071933398056547035446060642952527590566406830653072260109285677716332381297182760 : Int) * 23776374239271086576667609309720099071167786504025934890737105230104232652200318474672100649388859593516427154245907633535931706905876534930634176648400250863616 + (29248510472512248026179950116035890616113945242013526717957092621088160282735730454392110862883338030135970489543040552128843743430665283203125 : Int) * 899136838455511943541849735734923280039240861858943296419096129987784130855960347479050408672671511686388210296772994397985612022391027607) * (261540116631981952343343702406921089782845651544285283798108157531146559174203503221393107143277455528680698696704983968895248775964641884236975943132402759499776 : Int) = (20791819557642301285895680101927568697607100397595914859512057035433640328603661804680567980005194197453388843664196480517711976821376799442957211521728841962055 : Int) * 899136838455511943541849735734923280039240861858943296419096129987784130855960347479050408672671511686388210296772994397985612022391027607 * 23776374239271086576667609309720099071167786504025934890737105230104232652200318474672100649388859593516427154245907633535931706905876534930634176648400250863616 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G007082F03LogY * q11EdgeS003G007082F03LogH0)) + ((2 : Rat) * ((q11EdgeS003G007082F03LogY * q11EdgeS003G007082F03LogP6) / ((1 : Rat) - (q11EdgeS003G007082F03LogY ^ 2))))) = N3.frac (20791819557642301285895680101927568697607100397595914859512057035433640328603661804680567980005194197453388843664196480517711976821376799442957211521728841962055) (261540116631981952343343702406921089782845651544285283798108157531146559174203503221393107143277455528680698696704983968895248775964641884236975943132402759499776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (261540116631981952343343702406921089782845651544285283798108157531146559174203503221393107143277455528680698696704983968895248775964641884236975943132402759499776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1190488511781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (261540116631981952343343702406921089782845651544285283798108157531146559174203503221393107143277455528680698696704983968895248775964641884236975943132402759499776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((20791819557642301285895680101927568697607100397595914859512057035433640328603661804680567980005194197453388843664196480517711976821376799442957211521728841962055 : Int) * 1190488511781 + (1 : Int) * 261540116631981952343343702406921089782845651544285283798108157531146559174203503221393107143277455528680698696704983968895248775964641884236975943132402759499776) * (261540116631981952343343702406921089782845651544285283798108157531146559174203503221393107143277455528680698696704983968895248775964641884236975943132402759499776 : Int) = (20791819557861992710083143722106037278432856160104008817107137012577872252553326386172287613304838929208599306193272771167858705512596108209660934660339936186951 : Int) * 261540116631981952343343702406921089782845651544285283798108157531146559174203503221393107143277455528680698696704983968895248775964641884236975943132402759499776 * 1190488511781 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G007082F03LogY * q11EdgeS003G007082F03LogH0)) + ((2 : Rat) * ((q11EdgeS003G007082F03LogY * q11EdgeS003G007082F03LogP6) / ((1 : Rat) - (q11EdgeS003G007082F03LogY ^ 2))))) + ((q11EdgeS003G007082F03LogUp - q11EdgeS003G007082F03LogDown) / q11EdgeS003G007082F03LogDown)) = N3.frac (20791819557861992710083143722106037278432856160104008817107137012577872252553326386172287613304838929208599306193272771167858705512596108209660934660339936186951) (261540116631981952343343702406921089782845651544285283798108157531146559174203503221393107143277455528680698696704983968895248775964641884236975943132402759499776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G007082F03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (261540116631981952343343702406921089782845651544285283798108157531146559174203503221393107143277455528680698696704983968895248775964641884236975943132402759499776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (24942409194181628450712557068531140306744160799435165767489257577051788251324034044398604120567079117649145002050875088586354138943161190437028497994652057600000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((20791819557861992710083143722106037278432856160104008817107137012577872252553326386172287613304838929208599306193272771167858705512596108209660934660339936186951 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 261540116631981952343343702406921089782845651544285283798108157531146559174203503221393107143277455528680698696704983968895248775964641884236975943132402759499776) * (24942409194181628450712557068531140306744160799435165767489257577051788251324034044398604120567079117649145002050875088586354138943161190437028497994652057600000000000000000000 : Int) = (88426665476965879512984585846911951512412065476593998969116410682783693609533643403229442875606591787088907326660269779810630193274804252099173390836128882371317758723058276759 : Int) * 261540116631981952343343702406921089782845651544285283798108157531146559174203503221393107143277455528680698696704983968895248775964641884236975943132402759499776 * 100000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G007082F03LogY * q11EdgeS003G007082F03LogH0)) + ((2 : Rat) * ((q11EdgeS003G007082F03LogY * q11EdgeS003G007082F03LogP6) / ((1 : Rat) - (q11EdgeS003G007082F03LogY ^ 2))))) + ((q11EdgeS003G007082F03LogUp - q11EdgeS003G007082F03LogDown) / q11EdgeS003G007082F03LogDown)) + ((q11EdgeS003G007082F03LogK : Rat) * L2.hi)) = N3.frac (88426665476965879512984585846911951512412065476593998969116410682783693609533643403229442875606591787088907326660269779810630193274804252099173390836128882371317758723058276759) (24942409194181628450712557068531140306744160799435165767489257577051788251324034044398604120567079117649145002050875088586354138943161190437028497994652057600000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (24942409194181628450712557068531140306744160799435165767489257577051788251324034044398604120567079117649145002050875088586354138943161190437028497994652057600000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (3898025493064 : Int) * 24942409194181628450712557068531140306744160799435165767489257577051788251324034044398604120567079117649145002050875088586354138943161190437028497994652057600000000000000000000 ≤ (88426665476944928044615827206755412080029350553943443076075171558565396973143315660358446529194244733133007612983922025209637895899922853378838162632062554883865167807792047721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5652072283475235475053807176153604701319938899521233586103671458140200304117004518190851357381409689158680055409699368426749687261717248625194227253800808452827886224981098496 rfl
  have hInt114 : (88426665476944928044615827206755412080029350553943443076075171558565396973143315660358446529194244733133007612983922025209637895899922853378838162632062554883865167807792047721 : Int) * 1099511627776 < ((3898025493064 : Int)+1) * 24942409194181628450712557068531140306744160799435165767489257577051788251324034044398604120567079117649145002050875088586354138943161190437028497994652057600000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19290336910706392975658749892377535605424221899913932181385586118911587947207029526207752763185669428490464946641175720159604451681443941811834270740851249147172113775018901503 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G007082F03LogY * q11EdgeS003G007082F03LogH0)) - ((2 : Rat) * ((q11EdgeS003G007082F03LogY * q11EdgeS003G007082F03LogP6) / ((1 : Rat) - (q11EdgeS003G007082F03LogY ^ 2))))) + ((q11EdgeS003G007082F03LogK : Rat) * L2.lo))) = N3.frac (3898025493064) 1099511627776 := root129_rdn_cert (3898025493064 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (24942409194181628450712557068531140306744160799435165767489257577051788251324034044398604120567079117649145002050875088586354138943161190437028497994652057600000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((3898025493066 : Int)-1) * 24942409194181628450712557068531140306744160799435165767489257577051788251324034044398604120567079117649145002050875088586354138943161190437028497994652057600000000000000000000 < (88426665476965879512984585846911951512412065476593998969116410682783693609533643403229442875606591787088907326660269779810630193274804252099173390836128882371317758723058276759 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3746046179724794887322160857872435204254420489128248383930412120643265519014142896580734236503724874402983945338458551334093950258026213237558567258439203725829064197599657983 rfl
  have hInt118 : (88426665476965879512984585846911951512412065476593998969116410682783693609533643403229442875606591787088907326660269779810630193274804252099173390836128882371317758723058276759 : Int) * 1099511627776 ≤ (3898025493066 : Int) * 24942409194181628450712557068531140306744160799435165767489257577051788251324034044398604120567079117649145002050875088586354138943161190437028497994652057600000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21196363014456833563390396210658705102489740310306917383558845456408522732309891147817869884063354243246161056712416537252260188685134977199469930736212853874170935802400342016 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G007082F03LogY * q11EdgeS003G007082F03LogH0)) + ((2 : Rat) * ((q11EdgeS003G007082F03LogY * q11EdgeS003G007082F03LogP6) / ((1 : Rat) - (q11EdgeS003G007082F03LogY ^ 2))))) + ((q11EdgeS003G007082F03LogUp - q11EdgeS003G007082F03LogDown) / q11EdgeS003G007082F03LogDown)) + ((q11EdgeS003G007082F03LogK : Rat) * L2.hi))) = N3.frac (3898025493066) 1099511627776 := root129_rup_cert (3898025493066 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G007082F03LogPositive.lo = N3.frac (487253186633) (137438953472) := rfl
  have hBridge121 : q11EdgeS003G007082F03LogPositive.hi = N3.frac (1949012746533) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (3898025493064 : Int) * 137438953472 = (487253186633 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G007082F03LogY * q11EdgeS003G007082F03LogH0)) - ((2 : Rat) * ((q11EdgeS003G007082F03LogY * q11EdgeS003G007082F03LogP6) / ((1 : Rat) - (q11EdgeS003G007082F03LogY ^ 2))))) + ((q11EdgeS003G007082F03LogK : Rat) * L2.lo))) = q11EdgeS003G007082F03LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (3898025493066 : Int) * 549755813888 = (1949012746533 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G007082F03LogY * q11EdgeS003G007082F03LogH0)) + ((2 : Rat) * ((q11EdgeS003G007082F03LogY * q11EdgeS003G007082F03LogP6) / ((1 : Rat) - (q11EdgeS003G007082F03LogY ^ 2))))) + ((q11EdgeS003G007082F03LogUp - q11EdgeS003G007082F03LogDown) / q11EdgeS003G007082F03LogDown)) + ((q11EdgeS003G007082F03LogK : Rat) * L2.hi))) = q11EdgeS003G007082F03LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G007082F03LogValue : QI := ⟨((487253186633 : Rat) / 137438953472), ((1949012746533 : Rat) / 549755813888)⟩
theorem q11EdgeS003G007082F03LogValue_exact : logI q11EdgeS003G007082F03LogArgument = q11EdgeS003G007082F03LogValue := by
  refine q11LogI082_exact q11EdgeS003G007082F03LogArgument q11EdgeS003G007082F03LogK q11EdgeS003G007082F03LogPositive q11EdgeS003G007082F03LogValue q11EdgeS003G007082F03LogK_exact q11EdgeS003G007082F03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G007082F03LogArgument = N3.frac (882947893247775576490142939318580420481062681) (25483537475869766202967303309095342025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25483537475869766202967303309095342025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25483537475869766202967303309095342024999999 rfl
  have hInt7 : (0 : Int) * 25483537475869766202967303309095342025000000 < (882947893247775576490142939318580420481062681 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 882947893247775576490142939318580420481062680 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G007082F03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G007082F03LogPositive.lo = N3.frac (487253186633) (137438953472) := rfl
  have hBridge10 : q11EdgeS003G007082F03LogPositive.hi = N3.frac (1949012746533) (549755813888) := rfl
  have hBridge11 : q11EdgeS003G007082F03LogValue.lo = N3.frac (487253186633) (137438953472) := rfl
  have hBridge12 : q11EdgeS003G007082F03LogValue.hi = N3.frac (1949012746533) (549755813888) := rfl
  have hInt13 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (487253186633 : Int) * 137438953472 = (487253186633 : Int) * 137438953472 := rfl
  have hBridge16 : q11EdgeS003G007082F03LogPositive.lo = q11EdgeS003G007082F03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1949012746533 : Int) * 549755813888 = (1949012746533 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS003G007082F03LogPositive.hi = q11EdgeS003G007082F03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G007082F03AtanMagnitude : Rat := ((9897733218630098661847 : Rat) / 374431041450000000000)
def q11EdgeS003G007082F03AtanReduced : Rat := ((374431041450000000000 : Rat) / 9897733218630098661847)
def q11EdgeS003G007082F03AtanRatio : Rat := ((374431041450000000000 : Rat) / 9897733218630098661847)
def q11EdgeS003G007082F03AtanDown : Rat := ((41594501971 : Rat) / 1099511627776)
def q11EdgeS003G007082F03AtanUp : Rat := ((10398625493 : Rat) / 274877906944)
def q11EdgeS003G007082F03AtanIndex : Nat := 0
theorem q11EdgeS003G007082F03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G007082F03AtanArgument = q11EdgeS003G007082F03AtanMagnitude := by
  have hBridge1 : q11EdgeS003G007082F03AtanArgument = N3.frac (9897733218630098661847) (374431041450000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (374431041450000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 374431041449999999999 rfl
  have hInt5 : (0 : Int) * 374431041450000000000 ≤ (9897733218630098661847 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9897733218630098661847 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G007082F03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G007082F03AtanMagnitude = N3.frac (9897733218630098661847) (374431041450000000000) := rfl
  have hInt8 : (374431041450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (374431041450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (9897733218630098661847 : Int) * 374431041450000000000 = (9897733218630098661847 : Int) * 374431041450000000000 := rfl
  have hBridge11 : q11EdgeS003G007082F03AtanArgument = q11EdgeS003G007082F03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G007082F03AtanReduced_exact : q11AtanPArg082 q11EdgeS003G007082F03AtanMagnitude = q11EdgeS003G007082F03AtanReduced := by
  have hBridge1 : q11EdgeS003G007082F03AtanMagnitude = N3.frac (9897733218630098661847) (374431041450000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (374431041450000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 374431041449999999999 rfl
  have hInt5 : (1 : Int) * 374431041450000000000 < (9897733218630098661847 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9523302177180098661846 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G007082F03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (374431041450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (9897733218630098661847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (9897733218630098661847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 374431041450000000000 * (9897733218630098661847 : Int) = (374431041450000000000 : Int) * 1 * (9897733218630098661847 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G007082F03AtanMagnitude) = N3.frac (374431041450000000000) (9897733218630098661847) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G007082F03AtanReduced = N3.frac (374431041450000000000) (9897733218630098661847) := rfl
  have hInt14 : (9897733218630098661847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9897733218630098661847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (374431041450000000000 : Int) * 9897733218630098661847 = (374431041450000000000 : Int) * 9897733218630098661847 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G007082F03AtanMagnitude) = q11EdgeS003G007082F03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G007082F03AtanIndex_exact : atIdx q11EdgeS003G007082F03AtanReduced = q11EdgeS003G007082F03AtanIndex := by
  have hBridge1 : q11EdgeS003G007082F03AtanReduced = N3.frac (374431041450000000000) (9897733218630098661847) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (9897733218630098661847 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9897733218630098661846 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (374431041450000000000 : Int) * 8 < (1 : Int) * 9897733218630098661847 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6902284887030098661846 rfl
  have hBridge13 : q11EdgeS003G007082F03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS003G007082F03AtanIndex]
theorem q11EdgeS003G007082F03AtanRatio_exact : (q11EdgeS003G007082F03AtanReduced - (q11EdgeS003G007082F03AtanIndex : Rat) / 4) / (1 + q11EdgeS003G007082F03AtanReduced * ((q11EdgeS003G007082F03AtanIndex : Rat) / 4)) = q11EdgeS003G007082F03AtanRatio := by
  have hBridge1 : q11EdgeS003G007082F03AtanReduced = N3.frac (374431041450000000000) (9897733218630098661847) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS003G007082F03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS003G007082F03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS003G007082F03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G007082F03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (9897733218630098661847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9897733218630098661847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((374431041450000000000 : Int) * 1 - (0 : Int) * 9897733218630098661847) * (9897733218630098661847 : Int) = (374431041450000000000 : Int) * 9897733218630098661847 * 1 := rfl
  have hBridge16 : (q11EdgeS003G007082F03AtanReduced - ((q11EdgeS003G007082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (374431041450000000000) (9897733218630098661847) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (9897733218630098661847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (374431041450000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 9897733218630098661847 * 1 := rfl
  have hBridge22 : (q11EdgeS003G007082F03AtanReduced * ((q11EdgeS003G007082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G007082F03AtanReduced * ((q11EdgeS003G007082F03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (9897733218630098661847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9897733218630098661847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (374431041450000000000 : Int) * 1 * (9897733218630098661847 : Int) = (374431041450000000000 : Int) * 9897733218630098661847 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G007082F03AtanReduced - ((q11EdgeS003G007082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G007082F03AtanReduced * ((q11EdgeS003G007082F03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (374431041450000000000) (9897733218630098661847) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G007082F03AtanRatio = N3.frac (374431041450000000000) (9897733218630098661847) := rfl
  have hInt35 : (9897733218630098661847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (9897733218630098661847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (374431041450000000000 : Int) * 9897733218630098661847 = (374431041450000000000 : Int) * 9897733218630098661847 := rfl
  have hBridge38 : ((q11EdgeS003G007082F03AtanReduced - ((q11EdgeS003G007082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G007082F03AtanReduced * ((q11EdgeS003G007082F03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G007082F03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G007082F03AtanDown_exact : rdn q11EdgeS003G007082F03AtanRatio = q11EdgeS003G007082F03AtanDown := by
  have hBridge1 : q11EdgeS003G007082F03AtanRatio = N3.frac (374431041450000000000) (9897733218630098661847) := rfl
  have hInt2 : 0 < (9897733218630098661847 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (41594501971 : Int) * 9897733218630098661847 ≤ (374431041450000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3810614605080495999563 rfl
  have hInt4 : (374431041450000000000 : Int) * 1099511627776 < ((41594501971 : Int)+1) * 9897733218630098661847 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6087118613549602662283 rfl
  have hBridge5 : (rdn q11EdgeS003G007082F03AtanRatio) = N3.frac (41594501971) 1099511627776 := root129_rdn_cert (41594501971 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G007082F03AtanDown = N3.frac (41594501971) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (41594501971 : Int) * 1099511627776 = (41594501971 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G007082F03AtanRatio) = q11EdgeS003G007082F03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G007082F03AtanUp_exact : rup q11EdgeS003G007082F03AtanRatio = q11EdgeS003G007082F03AtanUp := by
  have hBridge1 : q11EdgeS003G007082F03AtanRatio = N3.frac (374431041450000000000) (9897733218630098661847) := rfl
  have hInt2 : 0 < (9897733218630098661847 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((41594501972 : Int)-1) * 9897733218630098661847 < (374431041450000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3810614605080495999562 rfl
  have hInt4 : (374431041450000000000 : Int) * 1099511627776 ≤ (41594501972 : Int) * 9897733218630098661847 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6087118613549602662284 rfl
  have hBridge5 : (rup q11EdgeS003G007082F03AtanRatio) = N3.frac (41594501972) 1099511627776 := root129_rup_cert (41594501972 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G007082F03AtanUp = N3.frac (10398625493) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (41594501972 : Int) * 274877906944 = (10398625493 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G007082F03AtanRatio) = q11EdgeS003G007082F03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G007082F03AtanH0 : Rat := ((813021019385700940059434481384668926448743026215147812830142396499748110316712615999696738673541001905752742425210492729063 : Rat) / (315 * 2 ^ 400))
def q11EdgeS003G007082F03AtanH1 : Rat := ((224086255330456990215934438381404833283439954045896354737867503864975718205849372024817083398302897 : Rat) / (315 * 2 ^ 320))
def q11EdgeS003G007082F03AtanH2 : Rat := ((111197706934715332238018045965132708032572119372014299177117477530120268663 : Rat) / (315 * 2 ^ 240))
def q11EdgeS003G007082F03AtanH3 : Rat := ((13138890919288670502625119800183610168602767313645 : Rat) / (63 * 2 ^ 160))
def q11EdgeS003G007082F03AtanH4 : Rat := ((1207510281128452837800397 : Rat) / (9 * 2 ^ 80))
def q11EdgeS003G007082F03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G007082F03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G007082F03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G007082F03AtanP1 : Rat := ((1730102594215522884841 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G007082F03AtanP2 : Rat := ((2993254986511282240306004868998186947595281 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G007082F03AtanP3 : Rat := ((5178638217311719363977170468255112995313419256803281048838035321 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G007082F03AtanP4 : Rat := ((8959575414274656426359808008990527121537629263503285321491690942005400257348573468961 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G007082F03AtanP5 : Rat := ((15500984667306201251938845458219671792752140526872385144841068654778865916479227210113652948580509490920201 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G007082F03AtanP6 : Rat := ((26818293785801502711639385166737758608135482925264575847285964726839587163410178646570946411328886623041416438530096015243573041 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G007082F03AtanH6_exact : hsum (-q11EdgeS003G007082F03AtanDown ^ 2) 6 0 = q11EdgeS003G007082F03AtanH6 := by
  have hBridge1 : q11EdgeS003G007082F03AtanDown = N3.frac (41594501971) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (41594501971 : Int) * (41594501971 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1730102594215522884841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G007082F03AtanDown * q11EdgeS003G007082F03AtanDown) = N3.frac (1730102594215522884841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082F03AtanDown ^ 2) = (q11EdgeS003G007082F03AtanDown * q11EdgeS003G007082F03AtanDown) := pow_two q11EdgeS003G007082F03AtanDown
  have hBridge8 : (q11EdgeS003G007082F03AtanDown ^ 2) = N3.frac (1730102594215522884841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G007082F03AtanDown ^ 2)) = N3.frac (-1730102594215522884841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1730102594215522884841) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G007082F03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G007082F03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G007082F03AtanH5_exact : hsum (-q11EdgeS003G007082F03AtanDown ^ 2) 5 1 = q11EdgeS003G007082F03AtanH5 := by
  have hBridge1 : q11EdgeS003G007082F03AtanDown = N3.frac (41594501971) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (41594501971 : Int) * (41594501971 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1730102594215522884841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G007082F03AtanDown * q11EdgeS003G007082F03AtanDown) = N3.frac (1730102594215522884841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082F03AtanDown ^ 2) = (q11EdgeS003G007082F03AtanDown * q11EdgeS003G007082F03AtanDown) := pow_two q11EdgeS003G007082F03AtanDown
  have hBridge8 : (q11EdgeS003G007082F03AtanDown ^ 2) = N3.frac (1730102594215522884841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G007082F03AtanDown ^ 2)) = N3.frac (-1730102594215522884841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1730102594215522884841) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G007082F03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G007082F03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1730102594215522884841 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G007082F03AtanDown ^ 2)) * q11EdgeS003G007082F03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G007082F03AtanDown ^ 2)) * q11EdgeS003G007082F03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G007082F03AtanDown ^ 2)) * q11EdgeS003G007082F03AtanH6)) = q11EdgeS003G007082F03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G007082F03AtanDown ^ 2) 5 0 q11EdgeS003G007082F03AtanH6 q11EdgeS003G007082F03AtanH5 q11EdgeS003G007082F03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_aa1555ddbed2621a : q11EdgeS003G007082F03AtanH4 = N3.frac (1207510281128452837800397) (((9 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G007082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G007082F03AtanH4_exact : hsum (-q11EdgeS003G007082F03AtanDown ^ 2) 4 2 = q11EdgeS003G007082F03AtanH4 := by
  have hBridge1 : q11EdgeS003G007082F03AtanDown = N3.frac (41594501971) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (41594501971 : Int) * (41594501971 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1730102594215522884841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G007082F03AtanDown * q11EdgeS003G007082F03AtanDown) = N3.frac (1730102594215522884841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082F03AtanDown ^ 2) = (q11EdgeS003G007082F03AtanDown * q11EdgeS003G007082F03AtanDown) := pow_two q11EdgeS003G007082F03AtanDown
  have hBridge8 : (q11EdgeS003G007082F03AtanDown ^ 2) = N3.frac (1730102594215522884841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G007082F03AtanDown ^ 2)) = N3.frac (-1730102594215522884841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1730102594215522884841) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G007082F03AtanH4 = N3.frac (1207510281128452837800397) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_aa1555ddbed2621a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G007082F03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-1730102594215522884841 : Int) * (1 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (-157282054019592989531 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G007082F03AtanDown ^ 2)) * q11EdgeS003G007082F03AtanH5) = N3.frac (-157282054019592989531) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 80 : Nat) : Int) + (-157282054019592989531 : Int) * 9) * (((9 * 2 ^ 80 : Nat) : Int) : Int) = (1207510281128452837800397 : Int) * 9 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G007082F03AtanDown ^ 2)) * q11EdgeS003G007082F03AtanH5)) = N3.frac (1207510281128452837800397) (((9 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (1207510281128452837800397 : Int) * ((9 * 2 ^ 80 : Nat) : Int) = (1207510281128452837800397 : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G007082F03AtanDown ^ 2)) * q11EdgeS003G007082F03AtanH5)) = q11EdgeS003G007082F03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G007082F03AtanDown ^ 2) 4 1 q11EdgeS003G007082F03AtanH5 q11EdgeS003G007082F03AtanH4 q11EdgeS003G007082F03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_8c2c6011d34d9935 : q11EdgeS003G007082F03AtanH3 = N3.frac (13138890919288670502625119800183610168602767313645) (((63 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G007082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G007082F03AtanH3_exact : hsum (-q11EdgeS003G007082F03AtanDown ^ 2) 3 3 = q11EdgeS003G007082F03AtanH3 := by
  have hBridge1 : q11EdgeS003G007082F03AtanDown = N3.frac (41594501971) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (41594501971 : Int) * (41594501971 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1730102594215522884841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G007082F03AtanDown * q11EdgeS003G007082F03AtanDown) = N3.frac (1730102594215522884841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082F03AtanDown ^ 2) = (q11EdgeS003G007082F03AtanDown * q11EdgeS003G007082F03AtanDown) := pow_two q11EdgeS003G007082F03AtanDown
  have hBridge8 : (q11EdgeS003G007082F03AtanDown ^ 2) = N3.frac (1730102594215522884841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G007082F03AtanDown ^ 2)) = N3.frac (-1730102594215522884841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1730102594215522884841) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G007082F03AtanH3 = N3.frac (13138890919288670502625119800183610168602767313645) (((63 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8c2c6011d34d9935
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G007082F03AtanH4 = N3.frac (1207510281128452837800397) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_aa1555ddbed2621a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-1730102594215522884841 : Int) * (1207510281128452837800397 : Int) * (((9 * 2 ^ 160 : Nat) : Int) : Int) = (-2089116669922251601149099180419572614375081877 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G007082F03AtanDown ^ 2)) * q11EdgeS003G007082F03AtanH4) = N3.frac (-2089116669922251601149099180419572614375081877) (((9 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((9 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 160 : Nat) : Int) + (-2089116669922251601149099180419572614375081877 : Int) * 7) * (((63 * 2 ^ 160 : Nat) : Int) : Int) = (13138890919288670502625119800183610168602767313645 : Int) * 7 * ((9 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G007082F03AtanDown ^ 2)) * q11EdgeS003G007082F03AtanH4)) = N3.frac (13138890919288670502625119800183610168602767313645) (((63 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (13138890919288670502625119800183610168602767313645 : Int) * ((63 * 2 ^ 160 : Nat) : Int) = (13138890919288670502625119800183610168602767313645 : Int) * ((63 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G007082F03AtanDown ^ 2)) * q11EdgeS003G007082F03AtanH4)) = q11EdgeS003G007082F03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G007082F03AtanDown ^ 2) 3 2 q11EdgeS003G007082F03AtanH4 q11EdgeS003G007082F03AtanH3 q11EdgeS003G007082F03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_4c0e723d9c3cabfe : q11EdgeS003G007082F03AtanH2 = N3.frac (111197706934715332238018045965132708032572119372014299177117477530120268663) (((315 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G007082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G007082F03AtanH2_exact : hsum (-q11EdgeS003G007082F03AtanDown ^ 2) 2 4 = q11EdgeS003G007082F03AtanH2 := by
  have hBridge1 : q11EdgeS003G007082F03AtanDown = N3.frac (41594501971) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (41594501971 : Int) * (41594501971 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1730102594215522884841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G007082F03AtanDown * q11EdgeS003G007082F03AtanDown) = N3.frac (1730102594215522884841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082F03AtanDown ^ 2) = (q11EdgeS003G007082F03AtanDown * q11EdgeS003G007082F03AtanDown) := pow_two q11EdgeS003G007082F03AtanDown
  have hBridge8 : (q11EdgeS003G007082F03AtanDown ^ 2) = N3.frac (1730102594215522884841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G007082F03AtanDown ^ 2)) = N3.frac (-1730102594215522884841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1730102594215522884841) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G007082F03AtanH2 = N3.frac (111197706934715332238018045965132708032572119372014299177117477530120268663) (((315 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4c0e723d9c3cabfe
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G007082F03AtanH3 = N3.frac (13138890919288670502625119800183610168602767313645) (((63 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8c2c6011d34d9935
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-1730102594215522884841 : Int) * (13138890919288670502625119800183610168602767313645 : Int) * (((63 * 2 ^ 240 : Nat) : Int) : Int) = (-22731629264576105145939316334231692911873226229939036908742630262955445 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((63 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G007082F03AtanDown ^ 2)) * q11EdgeS003G007082F03AtanH3) = N3.frac (-22731629264576105145939316334231692911873226229939036908742630262955445) (((63 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 240 : Nat) : Int) + (-22731629264576105145939316334231692911873226229939036908742630262955445 : Int) * 5) * (((315 * 2 ^ 240 : Nat) : Int) : Int) = (111197706934715332238018045965132708032572119372014299177117477530120268663 : Int) * 5 * ((63 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G007082F03AtanDown ^ 2)) * q11EdgeS003G007082F03AtanH3)) = N3.frac (111197706934715332238018045965132708032572119372014299177117477530120268663) (((315 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (111197706934715332238018045965132708032572119372014299177117477530120268663 : Int) * ((315 * 2 ^ 240 : Nat) : Int) = (111197706934715332238018045965132708032572119372014299177117477530120268663 : Int) * ((315 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G007082F03AtanDown ^ 2)) * q11EdgeS003G007082F03AtanH3)) = q11EdgeS003G007082F03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G007082F03AtanDown ^ 2) 2 3 q11EdgeS003G007082F03AtanH3 q11EdgeS003G007082F03AtanH2 q11EdgeS003G007082F03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_d33b33a374b3e71e : q11EdgeS003G007082F03AtanH1 = N3.frac (224086255330456990215934438381404833283439954045896354737867503864975718205849372024817083398302897) (((315 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G007082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G007082F03AtanH1_exact : hsum (-q11EdgeS003G007082F03AtanDown ^ 2) 1 5 = q11EdgeS003G007082F03AtanH1 := by
  have hBridge1 : q11EdgeS003G007082F03AtanDown = N3.frac (41594501971) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (41594501971 : Int) * (41594501971 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1730102594215522884841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G007082F03AtanDown * q11EdgeS003G007082F03AtanDown) = N3.frac (1730102594215522884841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082F03AtanDown ^ 2) = (q11EdgeS003G007082F03AtanDown * q11EdgeS003G007082F03AtanDown) := pow_two q11EdgeS003G007082F03AtanDown
  have hBridge8 : (q11EdgeS003G007082F03AtanDown ^ 2) = N3.frac (1730102594215522884841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G007082F03AtanDown ^ 2)) = N3.frac (-1730102594215522884841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1730102594215522884841) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G007082F03AtanH1 = N3.frac (224086255330456990215934438381404833283439954045896354737867503864975718205849372024817083398302897) (((315 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d33b33a374b3e71e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G007082F03AtanH2 = N3.frac (111197706934715332238018045965132708032572119372014299177117477530120268663) (((315 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4c0e723d9c3cabfe
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-1730102594215522884841 : Int) * (111197706934715332238018045965132708032572119372014299177117477530120268663 : Int) * (((315 * 2 ^ 320 : Nat) : Int) : Int) = (-192383441238568435542840766398138749844020801552186106571864956357353001117885727593935730037583 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((315 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G007082F03AtanDown ^ 2)) * q11EdgeS003G007082F03AtanH2) = N3.frac (-192383441238568435542840766398138749844020801552186106571864956357353001117885727593935730037583) (((315 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 320 : Nat) : Int) + (-192383441238568435542840766398138749844020801552186106571864956357353001117885727593935730037583 : Int) * 3) * (((315 * 2 ^ 320 : Nat) : Int) : Int) = (224086255330456990215934438381404833283439954045896354737867503864975718205849372024817083398302897 : Int) * 3 * ((315 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G007082F03AtanDown ^ 2)) * q11EdgeS003G007082F03AtanH2)) = N3.frac (224086255330456990215934438381404833283439954045896354737867503864975718205849372024817083398302897) (((315 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (224086255330456990215934438381404833283439954045896354737867503864975718205849372024817083398302897 : Int) * ((315 * 2 ^ 320 : Nat) : Int) = (224086255330456990215934438381404833283439954045896354737867503864975718205849372024817083398302897 : Int) * ((315 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G007082F03AtanDown ^ 2)) * q11EdgeS003G007082F03AtanH2)) = q11EdgeS003G007082F03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G007082F03AtanDown ^ 2) 1 4 q11EdgeS003G007082F03AtanH2 q11EdgeS003G007082F03AtanH1 q11EdgeS003G007082F03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_cae1e990b1c6caba : q11EdgeS003G007082F03AtanH0 = N3.frac (813021019385700940059434481384668926448743026215147812830142396499748110316712615999696738673541001905752742425210492729063) (((315 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G007082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G007082F03AtanH0_exact : hsum (-q11EdgeS003G007082F03AtanDown ^ 2) 0 6 = q11EdgeS003G007082F03AtanH0 := by
  have hBridge1 : q11EdgeS003G007082F03AtanDown = N3.frac (41594501971) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (41594501971 : Int) * (41594501971 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1730102594215522884841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G007082F03AtanDown * q11EdgeS003G007082F03AtanDown) = N3.frac (1730102594215522884841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082F03AtanDown ^ 2) = (q11EdgeS003G007082F03AtanDown * q11EdgeS003G007082F03AtanDown) := pow_two q11EdgeS003G007082F03AtanDown
  have hBridge8 : (q11EdgeS003G007082F03AtanDown ^ 2) = N3.frac (1730102594215522884841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G007082F03AtanDown ^ 2)) = N3.frac (-1730102594215522884841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1730102594215522884841) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G007082F03AtanH0 = N3.frac (813021019385700940059434481384668926448743026215147812830142396499748110316712615999696738673541001905752742425210492729063) (((315 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_cae1e990b1c6caba
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G007082F03AtanH1 = N3.frac (224086255330456990215934438381404833283439954045896354737867503864975718205849372024817083398302897) (((315 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d33b33a374b3e71e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-1730102594215522884841 : Int) * (224086255330456990215934438381404833283439954045896354737867503864975718205849372024817083398302897 : Int) * (((315 * 2 ^ 400 : Nat) : Int) : Int) = (-387692211675265682180057796279813965114298526057593711515300810555890618592360308641547609702414996556756746204967684377 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((315 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G007082F03AtanDown ^ 2)) * q11EdgeS003G007082F03AtanH1) = N3.frac (-387692211675265682180057796279813965114298526057593711515300810555890618592360308641547609702414996556756746204967684377) (((315 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 400 : Nat) : Int) + (-387692211675265682180057796279813965114298526057593711515300810555890618592360308641547609702414996556756746204967684377 : Int) * 1) * (((315 * 2 ^ 400 : Nat) : Int) : Int) = (813021019385700940059434481384668926448743026215147812830142396499748110316712615999696738673541001905752742425210492729063 : Int) * 1 * ((315 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G007082F03AtanDown ^ 2)) * q11EdgeS003G007082F03AtanH1)) = N3.frac (813021019385700940059434481384668926448743026215147812830142396499748110316712615999696738673541001905752742425210492729063) (((315 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (813021019385700940059434481384668926448743026215147812830142396499748110316712615999696738673541001905752742425210492729063 : Int) * ((315 * 2 ^ 400 : Nat) : Int) = (813021019385700940059434481384668926448743026215147812830142396499748110316712615999696738673541001905752742425210492729063 : Int) * ((315 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G007082F03AtanDown ^ 2)) * q11EdgeS003G007082F03AtanH1)) = q11EdgeS003G007082F03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G007082F03AtanDown ^ 2) 0 5 q11EdgeS003G007082F03AtanH1 q11EdgeS003G007082F03AtanH0 q11EdgeS003G007082F03AtanH1_exact hBridge33
theorem q11EdgeS003G007082F03AtanP0_exact : (q11EdgeS003G007082F03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G007082F03AtanP0 := by
  have hBridge1 : q11EdgeS003G007082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G007082F03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_3398a3fb0951be2f : q11EdgeS003G007082F03AtanP1 = N3.frac (1730102594215522884841) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G007082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G007082F03AtanP1_exact : (q11EdgeS003G007082F03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G007082F03AtanP1 := by
  have hBridge1 : q11EdgeS003G007082F03AtanP1 = N3.frac (1730102594215522884841) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_3398a3fb0951be2f
  have hBridge2 : q11EdgeS003G007082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G007082F03AtanDown = N3.frac (41594501971) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (41594501971 : Int) * (41594501971 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1730102594215522884841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G007082F03AtanDown * q11EdgeS003G007082F03AtanDown) = N3.frac (1730102594215522884841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G007082F03AtanDown ^ 2) = (q11EdgeS003G007082F03AtanDown * q11EdgeS003G007082F03AtanDown) := pow_two q11EdgeS003G007082F03AtanDown
  have hBridge10 : (q11EdgeS003G007082F03AtanDown ^ 2) = N3.frac (1730102594215522884841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1730102594215522884841 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1730102594215522884841 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G007082F03AtanP0 * (q11EdgeS003G007082F03AtanDown ^ 2)) = N3.frac (1730102594215522884841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1730102594215522884841 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (1730102594215522884841 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G007082F03AtanP0 * (q11EdgeS003G007082F03AtanDown ^ 2)) = q11EdgeS003G007082F03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G007082F03AtanDown ^ 2) 0 q11EdgeS003G007082F03AtanP0 q11EdgeS003G007082F03AtanP1 q11EdgeS003G007082F03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_6b4f494297b88d41 : q11EdgeS003G007082F03AtanP2 = N3.frac (2993254986511282240306004868998186947595281) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G007082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G007082F03AtanP2_exact : (q11EdgeS003G007082F03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G007082F03AtanP2 := by
  have hBridge1 : q11EdgeS003G007082F03AtanP2 = N3.frac (2993254986511282240306004868998186947595281) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6b4f494297b88d41
  have hBridge2 : q11EdgeS003G007082F03AtanP1 = N3.frac (1730102594215522884841) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_3398a3fb0951be2f
  have hBridge3 : q11EdgeS003G007082F03AtanDown = N3.frac (41594501971) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (41594501971 : Int) * (41594501971 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1730102594215522884841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G007082F03AtanDown * q11EdgeS003G007082F03AtanDown) = N3.frac (1730102594215522884841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G007082F03AtanDown ^ 2) = (q11EdgeS003G007082F03AtanDown * q11EdgeS003G007082F03AtanDown) := pow_two q11EdgeS003G007082F03AtanDown
  have hBridge10 : (q11EdgeS003G007082F03AtanDown ^ 2) = N3.frac (1730102594215522884841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1730102594215522884841 : Int) * (1730102594215522884841 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (2993254986511282240306004868998186947595281 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G007082F03AtanP1 * (q11EdgeS003G007082F03AtanDown ^ 2)) = N3.frac (2993254986511282240306004868998186947595281) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2993254986511282240306004868998186947595281 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (2993254986511282240306004868998186947595281 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G007082F03AtanP1 * (q11EdgeS003G007082F03AtanDown ^ 2)) = q11EdgeS003G007082F03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G007082F03AtanDown ^ 2) 1 q11EdgeS003G007082F03AtanP1 q11EdgeS003G007082F03AtanP2 q11EdgeS003G007082F03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_0a6bbb64e7e7d0d1 : q11EdgeS003G007082F03AtanP3 = N3.frac (5178638217311719363977170468255112995313419256803281048838035321) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G007082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G007082F03AtanP3_exact : (q11EdgeS003G007082F03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G007082F03AtanP3 := by
  have hBridge1 : q11EdgeS003G007082F03AtanP3 = N3.frac (5178638217311719363977170468255112995313419256803281048838035321) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0a6bbb64e7e7d0d1
  have hBridge2 : q11EdgeS003G007082F03AtanP2 = N3.frac (2993254986511282240306004868998186947595281) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6b4f494297b88d41
  have hBridge3 : q11EdgeS003G007082F03AtanDown = N3.frac (41594501971) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (41594501971 : Int) * (41594501971 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1730102594215522884841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G007082F03AtanDown * q11EdgeS003G007082F03AtanDown) = N3.frac (1730102594215522884841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G007082F03AtanDown ^ 2) = (q11EdgeS003G007082F03AtanDown * q11EdgeS003G007082F03AtanDown) := pow_two q11EdgeS003G007082F03AtanDown
  have hBridge10 : (q11EdgeS003G007082F03AtanDown ^ 2) = N3.frac (1730102594215522884841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2993254986511282240306004868998186947595281 : Int) * (1730102594215522884841 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (5178638217311719363977170468255112995313419256803281048838035321 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G007082F03AtanP2 * (q11EdgeS003G007082F03AtanDown ^ 2)) = N3.frac (5178638217311719363977170468255112995313419256803281048838035321) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5178638217311719363977170468255112995313419256803281048838035321 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (5178638217311719363977170468255112995313419256803281048838035321 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G007082F03AtanP2 * (q11EdgeS003G007082F03AtanDown ^ 2)) = q11EdgeS003G007082F03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G007082F03AtanDown ^ 2) 2 q11EdgeS003G007082F03AtanP2 q11EdgeS003G007082F03AtanP3 q11EdgeS003G007082F03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_7527d882026f4409 : q11EdgeS003G007082F03AtanP4 = N3.frac (8959575414274656426359808008990527121537629263503285321491690942005400257348573468961) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G007082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G007082F03AtanP4_exact : (q11EdgeS003G007082F03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G007082F03AtanP4 := by
  have hBridge1 : q11EdgeS003G007082F03AtanP4 = N3.frac (8959575414274656426359808008990527121537629263503285321491690942005400257348573468961) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_7527d882026f4409
  have hBridge2 : q11EdgeS003G007082F03AtanP3 = N3.frac (5178638217311719363977170468255112995313419256803281048838035321) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0a6bbb64e7e7d0d1
  have hBridge3 : q11EdgeS003G007082F03AtanDown = N3.frac (41594501971) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (41594501971 : Int) * (41594501971 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1730102594215522884841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G007082F03AtanDown * q11EdgeS003G007082F03AtanDown) = N3.frac (1730102594215522884841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G007082F03AtanDown ^ 2) = (q11EdgeS003G007082F03AtanDown * q11EdgeS003G007082F03AtanDown) := pow_two q11EdgeS003G007082F03AtanDown
  have hBridge10 : (q11EdgeS003G007082F03AtanDown ^ 2) = N3.frac (1730102594215522884841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5178638217311719363977170468255112995313419256803281048838035321 : Int) * (1730102594215522884841 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (8959575414274656426359808008990527121537629263503285321491690942005400257348573468961 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G007082F03AtanP3 * (q11EdgeS003G007082F03AtanDown ^ 2)) = N3.frac (8959575414274656426359808008990527121537629263503285321491690942005400257348573468961) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8959575414274656426359808008990527121537629263503285321491690942005400257348573468961 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (8959575414274656426359808008990527121537629263503285321491690942005400257348573468961 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G007082F03AtanP3 * (q11EdgeS003G007082F03AtanDown ^ 2)) = q11EdgeS003G007082F03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G007082F03AtanDown ^ 2) 3 q11EdgeS003G007082F03AtanP3 q11EdgeS003G007082F03AtanP4 q11EdgeS003G007082F03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_af8bfd75eedef7c0 : q11EdgeS003G007082F03AtanP5 = N3.frac (15500984667306201251938845458219671792752140526872385144841068654778865916479227210113652948580509490920201) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G007082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G007082F03AtanP5_exact : (q11EdgeS003G007082F03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G007082F03AtanP5 := by
  have hBridge1 : q11EdgeS003G007082F03AtanP5 = N3.frac (15500984667306201251938845458219671792752140526872385144841068654778865916479227210113652948580509490920201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_af8bfd75eedef7c0
  have hBridge2 : q11EdgeS003G007082F03AtanP4 = N3.frac (8959575414274656426359808008990527121537629263503285321491690942005400257348573468961) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_7527d882026f4409
  have hBridge3 : q11EdgeS003G007082F03AtanDown = N3.frac (41594501971) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (41594501971 : Int) * (41594501971 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1730102594215522884841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G007082F03AtanDown * q11EdgeS003G007082F03AtanDown) = N3.frac (1730102594215522884841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G007082F03AtanDown ^ 2) = (q11EdgeS003G007082F03AtanDown * q11EdgeS003G007082F03AtanDown) := pow_two q11EdgeS003G007082F03AtanDown
  have hBridge10 : (q11EdgeS003G007082F03AtanDown ^ 2) = N3.frac (1730102594215522884841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8959575414274656426359808008990527121537629263503285321491690942005400257348573468961 : Int) * (1730102594215522884841 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (15500984667306201251938845458219671792752140526872385144841068654778865916479227210113652948580509490920201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G007082F03AtanP4 * (q11EdgeS003G007082F03AtanDown ^ 2)) = N3.frac (15500984667306201251938845458219671792752140526872385144841068654778865916479227210113652948580509490920201) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15500984667306201251938845458219671792752140526872385144841068654778865916479227210113652948580509490920201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (15500984667306201251938845458219671792752140526872385144841068654778865916479227210113652948580509490920201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G007082F03AtanP4 * (q11EdgeS003G007082F03AtanDown ^ 2)) = q11EdgeS003G007082F03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G007082F03AtanDown ^ 2) 4 q11EdgeS003G007082F03AtanP4 q11EdgeS003G007082F03AtanP5 q11EdgeS003G007082F03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_429d4227b8d4011a : q11EdgeS003G007082F03AtanP6 = N3.frac (26818293785801502711639385166737758608135482925264575847285964726839587163410178646570946411328886623041416438530096015243573041) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G007082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G007082F03AtanP6_exact : (q11EdgeS003G007082F03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G007082F03AtanP6 := by
  have hBridge1 : q11EdgeS003G007082F03AtanP6 = N3.frac (26818293785801502711639385166737758608135482925264575847285964726839587163410178646570946411328886623041416438530096015243573041) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_429d4227b8d4011a
  have hBridge2 : q11EdgeS003G007082F03AtanP5 = N3.frac (15500984667306201251938845458219671792752140526872385144841068654778865916479227210113652948580509490920201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_af8bfd75eedef7c0
  have hBridge3 : q11EdgeS003G007082F03AtanDown = N3.frac (41594501971) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (41594501971 : Int) * (41594501971 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1730102594215522884841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G007082F03AtanDown * q11EdgeS003G007082F03AtanDown) = N3.frac (1730102594215522884841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G007082F03AtanDown ^ 2) = (q11EdgeS003G007082F03AtanDown * q11EdgeS003G007082F03AtanDown) := pow_two q11EdgeS003G007082F03AtanDown
  have hBridge10 : (q11EdgeS003G007082F03AtanDown ^ 2) = N3.frac (1730102594215522884841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (15500984667306201251938845458219671792752140526872385144841068654778865916479227210113652948580509490920201 : Int) * (1730102594215522884841 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (26818293785801502711639385166737758608135482925264575847285964726839587163410178646570946411328886623041416438530096015243573041 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G007082F03AtanP5 * (q11EdgeS003G007082F03AtanDown ^ 2)) = N3.frac (26818293785801502711639385166737758608135482925264575847285964726839587163410178646570946411328886623041416438530096015243573041) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (26818293785801502711639385166737758608135482925264575847285964726839587163410178646570946411328886623041416438530096015243573041 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (26818293785801502711639385166737758608135482925264575847285964726839587163410178646570946411328886623041416438530096015243573041 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G007082F03AtanP5 * (q11EdgeS003G007082F03AtanDown ^ 2)) = q11EdgeS003G007082F03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G007082F03AtanDown ^ 2) 5 q11EdgeS003G007082F03AtanP5 q11EdgeS003G007082F03AtanP6 q11EdgeS003G007082F03AtanP5_exact hBridge19
def q11EdgeS003G007082F03AtanSeries : QI := ⟨((531472389997239962023630995238767350455544738314945864126950605412278863301440590738843744478614014498942697849534603765882117940388727072768393150713685693359 : Rat) / (4095 * 2 ^ 520)), ((531472390010023523039935934877672914614596892441220547882878205812118285890247972552945066160659982112629823496767588412763268003400870333961946965385831165009 : Rat) / (4095 * 2 ^ 520))⟩
def q11EdgeS003G007082F03AtanShifted : QI := ⟨((531472389997239962023630995238767350455544738314945864126950605412278863301440590738843744478614014498942697849534603765882117940388727072768393150713685693359 : Rat) / (4095 * 2 ^ 520)), ((531472390010023523039935934877672914614596892441220547882878205812118285890247972552945066160659982112629823496767588412763268003400870333961946965385831165009 : Rat) / (4095 * 2 ^ 520))⟩
def q11EdgeS003G007082F03AtanPositive : QI := ⟨((410978840971013297228369383787105696353863462285408387959091415658079252946803438885038237440605702818932981207606236875191791101389158150174246755848342364721973474555531187 : Rat) / (78105926513671875 * 2 ^ 520)), ((410978840971257124305979081237447735101959534740945620297381123686587563488289858590953942549669413440715128233067522001943904845188032596000750321957413039860088911388536909 : Rat) / (78105926513671875 * 2 ^ 520))⟩
def q11EdgeS003G007082F03AtanValue : QI := ⟨((421383537313 : Rat) / 274877906944), ((842767074627 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_e19dab4d0157762f : q11EdgeS003G007082F03AtanSeries.lo = N3.frac (531472389997239962023630995238767350455544738314945864126950605412278863301440590738843744478614014498942697849534603765882117940388727072768393150713685693359) (((4095 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G007082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c81d0a8e44a58040 : q11EdgeS003G007082F03AtanSeries.hi = N3.frac (531472390010023523039935934877672914614596892441220547882878205812118285890247972552945066160659982112629823496767588412763268003400870333961946965385831165009) (((4095 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G007082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G007082F03AtanSeries_exact : atser q11EdgeS003G007082F03AtanRatio = q11EdgeS003G007082F03AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G007082F03AtanRatio q11EdgeS003G007082F03AtanDown q11EdgeS003G007082F03AtanUp q11EdgeS003G007082F03AtanH0 q11EdgeS003G007082F03AtanP6 q11EdgeS003G007082F03AtanSeries
    q11EdgeS003G007082F03AtanDown_exact q11EdgeS003G007082F03AtanUp_exact q11EdgeS003G007082F03AtanH0_exact q11EdgeS003G007082F03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G007082F03AtanDown = N3.frac (41594501971) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G007082F03AtanUp = N3.frac (10398625493) (274877906944) := rfl
  have hBridge6 : q11EdgeS003G007082F03AtanH0 = N3.frac (813021019385700940059434481384668926448743026215147812830142396499748110316712615999696738673541001905752742425210492729063) (((315 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_cae1e990b1c6caba
  have hBridge7 : q11EdgeS003G007082F03AtanP6 = N3.frac (26818293785801502711639385166737758608135482925264575847285964726839587163410178646570946411328886623041416438530096015243573041) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_429d4227b8d4011a
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (41594501971 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 41594501971 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G007082F03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt14 : (((315 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt15 : (41594501971 : Int) * (813021019385700940059434481384668926448743026215147812830142396499748110316712615999696738673541001905752742425210492729063 : Int) * (((315 * 2 ^ 440 : Nat) : Int) : Int) = (33817204393302966960518700393099974470354695834378470370819696999419436275572028340439952132158873129318147201044073159908892122483173 : Int) * 1099511627776 * ((315 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G007082F03AtanDown * q11EdgeS003G007082F03AtanH0) = N3.frac (33817204393302966960518700393099974470354695834378470370819696999419436275572028340439952132158873129318147201044073159908892122483173) (((315 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (41594501971 : Int) * (26818293785801502711639385166737758608135482925264575847285964726839587163410178646570946411328886623041416438530096015243573041 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1115493573732377656354046250959101864066213561169954245776415054831165684869290974796257342897354751371331730067071879048868044898956963811 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G007082F03AtanDown * q11EdgeS003G007082F03AtanP6) = N3.frac (1115493573732377656354046250959101864066213561169954245776415054831165684869290974796257342897354751371331730067071879048868044898956963811) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1115493573732377656354046250959101864066213561169954245776415054831165684869290974796257342897354751371331730067071879048868044898956963811 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (1115493573732377656354046250959101864066213561169954245776415054831165684869290974796257342897354751371331730067071879048868044898956963811 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G007082F03AtanDown * q11EdgeS003G007082F03AtanP6) / (13 : Rat)) = N3.frac (1115493573732377656354046250959101864066213561169954245776415054831165684869290974796257342897354751371331730067071879048868044898956963811) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((315 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt32 : ((33817204393302966960518700393099974470354695834378470370819696999419436275572028340439952132158873129318147201044073159908892122483173 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (1115493573732377656354046250959101864066213561169954245776415054831165684869290974796257342897354751371331730067071879048868044898956963811 : Int) * ((315 * 2 ^ 440 : Nat) : Int)) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (531472389997239962023630995238767350455544738314945864126950605412278863301440590738843744478614014498942697849534603765882117940388727072768393150713685693359 : Int) * ((315 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G007082F03AtanDown * q11EdgeS003G007082F03AtanH0) - ((q11EdgeS003G007082F03AtanDown * q11EdgeS003G007082F03AtanP6) / (13 : Rat))) = N3.frac (531472389997239962023630995238767350455544738314945864126950605412278863301440590738843744478614014498942697849534603765882117940388727072768393150713685693359) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((315 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt37 : ((33817204393302966960518700393099974470354695834378470370819696999419436275572028340439952132158873129318147201044073159908892122483173 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (1115493573732377656354046250959101864066213561169954245776415054831165684869290974796257342897354751371331730067071879048868044898956963811 : Int) * ((315 * 2 ^ 440 : Nat) : Int)) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (531472389997239962726391946690165273958593876419180038488665148949350038140582075282478125946267328620584823874868097129821107882644010873555261437056572894289 : Int) * ((315 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G007082F03AtanDown * q11EdgeS003G007082F03AtanH0) + ((q11EdgeS003G007082F03AtanDown * q11EdgeS003G007082F03AtanP6) / (13 : Rat))) = N3.frac (531472389997239962726391946690165273958593876419180038488665148949350038140582075282478125946267328620584823874868097129821107882644010873555261437056572894289) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((10398625493 : Int) * 1099511627776 - (41594501971 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS003G007082F03AtanUp - q11EdgeS003G007082F03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt47 : ((531472389997239962726391946690165273958593876419180038488665148949350038140582075282478125946267328620584823874868097129821107882644010873555261437056572894289 : Int) * 1099511627776 + (1 : Int) * ((4095 * 2 ^ 520 : Nat) : Int)) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (531472390010023523039935934877672914614596892441220547882878205812118285890247972552945066160659982112629823496767588412763268003400870333961946965385831165009 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G007082F03AtanDown * q11EdgeS003G007082F03AtanH0) + ((q11EdgeS003G007082F03AtanDown * q11EdgeS003G007082F03AtanP6) / (13 : Rat))) + (q11EdgeS003G007082F03AtanUp - q11EdgeS003G007082F03AtanDown)) = N3.frac (531472390010023523039935934877672914614596892441220547882878205812118285890247972552945066160659982112629823496767588412763268003400870333961946965385831165009) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G007082F03AtanSeries.lo = N3.frac (531472389997239962023630995238767350455544738314945864126950605412278863301440590738843744478614014498942697849534603765882117940388727072768393150713685693359) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e19dab4d0157762f
  have hBridge52 : q11EdgeS003G007082F03AtanSeries.hi = N3.frac (531472390010023523039935934877672914614596892441220547882878205812118285890247972552945066160659982112629823496767588412763268003400870333961946965385831165009) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c81d0a8e44a58040
  have hInt53 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt54 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt55 : (531472389997239962023630995238767350455544738314945864126950605412278863301440590738843744478614014498942697849534603765882117940388727072768393150713685693359 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) = (531472389997239962023630995238767350455544738314945864126950605412278863301440590738843744478614014498942697849534603765882117940388727072768393150713685693359 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G007082F03AtanDown * q11EdgeS003G007082F03AtanH0) - ((q11EdgeS003G007082F03AtanDown * q11EdgeS003G007082F03AtanP6) / (13 : Rat))) = q11EdgeS003G007082F03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt58 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt59 : (531472390010023523039935934877672914614596892441220547882878205812118285890247972552945066160659982112629823496767588412763268003400870333961946965385831165009 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) = (531472390010023523039935934877672914614596892441220547882878205812118285890247972552945066160659982112629823496767588412763268003400870333961946965385831165009 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G007082F03AtanDown * q11EdgeS003G007082F03AtanH0) + ((q11EdgeS003G007082F03AtanDown * q11EdgeS003G007082F03AtanP6) / (13 : Rat))) + (q11EdgeS003G007082F03AtanUp - q11EdgeS003G007082F03AtanDown)) = q11EdgeS003G007082F03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_9fef46e754aba80c : q11EdgeS003G007082F03AtanShifted.lo = N3.frac (531472389997239962023630995238767350455544738314945864126950605412278863301440590738843744478614014498942697849534603765882117940388727072768393150713685693359) (((4095 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G007082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_34f2b31c54ac2ba1 : q11EdgeS003G007082F03AtanShifted.hi = N3.frac (531472390010023523039935934877672914614596892441220547882878205812118285890247972552945066160659982112629823496767588412763268003400870333961946965385831165009) (((4095 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G007082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G007082F03AtanShifted_exact : atanS q11EdgeS003G007082F03AtanReduced = q11EdgeS003G007082F03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G007082F03AtanReduced q11EdgeS003G007082F03AtanRatio q11EdgeS003G007082F03AtanIndex q11EdgeS003G007082F03AtanSeries q11EdgeS003G007082F03AtanShifted
    q11EdgeS003G007082F03AtanIndex_exact q11EdgeS003G007082F03AtanRatio_exact q11EdgeS003G007082F03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G007082F03AtanSeries.lo = N3.frac (531472389997239962023630995238767350455544738314945864126950605412278863301440590738843744478614014498942697849534603765882117940388727072768393150713685693359) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e19dab4d0157762f
  have hBridge5 : q11EdgeS003G007082F03AtanSeries.hi = N3.frac (531472390010023523039935934877672914614596892441220547882878205812118285890247972552945066160659982112629823496767588412763268003400870333961946965385831165009) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c81d0a8e44a58040
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt8 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt9 : ((0 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) + (531472389997239962023630995238767350455544738314945864126950605412278863301440590738843744478614014498942697849534603765882117940388727072768393150713685693359 : Int) * 1) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (531472389997239962023630995238767350455544738314945864126950605412278863301440590738843744478614014498942697849534603765882117940388727072768393150713685693359 : Int) * 1 * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS003G007082F03AtanSeries.lo) = N3.frac (531472389997239962023630995238767350455544738314945864126950605412278863301440590738843744478614014498942697849534603765882117940388727072768393150713685693359) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt13 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt14 : ((0 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) + (531472390010023523039935934877672914614596892441220547882878205812118285890247972552945066160659982112629823496767588412763268003400870333961946965385831165009 : Int) * 1) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (531472390010023523039935934877672914614596892441220547882878205812118285890247972552945066160659982112629823496767588412763268003400870333961946965385831165009 : Int) * 1 * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS003G007082F03AtanSeries.hi) = N3.frac (531472390010023523039935934877672914614596892441220547882878205812118285890247972552945066160659982112629823496767588412763268003400870333961946965385831165009) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS003G007082F03AtanShifted.lo = N3.frac (531472389997239962023630995238767350455544738314945864126950605412278863301440590738843744478614014498942697849534603765882117940388727072768393150713685693359) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9fef46e754aba80c
  have hBridge17 : q11EdgeS003G007082F03AtanShifted.hi = N3.frac (531472390010023523039935934877672914614596892441220547882878205812118285890247972552945066160659982112629823496767588412763268003400870333961946965385831165009) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_34f2b31c54ac2ba1
  have hInt18 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt19 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt20 : (531472389997239962023630995238767350455544738314945864126950605412278863301440590738843744478614014498942697849534603765882117940388727072768393150713685693359 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) = (531472389997239962023630995238767350455544738314945864126950605412278863301440590738843744478614014498942697849534603765882117940388727072768393150713685693359 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS003G007082F03AtanSeries.lo) = q11EdgeS003G007082F03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt23 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt24 : (531472390010023523039935934877672914614596892441220547882878205812118285890247972552945066160659982112629823496767588412763268003400870333961946965385831165009 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) = (531472390010023523039935934877672914614596892441220547882878205812118285890247972552945066160659982112629823496767588412763268003400870333961946965385831165009 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS003G007082F03AtanSeries.hi) = q11EdgeS003G007082F03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS003G007082F03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_6b72099321db8f32 : q11EdgeS003G007082F03AtanPositive.lo = N3.frac (410978840971013297228369383787105696353863462285408387959091415658079252946803438885038237440605702818932981207606236875191791101389158150174246755848342364721973474555531187) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G007082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e34204caf96a738b : q11EdgeS003G007082F03AtanPositive.hi = N3.frac (410978840971257124305979081237447735101959534740945620297381123686587563488289858590953942549669413440715128233067522001943904845188032596000750321957413039860088911388536909) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G007082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G007082F03AtanPositive_exact : atanP q11EdgeS003G007082F03AtanMagnitude = q11EdgeS003G007082F03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G007082F03AtanMagnitude q11EdgeS003G007082F03AtanReduced q11EdgeS003G007082F03AtanShifted q11EdgeS003G007082F03AtanPositive
    q11EdgeS003G007082F03AtanReduced_exact q11EdgeS003G007082F03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G007082F03AtanMagnitude = N3.frac (9897733218630098661847) (374431041450000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (374431041450000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 374431041449999999999 rfl
  have hInt7 : (1 : Int) * 374431041450000000000 < (9897733218630098661847 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9523302177180098661846 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G007082F03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G007082F03AtanShifted.lo = N3.frac (531472389997239962023630995238767350455544738314945864126950605412278863301440590738843744478614014498942697849534603765882117940388727072768393150713685693359) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9fef46e754aba80c
  have hBridge24 : q11EdgeS003G007082F03AtanShifted.hi = N3.frac (531472390010023523039935934877672914614596892441220547882878205812118285890247972552945066160659982112629823496767588412763268003400870333961946965385831165009) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_34f2b31c54ac2ba1
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt32 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt33 : ((157079632679489661923 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) - (531472390010023523039935934877672914614596892441220547882878205812118285890247972552945066160659982112629823496767588412763268003400870333961946965385831165009 : Int) * 100000000000000000000) * (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) = (410978840971013297228369383787105696353863462285408387959091415658079252946803438885038237440605702818932981207606236875191791101389158150174246755848342364721973474555531187 : Int) * 100000000000000000000 * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G007082F03AtanShifted.hi) = N3.frac (410978840971013297228369383787105696353863462285408387959091415658079252946803438885038237440605702818932981207606236875191791101389158150174246755848342364721973474555531187) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt42 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt43 : ((314159265358979323847 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) - (531472389997239962023630995238767350455544738314945864126950605412278863301440590738843744478614014498942697849534603765882117940388727072768393150713685693359 : Int) * 200000000000000000000) * (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) = (410978840971257124305979081237447735101959534740945620297381123686587563488289858590953942549669413440715128233067522001943904845188032596000750321957413039860088911388536909 : Int) * 200000000000000000000 * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G007082F03AtanShifted.lo) = N3.frac (410978840971257124305979081237447735101959534740945620297381123686587563488289858590953942549669413440715128233067522001943904845188032596000750321957413039860088911388536909) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G007082F03AtanPositive.lo = N3.frac (410978840971013297228369383787105696353863462285408387959091415658079252946803438885038237440605702818932981207606236875191791101389158150174246755848342364721973474555531187) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6b72099321db8f32
  have hBridge46 : q11EdgeS003G007082F03AtanPositive.hi = N3.frac (410978840971257124305979081237447735101959534740945620297381123686587563488289858590953942549669413440715128233067522001943904845188032596000750321957413039860088911388536909) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e34204caf96a738b
  have hInt47 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt48 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt49 : (410978840971013297228369383787105696353863462285408387959091415658079252946803438885038237440605702818932981207606236875191791101389158150174246755848342364721973474555531187 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) = (410978840971013297228369383787105696353863462285408387959091415658079252946803438885038237440605702818932981207606236875191791101389158150174246755848342364721973474555531187 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G007082F03AtanShifted.hi) = q11EdgeS003G007082F03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt52 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt53 : (410978840971257124305979081237447735101959534740945620297381123686587563488289858590953942549669413440715128233067522001943904845188032596000750321957413039860088911388536909 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) = (410978840971257124305979081237447735101959534740945620297381123686587563488289858590953942549669413440715128233067522001943904845188032596000750321957413039860088911388536909 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G007082F03AtanShifted.lo) = q11EdgeS003G007082F03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G007082F03AtanValue_exact : atanI q11EdgeS003G007082F03AtanArgument = q11EdgeS003G007082F03AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G007082F03AtanArgument q11EdgeS003G007082F03AtanMagnitude q11EdgeS003G007082F03AtanPositive q11EdgeS003G007082F03AtanValue
    q11EdgeS003G007082F03AtanMagnitude_exact q11EdgeS003G007082F03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G007082F03AtanArgument = N3.frac (9897733218630098661847) (374431041450000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (374431041450000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 374431041449999999999 rfl
  have hInt7 : (0 : Int) * 374431041450000000000 ≤ (9897733218630098661847 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9897733218630098661847 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G007082F03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G007082F03AtanPositive.lo = N3.frac (410978840971013297228369383787105696353863462285408387959091415658079252946803438885038237440605702818932981207606236875191791101389158150174246755848342364721973474555531187) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6b72099321db8f32
  have hBridge10 : q11EdgeS003G007082F03AtanPositive.hi = N3.frac (410978840971257124305979081237447735101959534740945620297381123686587563488289858590953942549669413440715128233067522001943904845188032596000750321957413039860088911388536909) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e34204caf96a738b
  have hInt11 : 0 < ((78105926513671875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt12 : (1685534149252 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) ≤ (410978840971013297228369383787105696353863462285408387959091415658079252946803438885038237440605702818932981207606236875191791101389158150174246755848342364721973474555531187 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1372691196106796310438043530274455968297242606613118476540473689141255770473570671166951087203204031410197631717717712073914283176787387123932491319143883646613522703450112 rfl
  have hInt13 : (410978840971013297228369383787105696353863462285408387959091415658079252946803438885038237440605702818932981207606236875191791101389158150174246755848342364721973474555531187 : Int) * 1099511627776 < ((1685534149252 : Int)+1) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 266717999590587222843642192639905914598245740964313887782141089357932102155069275373772869474288346439247421798329452103580979027931226303943673918250750516353386477296549887 rfl
  have hBridge14 : (rdn q11EdgeS003G007082F03AtanPositive.lo) = N3.frac (1685534149252) 1099511627776 := root129_rdn_cert (1685534149252 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((78105926513671875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt16 : ((1685534149254 : Int)-1) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) < (410978840971257124305979081237447735101959534740945620297381123686587563488289858590953942549669413440715128233067522001943904845188032596000750321957413039860088911388536909 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1372707407916303984809759241671931821933971882509678510807247255501207294630865735667207572021211581846705185745614389420888859417639351309450861485847056898041201645584383 rfl
  have hInt17 : (410978840971257124305979081237447735101959534740945620297381123686587563488289858590953942549669413440715128233067522001943904845188032596000750321957413039860088911388536909 : Int) * 1099511627776 ≤ (1685534149254 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 266717983378777715169270476928508438744609011688417327747874315791572150630911980309272612989470338888810914244301555426234004451690374339758155548084047343101958798354415616 rfl
  have hBridge18 : (rup q11EdgeS003G007082F03AtanPositive.hi) = N3.frac (1685534149254) 1099511627776 := root129_rup_cert (1685534149254 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G007082F03AtanValue.lo = N3.frac (421383537313) (274877906944) := rfl
  have hBridge20 : q11EdgeS003G007082F03AtanValue.hi = N3.frac (842767074627) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1685534149252 : Int) * 274877906944 = (421383537313 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G007082F03AtanPositive.lo) = q11EdgeS003G007082F03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1685534149254 : Int) * 549755813888 = (842767074627 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G007082F03AtanPositive.hi) = q11EdgeS003G007082F03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G007082F03 : EV := ⟨⟨((5371850030023 : Rat) / 1099511627776), ((5371850030031 : Rat) / 1099511627776)⟩, ⟨((487253186633 : Rat) / 274877906944), ((1949012746533 : Rat) / 1099511627776)⟩, ⟨((421383537313 : Rat) / 274877906944), ((842767074627 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS003G007082F03AtU_exact : edge q11EdgeS003G007082F03U q11EdgeS003G007082Y = q11EdgeS003G007082F03 := by
  refine q11Edge082_exact q11EdgeS003G007082F03U q11EdgeS003G007082Y q11EdgeS003G007082F03LogArgument q11EdgeS003G007082F03AtanArgument q11EdgeS003G007082F03LogValue q11EdgeS003G007082F03AtanValue q11EdgeS003G007082F03
    q11EdgeS003G007082F03LogArgument_exact q11EdgeS003G007082F03AtanArgument_exact q11EdgeS003G007082F03LogValue_exact q11EdgeS003G007082F03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G007082F03U = N3.frac (29693199655890295985541) (5048122173231326045000) := rfl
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
  have hInt18 : (0 : Int) * 5048122173231326045000 ≤ (29693199655890295985541 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29693199655890295985541 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G007082F03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1009624434646265209 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1009624434646265208 rfl
  have hInt22 : (0 : Int) * 1009624434646265209 ≤ (224658624870000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 224658624870000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G007082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G007082F03LogValue.lo = N3.frac (487253186633) (137438953472) := rfl
  have hBridge25 : q11EdgeS003G007082F03LogValue.hi = N3.frac (1949012746533) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (487253186633 : Int) * (274877906944 : Int) = (487253186633 : Int) * 2 * 137438953472 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G007082F03LogValue.lo) = N3.frac (487253186633) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1949012746533 : Int) * (1099511627776 : Int) = (1949012746533 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G007082F03LogValue.hi) = N3.frac (1949012746533) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G007082F03AtanValue.lo = N3.frac (421383537313) (274877906944) := rfl
  have hBridge37 : q11EdgeS003G007082F03AtanValue.hi = N3.frac (842767074627) (549755813888) := rfl
  have hInt38 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((487253186633 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (212375279689 : Int) * 274877906944 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G007082F03LogValue.lo) - (1 : Rat)) = N3.frac (212375279689) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5048122173231326045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1387617256975423488383233556480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (29693199655890295985541 : Int) * (212375279689 : Int) * (1387617256975423488383233556480000 : Int) = (6306101581781020166230263774976749 : Int) * 5048122173231326045000 * 274877906944 := rfl
  have hBridge47 : (q11EdgeS003G007082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G007082F03LogValue.lo) - (1 : Rat))) = N3.frac (6306101581781020166230263774976749) (1387617256975423488383233556480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1009624434646265209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2168151964024099200598802432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (224658624870000000 : Int) * (421383537313 : Int) * (2168151964024099200598802432 : Int) = (739589422153085271674296875 : Int) * 1009624434646265209 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS003G007082Y * q11EdgeS003G007082F03AtanValue.lo) = N3.frac (739589422153085271674296875) (2168151964024099200598802432) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1387617256975423488383233556480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2168151964024099200598802432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1387617256975423488383233556480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((6306101581781020166230263774976749 : Int) * 2168151964024099200598802432 + (739589422153085271674296875 : Int) * 1387617256975423488383233556480000) * (1387617256975423488383233556480000 : Int) = (6779438811958994740101813774976749 : Int) * 1387617256975423488383233556480000 * 2168151964024099200598802432 := rfl
  have hBridge57 : ((q11EdgeS003G007082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G007082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS003G007082Y * q11EdgeS003G007082F03AtanValue.lo)) = N3.frac (6779438811958994740101813774976749) (1387617256975423488383233556480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1949012746533 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (849501118757 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G007082F03LogValue.hi) - (1 : Rat)) = N3.frac (849501118757) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5048122173231326045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5550469027901693953532934225920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (29693199655890295985541 : Int) * (849501118757 : Int) * (5550469027901693953532934225920000 : Int) = (25224406327153773864576945395892537 : Int) * 5048122173231326045000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS003G007082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G007082F03LogValue.hi) - (1 : Rat))) = N3.frac (25224406327153773864576945395892537) (5550469027901693953532934225920000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1009624434646265209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4336303928048198401197604864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (224658624870000000 : Int) * (842767074627 : Int) * (4336303928048198401197604864 : Int) = (1479178844307925688855390625 : Int) * 1009624434646265209 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS003G007082Y * q11EdgeS003G007082F03AtanValue.hi) = N3.frac (1479178844307925688855390625) (4336303928048198401197604864) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5550469027901693953532934225920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4336303928048198401197604864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5550469027901693953532934225920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((25224406327153773864576945395892537 : Int) * 4336303928048198401197604864 + (1479178844307925688855390625 : Int) * 5550469027901693953532934225920000) * (5550469027901693953532934225920000 : Int) = (27117755247867918746311845395892537 : Int) * 5550469027901693953532934225920000 * 4336303928048198401197604864 := rfl
  have hBridge77 : ((q11EdgeS003G007082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G007082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS003G007082Y * q11EdgeS003G007082F03AtanValue.hi)) = N3.frac (27117755247867918746311845395892537) (5550469027901693953532934225920000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1387617256975423488383233556480000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (5371850030023 : Int) * 1387617256975423488383233556480000 ≤ (6779438811958994740101813774976749 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 964309809354755587795603343540224 rfl
  have hInt80 : (6779438811958994740101813774976749 : Int) * 1099511627776 < ((5371850030023 : Int)+1) * 1387617256975423488383233556480000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 423307447620667900587630212939775 rfl
  have hBridge81 : (rdn ((q11EdgeS003G007082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G007082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS003G007082Y * q11EdgeS003G007082F03AtanValue.lo))) = N3.frac (5371850030023) 1099511627776 := root129_rdn_cert (5371850030023 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5550469027901693953532934225920000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((5371850030031 : Int)-1) * 5550469027901693953532934225920000 < (27117755247867918746311845395892537 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 122122032880181645887696862707711 rfl
  have hInt84 : (27117755247867918746311845395892537 : Int) * 1099511627776 ≤ (5371850030031 : Int) * 5550469027901693953532934225920000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5428346995021512307645237363212288 rfl
  have hBridge85 : (rup ((q11EdgeS003G007082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G007082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS003G007082Y * q11EdgeS003G007082F03AtanValue.hi))) = N3.frac (5371850030031) 1099511627776 := root129_rup_cert (5371850030031 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G007082F03.g.lo = N3.frac (5371850030023) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (5371850030023 : Int) * 1099511627776 = (5371850030023 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G007082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G007082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS003G007082Y * q11EdgeS003G007082F03AtanValue.lo))) = q11EdgeS003G007082F03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G007082F03.g.hi = N3.frac (5371850030031) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5371850030031 : Int) * 1099511627776 = (5371850030031 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G007082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G007082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS003G007082Y * q11EdgeS003G007082F03AtanValue.hi))) = q11EdgeS003G007082F03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G007082F03.l.lo = N3.frac (487253186633) (274877906944) := rfl
  have hInt97 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (487253186633 : Int) * 274877906944 = (487253186633 : Int) * 274877906944 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G007082F03LogValue.lo) = q11EdgeS003G007082F03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G007082F03.l.hi = N3.frac (1949012746533) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1949012746533 : Int) * 1099511627776 = (1949012746533 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G007082F03LogValue.hi) = q11EdgeS003G007082F03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G007082F03.a.lo = N3.frac (421383537313) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (421383537313 : Int) * 274877906944 = (421383537313 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS003G007082F03AtanValue.lo = q11EdgeS003G007082F03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G007082F03.a.hi = N3.frac (842767074627) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (842767074627 : Int) * 549755813888 = (842767074627 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS003G007082F03AtanValue.hi = q11EdgeS003G007082F03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G007082F03_exact : edge (q11EdgeS003G007082X + frequencyEdge 3) q11EdgeS003G007082Y = q11EdgeS003G007082F03 := by
  rw [q11EdgeS003G007082F03U_exact]
  exact q11EdgeS003G007082F03AtU_exact

end Li2Lean.P0.Q11Data
end
