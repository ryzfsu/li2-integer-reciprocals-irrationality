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
def q11EdgeS003G007082P08U : Rat := ((5714619333041497271791 : Rat) / 5048122173231326045000)
def q11EdgeS003G007082P08LogArgument : Rat := ((33918661564783631675211430294372096124347681 : Rat) / 25483537475869766202967303309095342025000000)
def q11EdgeS003G007082P08AtanArgument : Rat := ((5714619333041497271791 : Rat) / 1123293124350000000000)
theorem q11EdgeS003G007082P08U_exact : q11EdgeS003G007082X - pinnedEdge 8 = q11EdgeS003G007082P08U := by
  have hBridge1 : q11EdgeS003G007082X = N3.frac (12024772049580654828041) (5048122173231326045000) := rfl
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5048122173231326045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5048122173231326045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12024772049580654828041 : Int) * 32 - (40 : Int) * 5048122173231326045000) * (5048122173231326045000 : Int) = (5714619333041497271791 : Int) * 5048122173231326045000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G007082X - pinnedEdge 8) = N3.frac (5714619333041497271791) (5048122173231326045000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G007082P08U = N3.frac (5714619333041497271791) (5048122173231326045000) := rfl
  have hInt9 : (5048122173231326045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5048122173231326045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5714619333041497271791 : Int) * 5048122173231326045000 = (5714619333041497271791 : Int) * 5048122173231326045000 := rfl
  have hBridge12 : (q11EdgeS003G007082X - pinnedEdge 8) = q11EdgeS003G007082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G007082P08LogArgument_exact : q11EdgeS003G007082P08U ^ 2 + q11EdgeS003G007082Y ^ 2 = q11EdgeS003G007082P08LogArgument := by
  have hBridge1 : q11EdgeS003G007082P08U = N3.frac (5714619333041497271791) (5048122173231326045000) := rfl
  have hInt2 : (5048122173231326045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5048122173231326045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25483537475869766202967303309095342025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5714619333041497271791 : Int) * (5714619333041497271791 : Int) * (25483537475869766202967303309095342025000000 : Int) = (32656874121571647112288930294372096124347681 : Int) * 5048122173231326045000 * 5048122173231326045000 := rfl
  have hBridge6 : (q11EdgeS003G007082P08U * q11EdgeS003G007082P08U) = N3.frac (32656874121571647112288930294372096124347681) (25483537475869766202967303309095342025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082P08U ^ 2) = (q11EdgeS003G007082P08U * q11EdgeS003G007082P08U) := pow_two q11EdgeS003G007082P08U
  have hBridge8 : (q11EdgeS003G007082P08U ^ 2) = N3.frac (32656874121571647112288930294372096124347681) (25483537475869766202967303309095342025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((32656874121571647112288930294372096124347681 : Int) * 1019341499034790648118692132363813681 + (50471497728479382516900000000000000 : Int) * 25483537475869766202967303309095342025000000) * (25483537475869766202967303309095342025000000 : Int) = (33918661564783631675211430294372096124347681 : Int) * 25483537475869766202967303309095342025000000 * 1019341499034790648118692132363813681 := rfl
  have hBridge21 : ((q11EdgeS003G007082P08U ^ 2) + (q11EdgeS003G007082Y ^ 2)) = N3.frac (33918661564783631675211430294372096124347681) (25483537475869766202967303309095342025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G007082P08LogArgument = N3.frac (33918661564783631675211430294372096124347681) (25483537475869766202967303309095342025000000) := rfl
  have hInt23 : (25483537475869766202967303309095342025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25483537475869766202967303309095342025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (33918661564783631675211430294372096124347681 : Int) * 25483537475869766202967303309095342025000000 = (33918661564783631675211430294372096124347681 : Int) * 25483537475869766202967303309095342025000000 := rfl
  have hBridge26 : ((q11EdgeS003G007082P08U ^ 2) + (q11EdgeS003G007082Y ^ 2)) = q11EdgeS003G007082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G007082P08AtanArgument_exact : q11EdgeS003G007082P08U / q11EdgeS003G007082Y = q11EdgeS003G007082P08AtanArgument := by
  have hBridge1 : q11EdgeS003G007082P08U = N3.frac (5714619333041497271791) (5048122173231326045000) := rfl
  have hBridge2 : q11EdgeS003G007082Y = N3.frac (224658624870000000) (1009624434646265209) := rfl
  have hInt3 : (5048122173231326045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1009624434646265209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1123293124350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (224658624870000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (5714619333041497271791 : Int) * 1009624434646265209 * (1123293124350000000000 : Int) = (5714619333041497271791 : Int) * 5048122173231326045000 * (224658624870000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G007082P08U / q11EdgeS003G007082Y) = N3.frac (5714619333041497271791) (1123293124350000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G007082P08AtanArgument = N3.frac (5714619333041497271791) (1123293124350000000000) := rfl
  have hInt10 : (1123293124350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1123293124350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5714619333041497271791 : Int) * 1123293124350000000000 = (5714619333041497271791 : Int) * 1123293124350000000000 := rfl
  have hBridge13 : (q11EdgeS003G007082P08U / q11EdgeS003G007082Y) = q11EdgeS003G007082P08AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G007082P08LogK : Int := 0
def q11EdgeS003G007082P08LogDown : Rat := ((365863283545 : Rat) / 274877906944)
def q11EdgeS003G007082P08LogUp : Rat := ((1463453134181 : Rat) / 1099511627776)
def q11EdgeS003G007082P08LogY : Rat := ((90985376601 : Rat) / 640741190489)
theorem q11EdgeS003G007082P08LogK_exact : logRed q11EdgeS003G007082P08LogArgument = q11EdgeS003G007082P08LogK := by
  have hBridge1 : q11EdgeS003G007082P08LogArgument = N3.frac (33918661564783631675211430294372096124347681) (25483537475869766202967303309095342025000000) := rfl
  have hInt2 : (25483537475869766202967303309095342025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (6444290033864234151957802248739998691162721 : Int) * 33918661564783631675211430294372096124347681 + (-8577368541982168503899263770830545296189262 : Int) * 25483537475869766202967303309095342025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G007082P08LogArgument.num = (33918661564783631675211430294372096124347681 : Int) ∧ q11EdgeS003G007082P08LogArgument.den = (25483537475869766202967303309095342025000000 : Nat) := N3.canonical hInt2 (6444290033864234151957802248739998691162721) (-8577368541982168503899263770830545296189262) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 33918661564783631675211430294372096124347681 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (33918661564783631675211430294372096124347681 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 33918661564783631675211430294372096124347681 = 144 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25483537475869766202967303309095342025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25483537475869766202967303309095342025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25483537475869766202967303309095342025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (25483537475869766202967303309095342025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25483537475869766202967303309095342025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (33918661564783631675211430294372096124347681 : Int) * 1 * (25483537475869766202967303309095342025000000 : Int) = (33918661564783631675211430294372096124347681 : Int) * 25483537475869766202967303309095342025000000 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS003G007082P08LogArgument / pow2z (0 : Int)) = N3.frac (33918661564783631675211430294372096124347681) (25483537475869766202967303309095342025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (25483537475869766202967303309095342025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25483537475869766202967303309095342024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (33918661564783631675211430294372096124347681 : Int) * 3 ≤ (4 : Int) * 25483537475869766202967303309095342025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 178165209128169786234922353265079726956957 rfl
  have hBridge42 : (q11EdgeS003G007082P08LogArgument / pow2z (0 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (25483537475869766202967303309095342025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25483537475869766202967303309095342024999999 rfl
  have hInt45 : (2 : Int) * 25483537475869766202967303309095342025000000 ≤ (33918661564783631675211430294372096124347681 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 50788909742611362619699684264925604323043043 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G007082P08LogArgument / pow2z (0 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (144 : Int) - 144 = 0 := rfl
  have he : (Nat.log2 q11EdgeS003G007082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G007082P08LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 33918661564783631675211430294372096124347681 : Int) - (Nat.log2 25483537475869766202967303309095342025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G007082P08LogArgument (0) he hBridge42 hBridge46
theorem q11EdgeS003G007082P08LogDown_exact : rdn (q11EdgeS003G007082P08LogArgument / pow2z q11EdgeS003G007082P08LogK) = q11EdgeS003G007082P08LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt3 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G007082P08LogK = pow2z (0 : Int) := by simp only [q11EdgeS003G007082P08LogK]
  have hBridge8 : pow2z q11EdgeS003G007082P08LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G007082P08LogArgument = N3.frac (33918661564783631675211430294372096124347681) (25483537475869766202967303309095342025000000) := rfl
  have hInt10 : (25483537475869766202967303309095342025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25483537475869766202967303309095342025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (33918661564783631675211430294372096124347681 : Int) * 1 * (25483537475869766202967303309095342025000000 : Int) = (33918661564783631675211430294372096124347681 : Int) * 25483537475869766202967303309095342025000000 * (1 : Int) := rfl
  have hBridge15 : (q11EdgeS003G007082P08LogArgument / pow2z q11EdgeS003G007082P08LogK) = N3.frac (33918661564783631675211430294372096124347681) (25483537475869766202967303309095342025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (25483537475869766202967303309095342025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1463453134180 : Int) * 25483537475869766202967303309095342025000000 ≤ (33918661564783631675211430294372096124347681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23402669216215428167958674589341727980787456 rfl
  have hInt18 : (33918661564783631675211430294372096124347681 : Int) * 1099511627776 < ((1463453134180 : Int)+1) * 25483537475869766202967303309095342025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2080868259654338035008628719753614044212543 rfl
  have hBridge19 : (rdn (q11EdgeS003G007082P08LogArgument / pow2z q11EdgeS003G007082P08LogK)) = N3.frac (1463453134180) 1099511627776 := root129_rdn_cert (1463453134180 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G007082P08LogDown = N3.frac (365863283545) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1463453134180 : Int) * 274877906944 = (365863283545 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G007082P08LogArgument / pow2z q11EdgeS003G007082P08LogK)) = q11EdgeS003G007082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G007082P08LogUp_exact : rup (q11EdgeS003G007082P08LogArgument / pow2z q11EdgeS003G007082P08LogK) = q11EdgeS003G007082P08LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt3 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G007082P08LogK = pow2z (0 : Int) := by simp only [q11EdgeS003G007082P08LogK]
  have hBridge8 : pow2z q11EdgeS003G007082P08LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G007082P08LogArgument = N3.frac (33918661564783631675211430294372096124347681) (25483537475869766202967303309095342025000000) := rfl
  have hInt10 : (25483537475869766202967303309095342025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25483537475869766202967303309095342025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (33918661564783631675211430294372096124347681 : Int) * 1 * (25483537475869766202967303309095342025000000 : Int) = (33918661564783631675211430294372096124347681 : Int) * 25483537475869766202967303309095342025000000 * (1 : Int) := rfl
  have hBridge15 : (q11EdgeS003G007082P08LogArgument / pow2z q11EdgeS003G007082P08LogK) = N3.frac (33918661564783631675211430294372096124347681) (25483537475869766202967303309095342025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (25483537475869766202967303309095342025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1463453134181 : Int)-1) * 25483537475869766202967303309095342025000000 < (33918661564783631675211430294372096124347681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23402669216215428167958674589341727980787455 rfl
  have hInt18 : (33918661564783631675211430294372096124347681 : Int) * 1099511627776 ≤ (1463453134181 : Int) * 25483537475869766202967303309095342025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2080868259654338035008628719753614044212544 rfl
  have hBridge19 : (rup (q11EdgeS003G007082P08LogArgument / pow2z q11EdgeS003G007082P08LogK)) = N3.frac (1463453134181) 1099511627776 := root129_rup_cert (1463453134181 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G007082P08LogUp = N3.frac (1463453134181) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1463453134181 : Int) * 1099511627776 = (1463453134181 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G007082P08LogArgument / pow2z q11EdgeS003G007082P08LogK)) = q11EdgeS003G007082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G007082P08LogY_exact : logCoordinate q11EdgeS003G007082P08LogDown = q11EdgeS003G007082P08LogY := by
  have hBridge1 : q11EdgeS003G007082P08LogDown = N3.frac (365863283545) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((365863283545 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (90985376601 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS003G007082P08LogDown - (1 : Rat)) = N3.frac (90985376601) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((365863283545 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (640741190489 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS003G007082P08LogDown + (1 : Rat)) = N3.frac (640741190489) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (640741190489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (640741190489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (90985376601 : Int) * 274877906944 * (640741190489 : Int) = (90985376601 : Int) * 274877906944 * (640741190489 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G007082P08LogDown - (1 : Rat)) / (q11EdgeS003G007082P08LogDown + (1 : Rat))) = N3.frac (90985376601) (640741190489) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G007082P08LogDown = ((q11EdgeS003G007082P08LogDown - (1 : Rat)) / (q11EdgeS003G007082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G007082P08LogDown = N3.frac (90985376601) (640741190489) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G007082P08LogY = N3.frac (90985376601) (640741190489) := rfl
  have hInt23 : (640741190489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (640741190489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (90985376601 : Int) * 640741190489 = (90985376601 : Int) * 640741190489 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G007082P08LogDown = q11EdgeS003G007082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G007082P08LogH0 : Rat := ((645853473274259942513866162269029832700916867406901063409115053837509389375449257632298523473598865757839237931516225876 : Rat) / 641488872857526284242447302442641145620790715024129069282710971279983142101549119826626663790611459647131000260552578055)
def q11EdgeS003G007082P08LogH1 : Rat := ((1581694303332943386968750595673598954018268431699337895287145627061786839329676420192582093451863 : Rat) / 4687541165577487696373310923910248234608085449888740432303341550963509792362977810580883584555365)
def q11EdgeS003G007082P08LogH2 : Rat := ((772320068913699815712373853725456919157870453823164712807251140310155936 : Rat) / 3805910335003448490369726652453857533967110729082759410007002578552570855)
def q11EdgeS003G007082P08LogH3 : Rat := ((1883614954554834185973254811255494030498439421271 : Rat) / 12978404340149744485319572644332149702068993533357)
def q11EdgeS003G007082P08LogH4 : Rat := ((4590547053878903009469140 : Rat) / 40644378045736837421852979)
def q11EdgeS003G007082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G007082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G007082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G007082P08LogP1 : Rat := ((8278338755225798313201 : Rat) / 410549273189260984059121)
def q11EdgeS003G007082P08LogP2 : Rat := ((68530892546273419879021917687754416890866401 : Rat) / 168550705716230447861293151225092853273623292641)
def q11EdgeS003G007082P08LogP3 : Rat := ((567321943696030042550002074736182148769689146473165731249245659601 : Rat) / 69198369727335427097631393680979227890311104165141080181945501428228561)
def q11EdgeS003G007082P08LogP4 : Rat := ((4696483233188873778814457479706953808073773496826562887249303148717093501196576430692801 : Rat) / 28409340397439319371959460144910595361261123938719638983656615460384907832502895821702324754881)
def q11EdgeS003G007082P08LogP5 : Rat := ((38879079162575614029993847748054905020841718895524286613510978829159684663657275299249372250969262749613966001 : Rat) / 11663434051955023349862678226229839011287103909529619441503835841454238947300893087756848432556571993584200004737319601)
def q11EdgeS003G007082P08LogP6 : Rat := ((321854187799041481736137523518881836743796494236074823792174435325276785270651840896807182504762624889634152001492065491937563479201 : Rat) / 4788414372921012071165815923135209618429824645183561738290193454300228104711912502349206555428325750663941063585267590741281330687822456130721)
theorem q11EdgeS003G007082P08LogH6_exact : hsum (q11EdgeS003G007082P08LogY ^ 2) 6 0 = q11EdgeS003G007082P08LogH6 := by
  have hBridge1 : q11EdgeS003G007082P08LogY = N3.frac (90985376601) (640741190489) := rfl
  have hInt2 : (640741190489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (640741190489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (410549273189260984059121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (90985376601 : Int) * (90985376601 : Int) * (410549273189260984059121 : Int) = (8278338755225798313201 : Int) * 640741190489 * 640741190489 := rfl
  have hBridge6 : (q11EdgeS003G007082P08LogY * q11EdgeS003G007082P08LogY) = N3.frac (8278338755225798313201) (410549273189260984059121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082P08LogY ^ 2) = (q11EdgeS003G007082P08LogY * q11EdgeS003G007082P08LogY) := pow_two q11EdgeS003G007082P08LogY
  have hBridge8 : (q11EdgeS003G007082P08LogY ^ 2) = N3.frac (8278338755225798313201) (410549273189260984059121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G007082P08LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G007082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G007082P08LogH5_exact : hsum (q11EdgeS003G007082P08LogY ^ 2) 5 1 = q11EdgeS003G007082P08LogH5 := by
  have hBridge1 : q11EdgeS003G007082P08LogY = N3.frac (90985376601) (640741190489) := rfl
  have hInt2 : (640741190489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (640741190489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (410549273189260984059121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (90985376601 : Int) * (90985376601 : Int) * (410549273189260984059121 : Int) = (8278338755225798313201 : Int) * 640741190489 * 640741190489 := rfl
  have hBridge6 : (q11EdgeS003G007082P08LogY * q11EdgeS003G007082P08LogY) = N3.frac (8278338755225798313201) (410549273189260984059121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082P08LogY ^ 2) = (q11EdgeS003G007082P08LogY * q11EdgeS003G007082P08LogY) := pow_two q11EdgeS003G007082P08LogY
  have hBridge8 : (q11EdgeS003G007082P08LogY ^ 2) = N3.frac (8278338755225798313201) (410549273189260984059121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G007082P08LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G007082P08LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (410549273189260984059121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8278338755225798313201 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 410549273189260984059121 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G007082P08LogY ^ 2) * q11EdgeS003G007082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G007082P08LogY ^ 2) * q11EdgeS003G007082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G007082P08LogY ^ 2) * q11EdgeS003G007082P08LogH6)) = q11EdgeS003G007082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G007082P08LogY ^ 2) 5 0 q11EdgeS003G007082P08LogH6 q11EdgeS003G007082P08LogH5 q11EdgeS003G007082P08LogH6_exact hBridge32
theorem q11EdgeS003G007082P08LogH4_exact : hsum (q11EdgeS003G007082P08LogY ^ 2) 4 2 = q11EdgeS003G007082P08LogH4 := by
  have hBridge1 : q11EdgeS003G007082P08LogY = N3.frac (90985376601) (640741190489) := rfl
  have hInt2 : (640741190489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (640741190489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (410549273189260984059121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (90985376601 : Int) * (90985376601 : Int) * (410549273189260984059121 : Int) = (8278338755225798313201 : Int) * 640741190489 * 640741190489 := rfl
  have hBridge6 : (q11EdgeS003G007082P08LogY * q11EdgeS003G007082P08LogY) = N3.frac (8278338755225798313201) (410549273189260984059121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082P08LogY ^ 2) = (q11EdgeS003G007082P08LogY * q11EdgeS003G007082P08LogY) := pow_two q11EdgeS003G007082P08LogY
  have hBridge8 : (q11EdgeS003G007082P08LogY ^ 2) = N3.frac (8278338755225798313201) (410549273189260984059121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G007082P08LogH4 = N3.frac (4590547053878903009469140) (40644378045736837421852979) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G007082P08LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (410549273189260984059121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4516042005081870824650331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8278338755225798313201 : Int) * (1 : Int) * (4516042005081870824650331 : Int) = (8278338755225798313201 : Int) * 410549273189260984059121 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G007082P08LogY ^ 2) * q11EdgeS003G007082P08LogH5) = N3.frac (8278338755225798313201) (4516042005081870824650331) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4516042005081870824650331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (40644378045736837421852979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4516042005081870824650331 + (8278338755225798313201 : Int) * 9) * (40644378045736837421852979 : Int) = (4590547053878903009469140 : Int) * 9 * 4516042005081870824650331 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G007082P08LogY ^ 2) * q11EdgeS003G007082P08LogH5)) = N3.frac (4590547053878903009469140) (40644378045736837421852979) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (40644378045736837421852979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (40644378045736837421852979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4590547053878903009469140 : Int) * 40644378045736837421852979 = (4590547053878903009469140 : Int) * 40644378045736837421852979 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G007082P08LogY ^ 2) * q11EdgeS003G007082P08LogH5)) = q11EdgeS003G007082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G007082P08LogY ^ 2) 4 1 q11EdgeS003G007082P08LogH5 q11EdgeS003G007082P08LogH4 q11EdgeS003G007082P08LogH5_exact hBridge32
theorem q11EdgeS003G007082P08LogH3_exact : hsum (q11EdgeS003G007082P08LogY ^ 2) 3 3 = q11EdgeS003G007082P08LogH3 := by
  have hBridge1 : q11EdgeS003G007082P08LogY = N3.frac (90985376601) (640741190489) := rfl
  have hInt2 : (640741190489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (640741190489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (410549273189260984059121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (90985376601 : Int) * (90985376601 : Int) * (410549273189260984059121 : Int) = (8278338755225798313201 : Int) * 640741190489 * 640741190489 := rfl
  have hBridge6 : (q11EdgeS003G007082P08LogY * q11EdgeS003G007082P08LogY) = N3.frac (8278338755225798313201) (410549273189260984059121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082P08LogY ^ 2) = (q11EdgeS003G007082P08LogY * q11EdgeS003G007082P08LogY) := pow_two q11EdgeS003G007082P08LogY
  have hBridge8 : (q11EdgeS003G007082P08LogY ^ 2) = N3.frac (8278338755225798313201) (410549273189260984059121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G007082P08LogH3 = N3.frac (1883614954554834185973254811255494030498439421271) (12978404340149744485319572644332149702068993533357) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G007082P08LogH4 = N3.frac (4590547053878903009469140) (40644378045736837421852979) := rfl
  have hInt19 : (410549273189260984059121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (40644378045736837421852979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1854057762878534926474224663476021386009856219051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8278338755225798313201 : Int) * (4590547053878903009469140 : Int) * (1854057762878534926474224663476021386009856219051 : Int) = (4222455953757037071290021111353234926940457460 : Int) * 410549273189260984059121 * 40644378045736837421852979 := rfl
  have hBridge23 : ((q11EdgeS003G007082P08LogY ^ 2) * q11EdgeS003G007082P08LogH4) = N3.frac (4222455953757037071290021111353234926940457460) (1854057762878534926474224663476021386009856219051) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1854057762878534926474224663476021386009856219051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (12978404340149744485319572644332149702068993533357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1854057762878534926474224663476021386009856219051 + (4222455953757037071290021111353234926940457460 : Int) * 7) * (12978404340149744485319572644332149702068993533357 : Int) = (1883614954554834185973254811255494030498439421271 : Int) * 7 * 1854057762878534926474224663476021386009856219051 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G007082P08LogY ^ 2) * q11EdgeS003G007082P08LogH4)) = N3.frac (1883614954554834185973254811255494030498439421271) (12978404340149744485319572644332149702068993533357) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (12978404340149744485319572644332149702068993533357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12978404340149744485319572644332149702068993533357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1883614954554834185973254811255494030498439421271 : Int) * 12978404340149744485319572644332149702068993533357 = (1883614954554834185973254811255494030498439421271 : Int) * 12978404340149744485319572644332149702068993533357 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G007082P08LogY ^ 2) * q11EdgeS003G007082P08LogH4)) = q11EdgeS003G007082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G007082P08LogY ^ 2) 3 2 q11EdgeS003G007082P08LogH4 q11EdgeS003G007082P08LogH3 q11EdgeS003G007082P08LogH4_exact hBridge32
theorem q11EdgeS003G007082P08LogH2_exact : hsum (q11EdgeS003G007082P08LogY ^ 2) 2 4 = q11EdgeS003G007082P08LogH2 := by
  have hBridge1 : q11EdgeS003G007082P08LogY = N3.frac (90985376601) (640741190489) := rfl
  have hInt2 : (640741190489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (640741190489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (410549273189260984059121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (90985376601 : Int) * (90985376601 : Int) * (410549273189260984059121 : Int) = (8278338755225798313201 : Int) * 640741190489 * 640741190489 := rfl
  have hBridge6 : (q11EdgeS003G007082P08LogY * q11EdgeS003G007082P08LogY) = N3.frac (8278338755225798313201) (410549273189260984059121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082P08LogY ^ 2) = (q11EdgeS003G007082P08LogY * q11EdgeS003G007082P08LogY) := pow_two q11EdgeS003G007082P08LogY
  have hBridge8 : (q11EdgeS003G007082P08LogY ^ 2) = N3.frac (8278338755225798313201) (410549273189260984059121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G007082P08LogH2 = N3.frac (772320068913699815712373853725456919157870453823164712807251140310155936) (3805910335003448490369726652453857533967110729082759410007002578552570855) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G007082P08LogH3 = N3.frac (1883614954554834185973254811255494030498439421271) (12978404340149744485319572644332149702068993533357) := rfl
  have hInt19 : (410549273189260984059121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (12978404340149744485319572644332149702068993533357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (761182067000689698073945330490771506793422145816551882001400515710514171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8278338755225798313201 : Int) * (1883614954554834185973254811255494030498439421271 : Int) * (761182067000689698073945330490771506793422145816551882001400515710514171 : Int) = (2227600382602023527685704646937082472889661601322566161170124919928353 : Int) * 410549273189260984059121 * 12978404340149744485319572644332149702068993533357 := rfl
  have hBridge23 : ((q11EdgeS003G007082P08LogY ^ 2) * q11EdgeS003G007082P08LogH3) = N3.frac (2227600382602023527685704646937082472889661601322566161170124919928353) (761182067000689698073945330490771506793422145816551882001400515710514171) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (761182067000689698073945330490771506793422145816551882001400515710514171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3805910335003448490369726652453857533967110729082759410007002578552570855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 761182067000689698073945330490771506793422145816551882001400515710514171 + (2227600382602023527685704646937082472889661601322566161170124919928353 : Int) * 5) * (3805910335003448490369726652453857533967110729082759410007002578552570855 : Int) = (772320068913699815712373853725456919157870453823164712807251140310155936 : Int) * 5 * 761182067000689698073945330490771506793422145816551882001400515710514171 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G007082P08LogY ^ 2) * q11EdgeS003G007082P08LogH3)) = N3.frac (772320068913699815712373853725456919157870453823164712807251140310155936) (3805910335003448490369726652453857533967110729082759410007002578552570855) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3805910335003448490369726652453857533967110729082759410007002578552570855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3805910335003448490369726652453857533967110729082759410007002578552570855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (772320068913699815712373853725456919157870453823164712807251140310155936 : Int) * 3805910335003448490369726652453857533967110729082759410007002578552570855 = (772320068913699815712373853725456919157870453823164712807251140310155936 : Int) * 3805910335003448490369726652453857533967110729082759410007002578552570855 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G007082P08LogY ^ 2) * q11EdgeS003G007082P08LogH3)) = q11EdgeS003G007082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G007082P08LogY ^ 2) 2 3 q11EdgeS003G007082P08LogH3 q11EdgeS003G007082P08LogH2 q11EdgeS003G007082P08LogH3_exact hBridge32
theorem q11EdgeS003G007082P08LogH1_exact : hsum (q11EdgeS003G007082P08LogY ^ 2) 1 5 = q11EdgeS003G007082P08LogH1 := by
  have hBridge1 : q11EdgeS003G007082P08LogY = N3.frac (90985376601) (640741190489) := rfl
  have hInt2 : (640741190489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (640741190489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (410549273189260984059121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (90985376601 : Int) * (90985376601 : Int) * (410549273189260984059121 : Int) = (8278338755225798313201 : Int) * 640741190489 * 640741190489 := rfl
  have hBridge6 : (q11EdgeS003G007082P08LogY * q11EdgeS003G007082P08LogY) = N3.frac (8278338755225798313201) (410549273189260984059121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082P08LogY ^ 2) = (q11EdgeS003G007082P08LogY * q11EdgeS003G007082P08LogY) := pow_two q11EdgeS003G007082P08LogY
  have hBridge8 : (q11EdgeS003G007082P08LogY ^ 2) = N3.frac (8278338755225798313201) (410549273189260984059121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G007082P08LogH1 = N3.frac (1581694303332943386968750595673598954018268431699337895287145627061786839329676420192582093451863) (4687541165577487696373310923910248234608085449888740432303341550963509792362977810580883584555365) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G007082P08LogH2 = N3.frac (772320068913699815712373853725456919157870453823164712807251140310155936) (3805910335003448490369726652453857533967110729082759410007002578552570855) := rfl
  have hInt19 : (410549273189260984059121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3805910335003448490369726652453857533967110729082759410007002578552570855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1562513721859162565457770307970082744869361816629580144101113850321169930787659270193627861518455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8278338755225798313201 : Int) * (772320068913699815712373853725456919157870453823164712807251140310155936 : Int) * (1562513721859162565457770307970082744869361816629580144101113850321169930787659270193627861518455 : Int) = (6393527157926940503660095901172069716302205023252583728677258913538969514005716666318077311136 : Int) * 410549273189260984059121 * 3805910335003448490369726652453857533967110729082759410007002578552570855 := rfl
  have hBridge23 : ((q11EdgeS003G007082P08LogY ^ 2) * q11EdgeS003G007082P08LogH2) = N3.frac (6393527157926940503660095901172069716302205023252583728677258913538969514005716666318077311136) (1562513721859162565457770307970082744869361816629580144101113850321169930787659270193627861518455) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1562513721859162565457770307970082744869361816629580144101113850321169930787659270193627861518455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4687541165577487696373310923910248234608085449888740432303341550963509792362977810580883584555365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1562513721859162565457770307970082744869361816629580144101113850321169930787659270193627861518455 + (6393527157926940503660095901172069716302205023252583728677258913538969514005716666318077311136 : Int) * 3) * (4687541165577487696373310923910248234608085449888740432303341550963509792362977810580883584555365 : Int) = (1581694303332943386968750595673598954018268431699337895287145627061786839329676420192582093451863 : Int) * 3 * 1562513721859162565457770307970082744869361816629580144101113850321169930787659270193627861518455 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G007082P08LogY ^ 2) * q11EdgeS003G007082P08LogH2)) = N3.frac (1581694303332943386968750595673598954018268431699337895287145627061786839329676420192582093451863) (4687541165577487696373310923910248234608085449888740432303341550963509792362977810580883584555365) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4687541165577487696373310923910248234608085449888740432303341550963509792362977810580883584555365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4687541165577487696373310923910248234608085449888740432303341550963509792362977810580883584555365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1581694303332943386968750595673598954018268431699337895287145627061786839329676420192582093451863 : Int) * 4687541165577487696373310923910248234608085449888740432303341550963509792362977810580883584555365 = (1581694303332943386968750595673598954018268431699337895287145627061786839329676420192582093451863 : Int) * 4687541165577487696373310923910248234608085449888740432303341550963509792362977810580883584555365 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G007082P08LogY ^ 2) * q11EdgeS003G007082P08LogH2)) = q11EdgeS003G007082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G007082P08LogY ^ 2) 1 4 q11EdgeS003G007082P08LogH2 q11EdgeS003G007082P08LogH1 q11EdgeS003G007082P08LogH2_exact hBridge32
theorem q11EdgeS003G007082P08LogH0_exact : hsum (q11EdgeS003G007082P08LogY ^ 2) 0 6 = q11EdgeS003G007082P08LogH0 := by
  have hBridge1 : q11EdgeS003G007082P08LogY = N3.frac (90985376601) (640741190489) := rfl
  have hInt2 : (640741190489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (640741190489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (410549273189260984059121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (90985376601 : Int) * (90985376601 : Int) * (410549273189260984059121 : Int) = (8278338755225798313201 : Int) * 640741190489 * 640741190489 := rfl
  have hBridge6 : (q11EdgeS003G007082P08LogY * q11EdgeS003G007082P08LogY) = N3.frac (8278338755225798313201) (410549273189260984059121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082P08LogY ^ 2) = (q11EdgeS003G007082P08LogY * q11EdgeS003G007082P08LogY) := pow_two q11EdgeS003G007082P08LogY
  have hBridge8 : (q11EdgeS003G007082P08LogY ^ 2) = N3.frac (8278338755225798313201) (410549273189260984059121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G007082P08LogH0 = N3.frac (645853473274259942513866162269029832700916867406901063409115053837509389375449257632298523473598865757839237931516225876) (641488872857526284242447302442641145620790715024129069282710971279983142101549119826626663790611459647131000260552578055) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G007082P08LogH1 = N3.frac (1581694303332943386968750595673598954018268431699337895287145627061786839329676420192582093451863) (4687541165577487696373310923910248234608085449888740432303341550963509792362977810580883584555365) := rfl
  have hInt19 : (410549273189260984059121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4687541165577487696373310923910248234608085449888740432303341550963509792362977810580883584555365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (641488872857526284242447302442641145620790715024129069282710971279983142101549119826626663790611459647131000260552578055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8278338755225798313201 : Int) * (1581694303332943386968750595673598954018268431699337895287145627061786839329676420192582093451863 : Int) * (641488872857526284242447302442641145620790715024129069282710971279983142101549119826626663790611459647131000260552578055 : Int) = (4364600416733658271418859826388687080126152382771994126404082557526247273900137805671859682987406110708237670963647821 : Int) * 410549273189260984059121 * 4687541165577487696373310923910248234608085449888740432303341550963509792362977810580883584555365 := rfl
  have hBridge23 : ((q11EdgeS003G007082P08LogY ^ 2) * q11EdgeS003G007082P08LogH1) = N3.frac (4364600416733658271418859826388687080126152382771994126404082557526247273900137805671859682987406110708237670963647821) (641488872857526284242447302442641145620790715024129069282710971279983142101549119826626663790611459647131000260552578055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (641488872857526284242447302442641145620790715024129069282710971279983142101549119826626663790611459647131000260552578055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (641488872857526284242447302442641145620790715024129069282710971279983142101549119826626663790611459647131000260552578055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 641488872857526284242447302442641145620790715024129069282710971279983142101549119826626663790611459647131000260552578055 + (4364600416733658271418859826388687080126152382771994126404082557526247273900137805671859682987406110708237670963647821 : Int) * 1) * (641488872857526284242447302442641145620790715024129069282710971279983142101549119826626663790611459647131000260552578055 : Int) = (645853473274259942513866162269029832700916867406901063409115053837509389375449257632298523473598865757839237931516225876 : Int) * 1 * 641488872857526284242447302442641145620790715024129069282710971279983142101549119826626663790611459647131000260552578055 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G007082P08LogY ^ 2) * q11EdgeS003G007082P08LogH1)) = N3.frac (645853473274259942513866162269029832700916867406901063409115053837509389375449257632298523473598865757839237931516225876) (641488872857526284242447302442641145620790715024129069282710971279983142101549119826626663790611459647131000260552578055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (641488872857526284242447302442641145620790715024129069282710971279983142101549119826626663790611459647131000260552578055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (641488872857526284242447302442641145620790715024129069282710971279983142101549119826626663790611459647131000260552578055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (645853473274259942513866162269029832700916867406901063409115053837509389375449257632298523473598865757839237931516225876 : Int) * 641488872857526284242447302442641145620790715024129069282710971279983142101549119826626663790611459647131000260552578055 = (645853473274259942513866162269029832700916867406901063409115053837509389375449257632298523473598865757839237931516225876 : Int) * 641488872857526284242447302442641145620790715024129069282710971279983142101549119826626663790611459647131000260552578055 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G007082P08LogY ^ 2) * q11EdgeS003G007082P08LogH1)) = q11EdgeS003G007082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G007082P08LogY ^ 2) 0 5 q11EdgeS003G007082P08LogH1 q11EdgeS003G007082P08LogH0 q11EdgeS003G007082P08LogH1_exact hBridge32
theorem q11EdgeS003G007082P08LogP0_exact : (q11EdgeS003G007082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G007082P08LogP0 := by
  have hBridge1 : q11EdgeS003G007082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G007082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G007082P08LogP1_exact : (q11EdgeS003G007082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G007082P08LogP1 := by
  have hBridge1 : q11EdgeS003G007082P08LogP1 = N3.frac (8278338755225798313201) (410549273189260984059121) := rfl
  have hBridge2 : q11EdgeS003G007082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G007082P08LogY = N3.frac (90985376601) (640741190489) := rfl
  have hInt4 : (640741190489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (640741190489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (410549273189260984059121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (90985376601 : Int) * (90985376601 : Int) * (410549273189260984059121 : Int) = (8278338755225798313201 : Int) * 640741190489 * 640741190489 := rfl
  have hBridge8 : (q11EdgeS003G007082P08LogY * q11EdgeS003G007082P08LogY) = N3.frac (8278338755225798313201) (410549273189260984059121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G007082P08LogY ^ 2) = (q11EdgeS003G007082P08LogY * q11EdgeS003G007082P08LogY) := pow_two q11EdgeS003G007082P08LogY
  have hBridge10 : (q11EdgeS003G007082P08LogY ^ 2) = N3.frac (8278338755225798313201) (410549273189260984059121) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (410549273189260984059121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (410549273189260984059121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (8278338755225798313201 : Int) * (410549273189260984059121 : Int) = (8278338755225798313201 : Int) * 1 * 410549273189260984059121 := rfl
  have hBridge15 : (q11EdgeS003G007082P08LogP0 * (q11EdgeS003G007082P08LogY ^ 2)) = N3.frac (8278338755225798313201) (410549273189260984059121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (410549273189260984059121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (410549273189260984059121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8278338755225798313201 : Int) * 410549273189260984059121 = (8278338755225798313201 : Int) * 410549273189260984059121 := rfl
  have hBridge19 : (q11EdgeS003G007082P08LogP0 * (q11EdgeS003G007082P08LogY ^ 2)) = q11EdgeS003G007082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G007082P08LogY ^ 2) 0 q11EdgeS003G007082P08LogP0 q11EdgeS003G007082P08LogP1 q11EdgeS003G007082P08LogP0_exact hBridge19
theorem q11EdgeS003G007082P08LogP2_exact : (q11EdgeS003G007082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G007082P08LogP2 := by
  have hBridge1 : q11EdgeS003G007082P08LogP2 = N3.frac (68530892546273419879021917687754416890866401) (168550705716230447861293151225092853273623292641) := rfl
  have hBridge2 : q11EdgeS003G007082P08LogP1 = N3.frac (8278338755225798313201) (410549273189260984059121) := rfl
  have hBridge3 : q11EdgeS003G007082P08LogY = N3.frac (90985376601) (640741190489) := rfl
  have hInt4 : (640741190489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (640741190489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (410549273189260984059121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (90985376601 : Int) * (90985376601 : Int) * (410549273189260984059121 : Int) = (8278338755225798313201 : Int) * 640741190489 * 640741190489 := rfl
  have hBridge8 : (q11EdgeS003G007082P08LogY * q11EdgeS003G007082P08LogY) = N3.frac (8278338755225798313201) (410549273189260984059121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G007082P08LogY ^ 2) = (q11EdgeS003G007082P08LogY * q11EdgeS003G007082P08LogY) := pow_two q11EdgeS003G007082P08LogY
  have hBridge10 : (q11EdgeS003G007082P08LogY ^ 2) = N3.frac (8278338755225798313201) (410549273189260984059121) := hBridge9.trans hBridge8
  have hInt11 : (410549273189260984059121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (410549273189260984059121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (168550705716230447861293151225092853273623292641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8278338755225798313201 : Int) * (8278338755225798313201 : Int) * (168550705716230447861293151225092853273623292641 : Int) = (68530892546273419879021917687754416890866401 : Int) * 410549273189260984059121 * 410549273189260984059121 := rfl
  have hBridge15 : (q11EdgeS003G007082P08LogP1 * (q11EdgeS003G007082P08LogY ^ 2)) = N3.frac (68530892546273419879021917687754416890866401) (168550705716230447861293151225092853273623292641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (168550705716230447861293151225092853273623292641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (168550705716230447861293151225092853273623292641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (68530892546273419879021917687754416890866401 : Int) * 168550705716230447861293151225092853273623292641 = (68530892546273419879021917687754416890866401 : Int) * 168550705716230447861293151225092853273623292641 := rfl
  have hBridge19 : (q11EdgeS003G007082P08LogP1 * (q11EdgeS003G007082P08LogY ^ 2)) = q11EdgeS003G007082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G007082P08LogY ^ 2) 1 q11EdgeS003G007082P08LogP1 q11EdgeS003G007082P08LogP2 q11EdgeS003G007082P08LogP1_exact hBridge19
theorem q11EdgeS003G007082P08LogP3_exact : (q11EdgeS003G007082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G007082P08LogP3 := by
  have hBridge1 : q11EdgeS003G007082P08LogP3 = N3.frac (567321943696030042550002074736182148769689146473165731249245659601) (69198369727335427097631393680979227890311104165141080181945501428228561) := rfl
  have hBridge2 : q11EdgeS003G007082P08LogP2 = N3.frac (68530892546273419879021917687754416890866401) (168550705716230447861293151225092853273623292641) := rfl
  have hBridge3 : q11EdgeS003G007082P08LogY = N3.frac (90985376601) (640741190489) := rfl
  have hInt4 : (640741190489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (640741190489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (410549273189260984059121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (90985376601 : Int) * (90985376601 : Int) * (410549273189260984059121 : Int) = (8278338755225798313201 : Int) * 640741190489 * 640741190489 := rfl
  have hBridge8 : (q11EdgeS003G007082P08LogY * q11EdgeS003G007082P08LogY) = N3.frac (8278338755225798313201) (410549273189260984059121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G007082P08LogY ^ 2) = (q11EdgeS003G007082P08LogY * q11EdgeS003G007082P08LogY) := pow_two q11EdgeS003G007082P08LogY
  have hBridge10 : (q11EdgeS003G007082P08LogY ^ 2) = N3.frac (8278338755225798313201) (410549273189260984059121) := hBridge9.trans hBridge8
  have hInt11 : (168550705716230447861293151225092853273623292641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (410549273189260984059121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (69198369727335427097631393680979227890311104165141080181945501428228561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (68530892546273419879021917687754416890866401 : Int) * (8278338755225798313201 : Int) * (69198369727335427097631393680979227890311104165141080181945501428228561 : Int) = (567321943696030042550002074736182148769689146473165731249245659601 : Int) * 168550705716230447861293151225092853273623292641 * 410549273189260984059121 := rfl
  have hBridge15 : (q11EdgeS003G007082P08LogP2 * (q11EdgeS003G007082P08LogY ^ 2)) = N3.frac (567321943696030042550002074736182148769689146473165731249245659601) (69198369727335427097631393680979227890311104165141080181945501428228561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (69198369727335427097631393680979227890311104165141080181945501428228561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (69198369727335427097631393680979227890311104165141080181945501428228561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (567321943696030042550002074736182148769689146473165731249245659601 : Int) * 69198369727335427097631393680979227890311104165141080181945501428228561 = (567321943696030042550002074736182148769689146473165731249245659601 : Int) * 69198369727335427097631393680979227890311104165141080181945501428228561 := rfl
  have hBridge19 : (q11EdgeS003G007082P08LogP2 * (q11EdgeS003G007082P08LogY ^ 2)) = q11EdgeS003G007082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G007082P08LogY ^ 2) 2 q11EdgeS003G007082P08LogP2 q11EdgeS003G007082P08LogP3 q11EdgeS003G007082P08LogP2_exact hBridge19
theorem q11EdgeS003G007082P08LogP4_exact : (q11EdgeS003G007082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G007082P08LogP4 := by
  have hBridge1 : q11EdgeS003G007082P08LogP4 = N3.frac (4696483233188873778814457479706953808073773496826562887249303148717093501196576430692801) (28409340397439319371959460144910595361261123938719638983656615460384907832502895821702324754881) := rfl
  have hBridge2 : q11EdgeS003G007082P08LogP3 = N3.frac (567321943696030042550002074736182148769689146473165731249245659601) (69198369727335427097631393680979227890311104165141080181945501428228561) := rfl
  have hBridge3 : q11EdgeS003G007082P08LogY = N3.frac (90985376601) (640741190489) := rfl
  have hInt4 : (640741190489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (640741190489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (410549273189260984059121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (90985376601 : Int) * (90985376601 : Int) * (410549273189260984059121 : Int) = (8278338755225798313201 : Int) * 640741190489 * 640741190489 := rfl
  have hBridge8 : (q11EdgeS003G007082P08LogY * q11EdgeS003G007082P08LogY) = N3.frac (8278338755225798313201) (410549273189260984059121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G007082P08LogY ^ 2) = (q11EdgeS003G007082P08LogY * q11EdgeS003G007082P08LogY) := pow_two q11EdgeS003G007082P08LogY
  have hBridge10 : (q11EdgeS003G007082P08LogY ^ 2) = N3.frac (8278338755225798313201) (410549273189260984059121) := hBridge9.trans hBridge8
  have hInt11 : (69198369727335427097631393680979227890311104165141080181945501428228561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (410549273189260984059121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (28409340397439319371959460144910595361261123938719638983656615460384907832502895821702324754881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (567321943696030042550002074736182148769689146473165731249245659601 : Int) * (8278338755225798313201 : Int) * (28409340397439319371959460144910595361261123938719638983656615460384907832502895821702324754881 : Int) = (4696483233188873778814457479706953808073773496826562887249303148717093501196576430692801 : Int) * 69198369727335427097631393680979227890311104165141080181945501428228561 * 410549273189260984059121 := rfl
  have hBridge15 : (q11EdgeS003G007082P08LogP3 * (q11EdgeS003G007082P08LogY ^ 2)) = N3.frac (4696483233188873778814457479706953808073773496826562887249303148717093501196576430692801) (28409340397439319371959460144910595361261123938719638983656615460384907832502895821702324754881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (28409340397439319371959460144910595361261123938719638983656615460384907832502895821702324754881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (28409340397439319371959460144910595361261123938719638983656615460384907832502895821702324754881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4696483233188873778814457479706953808073773496826562887249303148717093501196576430692801 : Int) * 28409340397439319371959460144910595361261123938719638983656615460384907832502895821702324754881 = (4696483233188873778814457479706953808073773496826562887249303148717093501196576430692801 : Int) * 28409340397439319371959460144910595361261123938719638983656615460384907832502895821702324754881 := rfl
  have hBridge19 : (q11EdgeS003G007082P08LogP3 * (q11EdgeS003G007082P08LogY ^ 2)) = q11EdgeS003G007082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G007082P08LogY ^ 2) 3 q11EdgeS003G007082P08LogP3 q11EdgeS003G007082P08LogP4 q11EdgeS003G007082P08LogP3_exact hBridge19
theorem q11EdgeS003G007082P08LogP5_exact : (q11EdgeS003G007082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G007082P08LogP5 := by
  have hBridge1 : q11EdgeS003G007082P08LogP5 = N3.frac (38879079162575614029993847748054905020841718895524286613510978829159684663657275299249372250969262749613966001) (11663434051955023349862678226229839011287103909529619441503835841454238947300893087756848432556571993584200004737319601) := rfl
  have hBridge2 : q11EdgeS003G007082P08LogP4 = N3.frac (4696483233188873778814457479706953808073773496826562887249303148717093501196576430692801) (28409340397439319371959460144910595361261123938719638983656615460384907832502895821702324754881) := rfl
  have hBridge3 : q11EdgeS003G007082P08LogY = N3.frac (90985376601) (640741190489) := rfl
  have hInt4 : (640741190489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (640741190489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (410549273189260984059121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (90985376601 : Int) * (90985376601 : Int) * (410549273189260984059121 : Int) = (8278338755225798313201 : Int) * 640741190489 * 640741190489 := rfl
  have hBridge8 : (q11EdgeS003G007082P08LogY * q11EdgeS003G007082P08LogY) = N3.frac (8278338755225798313201) (410549273189260984059121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G007082P08LogY ^ 2) = (q11EdgeS003G007082P08LogY * q11EdgeS003G007082P08LogY) := pow_two q11EdgeS003G007082P08LogY
  have hBridge10 : (q11EdgeS003G007082P08LogY ^ 2) = N3.frac (8278338755225798313201) (410549273189260984059121) := hBridge9.trans hBridge8
  have hInt11 : (28409340397439319371959460144910595361261123938719638983656615460384907832502895821702324754881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (410549273189260984059121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11663434051955023349862678226229839011287103909529619441503835841454238947300893087756848432556571993584200004737319601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4696483233188873778814457479706953808073773496826562887249303148717093501196576430692801 : Int) * (8278338755225798313201 : Int) * (11663434051955023349862678226229839011287103909529619441503835841454238947300893087756848432556571993584200004737319601 : Int) = (38879079162575614029993847748054905020841718895524286613510978829159684663657275299249372250969262749613966001 : Int) * 28409340397439319371959460144910595361261123938719638983656615460384907832502895821702324754881 * 410549273189260984059121 := rfl
  have hBridge15 : (q11EdgeS003G007082P08LogP4 * (q11EdgeS003G007082P08LogY ^ 2)) = N3.frac (38879079162575614029993847748054905020841718895524286613510978829159684663657275299249372250969262749613966001) (11663434051955023349862678226229839011287103909529619441503835841454238947300893087756848432556571993584200004737319601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11663434051955023349862678226229839011287103909529619441503835841454238947300893087756848432556571993584200004737319601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11663434051955023349862678226229839011287103909529619441503835841454238947300893087756848432556571993584200004737319601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (38879079162575614029993847748054905020841718895524286613510978829159684663657275299249372250969262749613966001 : Int) * 11663434051955023349862678226229839011287103909529619441503835841454238947300893087756848432556571993584200004737319601 = (38879079162575614029993847748054905020841718895524286613510978829159684663657275299249372250969262749613966001 : Int) * 11663434051955023349862678226229839011287103909529619441503835841454238947300893087756848432556571993584200004737319601 := rfl
  have hBridge19 : (q11EdgeS003G007082P08LogP4 * (q11EdgeS003G007082P08LogY ^ 2)) = q11EdgeS003G007082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G007082P08LogY ^ 2) 4 q11EdgeS003G007082P08LogP4 q11EdgeS003G007082P08LogP5 q11EdgeS003G007082P08LogP4_exact hBridge19
theorem q11EdgeS003G007082P08LogP6_exact : (q11EdgeS003G007082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G007082P08LogP6 := by
  have hBridge1 : q11EdgeS003G007082P08LogP6 = N3.frac (321854187799041481736137523518881836743796494236074823792174435325276785270651840896807182504762624889634152001492065491937563479201) (4788414372921012071165815923135209618429824645183561738290193454300228104711912502349206555428325750663941063585267590741281330687822456130721) := rfl
  have hBridge2 : q11EdgeS003G007082P08LogP5 = N3.frac (38879079162575614029993847748054905020841718895524286613510978829159684663657275299249372250969262749613966001) (11663434051955023349862678226229839011287103909529619441503835841454238947300893087756848432556571993584200004737319601) := rfl
  have hBridge3 : q11EdgeS003G007082P08LogY = N3.frac (90985376601) (640741190489) := rfl
  have hInt4 : (640741190489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (640741190489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (410549273189260984059121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (90985376601 : Int) * (90985376601 : Int) * (410549273189260984059121 : Int) = (8278338755225798313201 : Int) * 640741190489 * 640741190489 := rfl
  have hBridge8 : (q11EdgeS003G007082P08LogY * q11EdgeS003G007082P08LogY) = N3.frac (8278338755225798313201) (410549273189260984059121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G007082P08LogY ^ 2) = (q11EdgeS003G007082P08LogY * q11EdgeS003G007082P08LogY) := pow_two q11EdgeS003G007082P08LogY
  have hBridge10 : (q11EdgeS003G007082P08LogY ^ 2) = N3.frac (8278338755225798313201) (410549273189260984059121) := hBridge9.trans hBridge8
  have hInt11 : (11663434051955023349862678226229839011287103909529619441503835841454238947300893087756848432556571993584200004737319601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (410549273189260984059121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4788414372921012071165815923135209618429824645183561738290193454300228104711912502349206555428325750663941063585267590741281330687822456130721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (38879079162575614029993847748054905020841718895524286613510978829159684663657275299249372250969262749613966001 : Int) * (8278338755225798313201 : Int) * (4788414372921012071165815923135209618429824645183561738290193454300228104711912502349206555428325750663941063585267590741281330687822456130721 : Int) = (321854187799041481736137523518881836743796494236074823792174435325276785270651840896807182504762624889634152001492065491937563479201 : Int) * 11663434051955023349862678226229839011287103909529619441503835841454238947300893087756848432556571993584200004737319601 * 410549273189260984059121 := rfl
  have hBridge15 : (q11EdgeS003G007082P08LogP5 * (q11EdgeS003G007082P08LogY ^ 2)) = N3.frac (321854187799041481736137523518881836743796494236074823792174435325276785270651840896807182504762624889634152001492065491937563479201) (4788414372921012071165815923135209618429824645183561738290193454300228104711912502349206555428325750663941063585267590741281330687822456130721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4788414372921012071165815923135209618429824645183561738290193454300228104711912502349206555428325750663941063585267590741281330687822456130721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4788414372921012071165815923135209618429824645183561738290193454300228104711912502349206555428325750663941063585267590741281330687822456130721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (321854187799041481736137523518881836743796494236074823792174435325276785270651840896807182504762624889634152001492065491937563479201 : Int) * 4788414372921012071165815923135209618429824645183561738290193454300228104711912502349206555428325750663941063585267590741281330687822456130721 = (321854187799041481736137523518881836743796494236074823792174435325276785270651840896807182504762624889634152001492065491937563479201 : Int) * 4788414372921012071165815923135209618429824645183561738290193454300228104711912502349206555428325750663941063585267590741281330687822456130721 := rfl
  have hBridge19 : (q11EdgeS003G007082P08LogP5 * (q11EdgeS003G007082P08LogY ^ 2)) = q11EdgeS003G007082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G007082P08LogY ^ 2) 5 q11EdgeS003G007082P08LogP5 q11EdgeS003G007082P08LogP6 q11EdgeS003G007082P08LogP5_exact hBridge19
def q11EdgeS003G007082P08LogPositive : QI := ⟨((157193162577 : Rat) / 549755813888), ((314386325199 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G007082P08LogPositive_exact : logPos q11EdgeS003G007082P08LogArgument q11EdgeS003G007082P08LogK = q11EdgeS003G007082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G007082P08LogArgument q11EdgeS003G007082P08LogK q11EdgeS003G007082P08LogDown q11EdgeS003G007082P08LogUp q11EdgeS003G007082P08LogY q11EdgeS003G007082P08LogH0 q11EdgeS003G007082P08LogP6 q11EdgeS003G007082P08LogPositive
    q11EdgeS003G007082P08LogDown_exact q11EdgeS003G007082P08LogUp_exact q11EdgeS003G007082P08LogY_exact q11EdgeS003G007082P08LogH0_exact q11EdgeS003G007082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G007082P08LogDown = N3.frac (365863283545) (274877906944) := rfl
  have hBridge5 : q11EdgeS003G007082P08LogUp = N3.frac (1463453134181) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G007082P08LogY = N3.frac (90985376601) (640741190489) := rfl
  have hBridge7 : q11EdgeS003G007082P08LogH0 = N3.frac (645853473274259942513866162269029832700916867406901063409115053837509389375449257632298523473598865757839237931516225876) (641488872857526284242447302442641145620790715024129069282710971279983142101549119826626663790611459647131000260552578055) := rfl
  have hBridge8 : q11EdgeS003G007082P08LogP6 = N3.frac (321854187799041481736137523518881836743796494236074823792174435325276785270651840896807182504762624889634152001492065491937563479201) (4788414372921012071165815923135209618429824645183561738290193454300228104711912502349206555428325750663941063585267590741281330687822456130721) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (365863283545 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 365863283544 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G007082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (640741190489 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 640741190488 rfl
  have hInt15 : (0 : Int) * 640741190489 ≤ (90985376601 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 90985376601 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G007082P08LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (640741190489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (641488872857526284242447302442641145620790715024129069282710971279983142101549119826626663790611459647131000260552578055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (411028344080178150649114286073944525282480251694077998212595789043237886605997440368822881838146736075548700960283828047938796118895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (90985376601 : Int) * (645853473274259942513866162269029832700916867406901063409115053837509389375449257632298523473598865757839237931516225876 : Int) * (411028344080178150649114286073944525282480251694077998212595789043237886605997440368822881838146736075548700960283828047938796118895 : Int) = (58763221494922429429192723438558256007196946179010075560625714109544182052198798889240554739501631481783446331213848058270041127476 : Int) * 640741190489 * 641488872857526284242447302442641145620790715024129069282710971279983142101549119826626663790611459647131000260552578055 := rfl
  have hBridge21 : (q11EdgeS003G007082P08LogY * q11EdgeS003G007082P08LogH0) = N3.frac (58763221494922429429192723438558256007196946179010075560625714109544182052198798889240554739501631481783446331213848058270041127476) (411028344080178150649114286073944525282480251694077998212595789043237886605997440368822881838146736075548700960283828047938796118895) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (411028344080178150649114286073944525282480251694077998212595789043237886605997440368822881838146736075548700960283828047938796118895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (411028344080178150649114286073944525282480251694077998212595789043237886605997440368822881838146736075548700960283828047938796118895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (58763221494922429429192723438558256007196946179010075560625714109544182052198798889240554739501631481783446331213848058270041127476 : Int) * (411028344080178150649114286073944525282480251694077998212595789043237886605997440368822881838146736075548700960283828047938796118895 : Int) = (117526442989844858858385446877116512014393892358020151121251428219088364104397597778481109479003262963566892662427696116540082254952 : Int) * 1 * 411028344080178150649114286073944525282480251694077998212595789043237886605997440368822881838146736075548700960283828047938796118895 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G007082P08LogY * q11EdgeS003G007082P08LogH0)) = N3.frac (117526442989844858858385446877116512014393892358020151121251428219088364104397597778481109479003262963566892662427696116540082254952) (411028344080178150649114286073944525282480251694077998212595789043237886605997440368822881838146736075548700960283828047938796118895) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (640741190489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (4788414372921012071165815923135209618429824645183561738290193454300228104711912502349206555428325750663941063585267590741281330687822456130721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3068134325860047678841524484710686728225289278058427368125288809262443372237366967135233617529708406792508179246157202653197433822185449756266150145912569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (90985376601 : Int) * (321854187799041481736137523518881836743796494236074823792174435325276785270651840896807182504762624889634152001492065491937563479201 : Int) * (3068134325860047678841524484710686728225289278058427368125288809262443372237366967135233617529708406792508179246157202653197433822185449756266150145912569 : Int) = (29284024487504768522583535888492958650552923578572793642745705954754826242412867456749935078677565901692659380967033492697295542333446815575801 : Int) * 640741190489 * 4788414372921012071165815923135209618429824645183561738290193454300228104711912502349206555428325750663941063585267590741281330687822456130721 := rfl
  have hBridge31 : (q11EdgeS003G007082P08LogY * q11EdgeS003G007082P08LogP6) = N3.frac (29284024487504768522583535888492958650552923578572793642745705954754826242412867456749935078677565901692659380967033492697295542333446815575801) (3068134325860047678841524484710686728225289278058427368125288809262443372237366967135233617529708406792508179246157202653197433822185449756266150145912569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (640741190489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (640741190489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (410549273189260984059121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (90985376601 : Int) * (90985376601 : Int) * (410549273189260984059121 : Int) = (8278338755225798313201 : Int) * 640741190489 * 640741190489 := rfl
  have hBridge36 : (q11EdgeS003G007082P08LogY * q11EdgeS003G007082P08LogY) = N3.frac (8278338755225798313201) (410549273189260984059121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G007082P08LogY ^ 2) = (q11EdgeS003G007082P08LogY * q11EdgeS003G007082P08LogY) := pow_two q11EdgeS003G007082P08LogY
  have hBridge38 : (q11EdgeS003G007082P08LogY ^ 2) = N3.frac (8278338755225798313201) (410549273189260984059121) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (410549273189260984059121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (410549273189260984059121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 410549273189260984059121 - (8278338755225798313201 : Int) * 1) * (410549273189260984059121 : Int) = (402270934434035185745920 : Int) * 1 * 410549273189260984059121 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G007082P08LogY ^ 2)) = N3.frac (402270934434035185745920) (410549273189260984059121) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (3068134325860047678841524484710686728225289278058427368125288809262443372237366967135233617529708406792508179246157202653197433822185449756266150145912569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (410549273189260984059121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3006268291854679985776180927235300593163721975718673312934993005912192983336779280253651103177400778562327148512498912458536223075885162865279638574202880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (402270934434035185745920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (29284024487504768522583535888492958650552923578572793642745705954754826242412867456749935078677565901692659380967033492697295542333446815575801 : Int) * 410549273189260984059121 * (3006268291854679985776180927235300593163721975718673312934993005912192983336779280253651103177400778562327148512498912458536223075885162865279638574202880 : Int) = (29284024487504768522583535888492958650552923578572793642745705954754826242412867456749935078677565901692659380967033492697295542333446815575801 : Int) * 3068134325860047678841524484710686728225289278058427368125288809262443372237366967135233617529708406792508179246157202653197433822185449756266150145912569 * (402270934434035185745920 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G007082P08LogY * q11EdgeS003G007082P08LogP6) / ((1 : Rat) - (q11EdgeS003G007082P08LogY ^ 2))) = N3.frac (29284024487504768522583535888492958650552923578572793642745705954754826242412867456749935078677565901692659380967033492697295542333446815575801) (3006268291854679985776180927235300593163721975718673312934993005912192983336779280253651103177400778562327148512498912458536223075885162865279638574202880) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (3006268291854679985776180927235300593163721975718673312934993005912192983336779280253651103177400778562327148512498912458536223075885162865279638574202880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (1503134145927339992888090463617650296581860987859336656467496502956096491668389640126825551588700389281163574256249456229268111537942581432639819287101440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (29284024487504768522583535888492958650552923578572793642745705954754826242412867456749935078677565901692659380967033492697295542333446815575801 : Int) * (1503134145927339992888090463617650296581860987859336656467496502956096491668389640126825551588700389281163574256249456229268111537942581432639819287101440 : Int) = (29284024487504768522583535888492958650552923578572793642745705954754826242412867456749935078677565901692659380967033492697295542333446815575801 : Int) * 1 * 3006268291854679985776180927235300593163721975718673312934993005912192983336779280253651103177400778562327148512498912458536223075885162865279638574202880 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G007082P08LogY * q11EdgeS003G007082P08LogP6) / ((1 : Rat) - (q11EdgeS003G007082P08LogY ^ 2)))) = N3.frac (29284024487504768522583535888492958650552923578572793642745705954754826242412867456749935078677565901692659380967033492697295542333446815575801) (1503134145927339992888090463617650296581860987859336656467496502956096491668389640126825551588700389281163574256249456229268111537942581432639819287101440) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge60 : (q11EdgeS003G007082P08LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS003G007082P08LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge61 : (q11EdgeS003G007082P08LogK : Rat) = N3.frac (0) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS003G007082P08LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1463453134181 : Int) * 274877906944 - (365863283545 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge70 : (q11EdgeS003G007082P08LogUp - q11EdgeS003G007082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1463453134180 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (365863283545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 274877906944 * (1463453134180 : Int) = (1 : Int) * 1099511627776 * (365863283545 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G007082P08LogUp - q11EdgeS003G007082P08LogDown) / q11EdgeS003G007082P08LogDown) = N3.frac (1) (1463453134180) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (411028344080178150649114286073944525282480251694077998212595789043237886605997440368822881838146736075548700960283828047938796118895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (1503134145927339992888090463617650296581860987859336656467496502956096491668389640126825551588700389281163574256249456229268111537942581432639819287101440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (16534475605200739921768995099794153262400470866452703221142461532517061408352286041395081067475704282092799316818744018521949226917368395759038012158115840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((117526442989844858858385446877116512014393892358020151121251428219088364104397597778481109479003262963566892662427696116540082254952 : Int) * 1503134145927339992888090463617650296581860987859336656467496502956096491668389640126825551588700389281163574256249456229268111537942581432639819287101440 - (29284024487504768522583535888492958650552923578572793642745705954754826242412867456749935078677565901692659380967033492697295542333446815575801 : Int) * 411028344080178150649114286073944525282480251694077998212595789043237886605997440368822881838146736075548700960283828047938796118895) * (16534475605200739921768995099794153262400470866452703221142461532517061408352286041395081067475704282092799316818744018521949226917368395759038012158115840 : Int) = (4727747203901201270758995370066414692338203716449633136298400669115931740473516826162246880932329662939619367217986191875814226076398790420420749202045773 : Int) * 411028344080178150649114286073944525282480251694077998212595789043237886605997440368822881838146736075548700960283828047938796118895 * 1503134145927339992888090463617650296581860987859336656467496502956096491668389640126825551588700389281163574256249456229268111537942581432639819287101440 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G007082P08LogY * q11EdgeS003G007082P08LogH0)) - ((2 : Rat) * ((q11EdgeS003G007082P08LogY * q11EdgeS003G007082P08LogP6) / ((1 : Rat) - (q11EdgeS003G007082P08LogY ^ 2))))) = N3.frac (4727747203901201270758995370066414692338203716449633136298400669115931740473516826162246880932329662939619367217986191875814226076398790420420749202045773) (16534475605200739921768995099794153262400470866452703221142461532517061408352286041395081067475704282092799316818744018521949226917368395759038012158115840) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G007082P08LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (16534475605200739921768995099794153262400470866452703221142461532517061408352286041395081067475704282092799316818744018521949226917368395759038012158115840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (16534475605200739921768995099794153262400470866452703221142461532517061408352286041395081067475704282092799316818744018521949226917368395759038012158115840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((4727747203901201270758995370066414692338203716449633136298400669115931740473516826162246880932329662939619367217986191875814226076398790420420749202045773 : Int) * 1 + (0 : Int) * 16534475605200739921768995099794153262400470866452703221142461532517061408352286041395081067475704282092799316818744018521949226917368395759038012158115840) * (16534475605200739921768995099794153262400470866452703221142461532517061408352286041395081067475704282092799316818744018521949226917368395759038012158115840 : Int) = (4727747203901201270758995370066414692338203716449633136298400669115931740473516826162246880932329662939619367217986191875814226076398790420420749202045773 : Int) * 16534475605200739921768995099794153262400470866452703221142461532517061408352286041395081067475704282092799316818744018521949226917368395759038012158115840 * 1 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G007082P08LogY * q11EdgeS003G007082P08LogH0)) - ((2 : Rat) * ((q11EdgeS003G007082P08LogY * q11EdgeS003G007082P08LogP6) / ((1 : Rat) - (q11EdgeS003G007082P08LogY ^ 2))))) + ((q11EdgeS003G007082P08LogK : Rat) * L2.lo)) = N3.frac (4727747203901201270758995370066414692338203716449633136298400669115931740473516826162246880932329662939619367217986191875814226076398790420420749202045773) (16534475605200739921768995099794153262400470866452703221142461532517061408352286041395081067475704282092799316818744018521949226917368395759038012158115840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (411028344080178150649114286073944525282480251694077998212595789043237886605997440368822881838146736075548700960283828047938796118895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1503134145927339992888090463617650296581860987859336656467496502956096491668389640126825551588700389281163574256249456229268111537942581432639819287101440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3306895121040147984353799019958830652480094173290540644228492306503412281670457208279016213495140856418559863363748803704389845383473679151807602431623168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((117526442989844858858385446877116512014393892358020151121251428219088364104397597778481109479003262963566892662427696116540082254952 : Int) * 1503134145927339992888090463617650296581860987859336656467496502956096491668389640126825551588700389281163574256249456229268111537942581432639819287101440 + (29284024487504768522583535888492958650552923578572793642745705954754826242412867456749935078677565901692659380967033492697295542333446815575801 : Int) * 411028344080178150649114286073944525282480251694077998212595789043237886605997440368822881838146736075548700960283828047938796118895) * (3306895121040147984353799019958830652480094173290540644228492306503412281670457208279016213495140856418559863363748803704389845383473679151807602431623168 : Int) = (945549440909089961896820055512650496377009761352359491005400425851267454295624600699065992996165646934105163411044939651417792583147858470351315828942679 : Int) * 411028344080178150649114286073944525282480251694077998212595789043237886605997440368822881838146736075548700960283828047938796118895 * 1503134145927339992888090463617650296581860987859336656467496502956096491668389640126825551588700389281163574256249456229268111537942581432639819287101440 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G007082P08LogY * q11EdgeS003G007082P08LogH0)) + ((2 : Rat) * ((q11EdgeS003G007082P08LogY * q11EdgeS003G007082P08LogP6) / ((1 : Rat) - (q11EdgeS003G007082P08LogY ^ 2))))) = N3.frac (945549440909089961896820055512650496377009761352359491005400425851267454295624600699065992996165646934105163411044939651417792583147858470351315828942679) (3306895121040147984353799019958830652480094173290540644228492306503412281670457208279016213495140856418559863363748803704389845383473679151807602431623168) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (3306895121040147984353799019958830652480094173290540644228492306503412281670457208279016213495140856418559863363748803704389845383473679151807602431623168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1463453134180 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (16534475605200739921768995099794153262400470866452703221142461532517061408352286041395081067475704282092799316818744018521949226917368395759038012158115840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((945549440909089961896820055512650496377009761352359491005400425851267454295624600699065992996165646934105163411044939651417792583147858470351315828942679 : Int) * 1463453134180 + (1 : Int) * 3306895121040147984353799019958830652480094173290540644228492306503412281670457208279016213495140856418559863363748803704389845383473679151807602431623168) * (16534475605200739921768995099794153262400470866452703221142461532517061408352286041395081067475704282092799316818744018521949226917368395759038012158115840 : Int) = (4727747204556748070575642039860159406877394278594159041220870376291193241841054343354023823821428583185798217674063898614719061068338234108814279961724083 : Int) * 3306895121040147984353799019958830652480094173290540644228492306503412281670457208279016213495140856418559863363748803704389845383473679151807602431623168 * 1463453134180 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G007082P08LogY * q11EdgeS003G007082P08LogH0)) + ((2 : Rat) * ((q11EdgeS003G007082P08LogY * q11EdgeS003G007082P08LogP6) / ((1 : Rat) - (q11EdgeS003G007082P08LogY ^ 2))))) + ((q11EdgeS003G007082P08LogUp - q11EdgeS003G007082P08LogDown) / q11EdgeS003G007082P08LogDown)) = N3.frac (4727747204556748070575642039860159406877394278594159041220870376291193241841054343354023823821428583185798217674063898614719061068338234108814279961724083) (16534475605200739921768995099794153262400470866452703221142461532517061408352286041395081067475704282092799316818744018521949226917368395759038012158115840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G007082P08LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (16534475605200739921768995099794153262400470866452703221142461532517061408352286041395081067475704282092799316818744018521949226917368395759038012158115840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (16534475605200739921768995099794153262400470866452703221142461532517061408352286041395081067475704282092799316818744018521949226917368395759038012158115840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((4727747204556748070575642039860159406877394278594159041220870376291193241841054343354023823821428583185798217674063898614719061068338234108814279961724083 : Int) * 1 + (0 : Int) * 16534475605200739921768995099794153262400470866452703221142461532517061408352286041395081067475704282092799316818744018521949226917368395759038012158115840) * (16534475605200739921768995099794153262400470866452703221142461532517061408352286041395081067475704282092799316818744018521949226917368395759038012158115840 : Int) = (4727747204556748070575642039860159406877394278594159041220870376291193241841054343354023823821428583185798217674063898614719061068338234108814279961724083 : Int) * 16534475605200739921768995099794153262400470866452703221142461532517061408352286041395081067475704282092799316818744018521949226917368395759038012158115840 * 1 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G007082P08LogY * q11EdgeS003G007082P08LogH0)) + ((2 : Rat) * ((q11EdgeS003G007082P08LogY * q11EdgeS003G007082P08LogP6) / ((1 : Rat) - (q11EdgeS003G007082P08LogY ^ 2))))) + ((q11EdgeS003G007082P08LogUp - q11EdgeS003G007082P08LogDown) / q11EdgeS003G007082P08LogDown)) + ((q11EdgeS003G007082P08LogK : Rat) * L2.hi)) = N3.frac (4727747204556748070575642039860159406877394278594159041220870376291193241841054343354023823821428583185798217674063898614719061068338234108814279961724083) (16534475605200739921768995099794153262400470866452703221142461532517061408352286041395081067475704282092799316818744018521949226917368395759038012158115840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (16534475605200739921768995099794153262400470866452703221142461532517061408352286041395081067475704282092799316818744018521949226917368395759038012158115840 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (314386325154 : Int) * 16534475605200739921768995099794153262400470866452703221142461532517061408352286041395081067475704282092799316818744018521949226917368395759038012158115840 ≤ (4727747203901201270758995370066414692338203716449633136298400669115931740473516826162246880932329662939619367217986191875814226076398790420420749202045773 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7321632207366894016453777579876287402125211765125512247259666844114295763727830875878463777413366032256372565133838419116190232170014221359589246252351488 rfl
  have hInt114 : (4727747203901201270758995370066414692338203716449633136298400669115931740473516826162246880932329662939619367217986191875814226076398790420420749202045773 : Int) * 1099511627776 < ((314386325154 : Int)+1) * 16534475605200739921768995099794153262400470866452703221142461532517061408352286041395081067475704282092799316818744018521949226917368395759038012158115840 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9212843397833845905315217519917865860275259101327190973882794688402765644624455165516617290062338249836426751684905599405758994747354174399448765905764351 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G007082P08LogY * q11EdgeS003G007082P08LogH0)) - ((2 : Rat) * ((q11EdgeS003G007082P08LogY * q11EdgeS003G007082P08LogP6) / ((1 : Rat) - (q11EdgeS003G007082P08LogY ^ 2))))) + ((q11EdgeS003G007082P08LogK : Rat) * L2.lo))) = N3.frac (314386325154) 1099511627776 := root129_rdn_cert (314386325154 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (16534475605200739921768995099794153262400470866452703221142461532517061408352286041395081067475704282092799316818744018521949226917368395759038012158115840 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((314386325199 : Int)-1) * 16534475605200739921768995099794153262400470866452703221142461532517061408352286041395081067475704282092799316818744018521949226917368395759038012158115840 < (4727747204556748070575642039860159406877394278594159041220870376291193241841054343354023823821428583185798217674063898614719061068338234108814279961724083 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 586034528283135705387814454515412585488656730310649331313199700450419368507495892393038854242488129159681953947521353694445816851265132003741205515993087 rfl
  have hInt118 : (4727747204556748070575642039860159406877394278594159041220870376291193241841054343354023823821428583185798217674063898614719061068338234108814279961724083 : Int) * 1099511627776 ≤ (314386325199 : Int) * 16534475605200739921768995099794153262400470866452703221142461532517061408352286041395081067475704282092799316818744018521949226917368395759038012158115840 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15948441076917604216381180645278740676911814136142053889829261832066642039844790149002042213233216152933117362871222664827503410066103263755296806642122752 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G007082P08LogY * q11EdgeS003G007082P08LogH0)) + ((2 : Rat) * ((q11EdgeS003G007082P08LogY * q11EdgeS003G007082P08LogP6) / ((1 : Rat) - (q11EdgeS003G007082P08LogY ^ 2))))) + ((q11EdgeS003G007082P08LogUp - q11EdgeS003G007082P08LogDown) / q11EdgeS003G007082P08LogDown)) + ((q11EdgeS003G007082P08LogK : Rat) * L2.hi))) = N3.frac (314386325199) 1099511627776 := root129_rup_cert (314386325199 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G007082P08LogPositive.lo = N3.frac (157193162577) (549755813888) := rfl
  have hBridge121 : q11EdgeS003G007082P08LogPositive.hi = N3.frac (314386325199) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (314386325154 : Int) * 549755813888 = (157193162577 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G007082P08LogY * q11EdgeS003G007082P08LogH0)) - ((2 : Rat) * ((q11EdgeS003G007082P08LogY * q11EdgeS003G007082P08LogP6) / ((1 : Rat) - (q11EdgeS003G007082P08LogY ^ 2))))) + ((q11EdgeS003G007082P08LogK : Rat) * L2.lo))) = q11EdgeS003G007082P08LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (314386325199 : Int) * 1099511627776 = (314386325199 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G007082P08LogY * q11EdgeS003G007082P08LogH0)) + ((2 : Rat) * ((q11EdgeS003G007082P08LogY * q11EdgeS003G007082P08LogP6) / ((1 : Rat) - (q11EdgeS003G007082P08LogY ^ 2))))) + ((q11EdgeS003G007082P08LogUp - q11EdgeS003G007082P08LogDown) / q11EdgeS003G007082P08LogDown)) + ((q11EdgeS003G007082P08LogK : Rat) * L2.hi))) = q11EdgeS003G007082P08LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G007082P08LogValue : QI := ⟨((157193162577 : Rat) / 549755813888), ((314386325199 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G007082P08LogValue_exact : logI q11EdgeS003G007082P08LogArgument = q11EdgeS003G007082P08LogValue := by
  refine q11LogI082_exact q11EdgeS003G007082P08LogArgument q11EdgeS003G007082P08LogK q11EdgeS003G007082P08LogPositive q11EdgeS003G007082P08LogValue q11EdgeS003G007082P08LogK_exact q11EdgeS003G007082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G007082P08LogArgument = N3.frac (33918661564783631675211430294372096124347681) (25483537475869766202967303309095342025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25483537475869766202967303309095342025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25483537475869766202967303309095342024999999 rfl
  have hInt7 : (0 : Int) * 25483537475869766202967303309095342025000000 < (33918661564783631675211430294372096124347681 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33918661564783631675211430294372096124347680 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G007082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G007082P08LogPositive.lo = N3.frac (157193162577) (549755813888) := rfl
  have hBridge10 : q11EdgeS003G007082P08LogPositive.hi = N3.frac (314386325199) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G007082P08LogValue.lo = N3.frac (157193162577) (549755813888) := rfl
  have hBridge12 : q11EdgeS003G007082P08LogValue.hi = N3.frac (314386325199) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (157193162577 : Int) * 549755813888 = (157193162577 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS003G007082P08LogPositive.lo = q11EdgeS003G007082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (314386325199 : Int) * 1099511627776 = (314386325199 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G007082P08LogPositive.hi = q11EdgeS003G007082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G007082P08AtanMagnitude : Rat := ((5714619333041497271791 : Rat) / 1123293124350000000000)
def q11EdgeS003G007082P08AtanReduced : Rat := ((1123293124350000000000 : Rat) / 5714619333041497271791)
def q11EdgeS003G007082P08AtanRatio : Rat := ((-1221446835641497271791 : Rat) / 23981770456515989087164)
def q11EdgeS003G007082P08AtanDown : Rat := ((-56000661041 : Rat) / 1099511627776)
def q11EdgeS003G007082P08AtanUp : Rat := ((-3500041315 : Rat) / 68719476736)
def q11EdgeS003G007082P08AtanIndex : Nat := 1
theorem q11EdgeS003G007082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G007082P08AtanArgument = q11EdgeS003G007082P08AtanMagnitude := by
  have hBridge1 : q11EdgeS003G007082P08AtanArgument = N3.frac (5714619333041497271791) (1123293124350000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1123293124350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1123293124349999999999 rfl
  have hInt5 : (0 : Int) * 1123293124350000000000 ≤ (5714619333041497271791 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5714619333041497271791 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G007082P08AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G007082P08AtanMagnitude = N3.frac (5714619333041497271791) (1123293124350000000000) := rfl
  have hInt8 : (1123293124350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1123293124350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5714619333041497271791 : Int) * 1123293124350000000000 = (5714619333041497271791 : Int) * 1123293124350000000000 := rfl
  have hBridge11 : q11EdgeS003G007082P08AtanArgument = q11EdgeS003G007082P08AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G007082P08AtanReduced_exact : q11AtanPArg082 q11EdgeS003G007082P08AtanMagnitude = q11EdgeS003G007082P08AtanReduced := by
  have hBridge1 : q11EdgeS003G007082P08AtanMagnitude = N3.frac (5714619333041497271791) (1123293124350000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1123293124350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1123293124349999999999 rfl
  have hInt5 : (1 : Int) * 1123293124350000000000 < (5714619333041497271791 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4591326208691497271790 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G007082P08AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1123293124350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5714619333041497271791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5714619333041497271791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1123293124350000000000 * (5714619333041497271791 : Int) = (1123293124350000000000 : Int) * 1 * (5714619333041497271791 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G007082P08AtanMagnitude) = N3.frac (1123293124350000000000) (5714619333041497271791) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G007082P08AtanReduced = N3.frac (1123293124350000000000) (5714619333041497271791) := rfl
  have hInt14 : (5714619333041497271791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5714619333041497271791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1123293124350000000000 : Int) * 5714619333041497271791 = (1123293124350000000000 : Int) * 5714619333041497271791 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G007082P08AtanMagnitude) = q11EdgeS003G007082P08AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G007082P08AtanIndex_exact : atIdx q11EdgeS003G007082P08AtanReduced = q11EdgeS003G007082P08AtanIndex := by
  have hBridge1 : q11EdgeS003G007082P08AtanReduced = N3.frac (1123293124350000000000) (5714619333041497271791) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (5714619333041497271791 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5714619333041497271790 rfl
  have hInt12 : (1 : Int) * 5714619333041497271791 ≤ (1123293124350000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3271725661758502728209 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G007082P08AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (5714619333041497271791 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5714619333041497271790 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (1123293124350000000000 : Int) * 8 < (3 : Int) * 5714619333041497271791 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8157513004324491815372 rfl
  have hBridge25 : q11EdgeS003G007082P08AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G007082P08AtanIndex]
theorem q11EdgeS003G007082P08AtanRatio_exact : (q11EdgeS003G007082P08AtanReduced - (q11EdgeS003G007082P08AtanIndex : Rat) / 4) / (1 + q11EdgeS003G007082P08AtanReduced * ((q11EdgeS003G007082P08AtanIndex : Rat) / 4)) = q11EdgeS003G007082P08AtanRatio := by
  have hBridge1 : q11EdgeS003G007082P08AtanReduced = N3.frac (1123293124350000000000) (5714619333041497271791) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G007082P08AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G007082P08AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G007082P08AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G007082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (5714619333041497271791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (22858477332165989087164 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1123293124350000000000 : Int) * 4 - (1 : Int) * 5714619333041497271791) * (22858477332165989087164 : Int) = (-1221446835641497271791 : Int) * 5714619333041497271791 * 4 := rfl
  have hBridge16 : (q11EdgeS003G007082P08AtanReduced - ((q11EdgeS003G007082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (-1221446835641497271791) (22858477332165989087164) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (5714619333041497271791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5714619333041497271791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1123293124350000000000 : Int) * (1 : Int) * (5714619333041497271791 : Int) = (280823281087500000000 : Int) * 5714619333041497271791 * 4 := rfl
  have hBridge22 : (q11EdgeS003G007082P08AtanReduced * ((q11EdgeS003G007082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (280823281087500000000) (5714619333041497271791) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (5714619333041497271791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5714619333041497271791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 5714619333041497271791 + (280823281087500000000 : Int) * 1) * (5714619333041497271791 : Int) = (5995442614128997271791 : Int) * 1 * 5714619333041497271791 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G007082P08AtanReduced * ((q11EdgeS003G007082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (5995442614128997271791) (5714619333041497271791) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (22858477332165989087164 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (5714619333041497271791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (23981770456515989087164 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5995442614128997271791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-1221446835641497271791 : Int) * 5714619333041497271791 * (23981770456515989087164 : Int) = (-1221446835641497271791 : Int) * 22858477332165989087164 * (5995442614128997271791 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G007082P08AtanReduced - ((q11EdgeS003G007082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G007082P08AtanReduced * ((q11EdgeS003G007082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-1221446835641497271791) (23981770456515989087164) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G007082P08AtanRatio = N3.frac (-1221446835641497271791) (23981770456515989087164) := rfl
  have hInt35 : (23981770456515989087164 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (23981770456515989087164 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-1221446835641497271791 : Int) * 23981770456515989087164 = (-1221446835641497271791 : Int) * 23981770456515989087164 := rfl
  have hBridge38 : ((q11EdgeS003G007082P08AtanReduced - ((q11EdgeS003G007082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G007082P08AtanReduced * ((q11EdgeS003G007082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G007082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G007082P08AtanDown_exact : rdn q11EdgeS003G007082P08AtanRatio = q11EdgeS003G007082P08AtanDown := by
  have hBridge1 : q11EdgeS003G007082P08AtanRatio = N3.frac (-1221446835641497271791) (23981770456515989087164) := rfl
  have hInt2 : 0 < (23981770456515989087164 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-56000661041 : Int) * 23981770456515989087164 ≤ (-1221446835641497271791 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 392736186340671110908 rfl
  have hInt4 : (-1221446835641497271791 : Int) * 1099511627776 < ((-56000661041 : Int)+1) * 23981770456515989087164 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23589034270175317976255 rfl
  have hBridge5 : (rdn q11EdgeS003G007082P08AtanRatio) = N3.frac (-56000661041) 1099511627776 := root129_rdn_cert (-56000661041 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G007082P08AtanDown = N3.frac (-56000661041) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-56000661041 : Int) * 1099511627776 = (-56000661041 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G007082P08AtanRatio) = q11EdgeS003G007082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G007082P08AtanUp_exact : rup q11EdgeS003G007082P08AtanRatio = q11EdgeS003G007082P08AtanUp := by
  have hBridge1 : q11EdgeS003G007082P08AtanRatio = N3.frac (-1221446835641497271791) (23981770456515989087164) := rfl
  have hInt2 : 0 < (23981770456515989087164 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-56000661040 : Int)-1) * 23981770456515989087164 < (-1221446835641497271791 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 392736186340671110907 rfl
  have hInt4 : (-1221446835641497271791 : Int) * 1099511627776 ≤ (-56000661040 : Int) * 23981770456515989087164 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23589034270175317976256 rfl
  have hBridge5 : (rup q11EdgeS003G007082P08AtanRatio) = N3.frac (-56000661040) 1099511627776 := root129_rup_cert (-56000661040 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G007082P08AtanUp = N3.frac (-3500041315) (68719476736) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-56000661040 : Int) * 68719476736 = (-3500041315 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G007082P08AtanRatio) = q11EdgeS003G007082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G007082P08AtanH0 : Rat := ((8939770948897050993100732602643412390852641550225870591739695406548487156466247369944161937575502766011470515771107165783333 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS003G007082P08AtanH1 : Rat := ((2463232239697247109720737373728210479539688880887405863910788893126608588008801981864974920721071547 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS003G007082P08AtanH2 : Rat := ((1222160811941514468478651921200939247091424218730938262755707599563795739493 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS003G007082P08AtanH3 : Rat := ((144397353070842198933208552704955554808844281782655 : Rat) / (693 * 2 ^ 160))
def q11EdgeS003G007082P08AtanH4 : Rat := ((13269959349427660144934807 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G007082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G007082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G007082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G007082P08AtanP1 : Rat := ((3136074037028975203681 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G007082P08AtanP2 : Rat := ((9834960365727214136962381422822355435949761 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G007082P08AtanP3 : Rat := ((30843163858166110859058594707107495778228950239091978874658270241 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G007082P08AtanP4 : Rat := ((96726445395425177653314245979938285543742988915117328842396782286516405466504115957121 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G007082P08AtanP5 : Rat := ((303341294098693766671342962928016470037992462600918142730363063604306697073039256955104511950359423237362401 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G007082P08AtanP6 : Rat := ((951300756781684213053102353166553203331181874925106345191156273556466373306996250955158613553061469139390476985543096978186198081 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G007082P08AtanH6_exact : hsum (-q11EdgeS003G007082P08AtanDown ^ 2) 6 0 = q11EdgeS003G007082P08AtanH6 := by
  have hBridge1 : q11EdgeS003G007082P08AtanDown = N3.frac (-56000661041) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-56000661041 : Int) * (-56000661041 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3136074037028975203681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G007082P08AtanDown * q11EdgeS003G007082P08AtanDown) = N3.frac (3136074037028975203681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082P08AtanDown ^ 2) = (q11EdgeS003G007082P08AtanDown * q11EdgeS003G007082P08AtanDown) := pow_two q11EdgeS003G007082P08AtanDown
  have hBridge8 : (q11EdgeS003G007082P08AtanDown ^ 2) = N3.frac (3136074037028975203681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G007082P08AtanDown ^ 2)) = N3.frac (-3136074037028975203681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3136074037028975203681) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G007082P08AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G007082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G007082P08AtanH5_exact : hsum (-q11EdgeS003G007082P08AtanDown ^ 2) 5 1 = q11EdgeS003G007082P08AtanH5 := by
  have hBridge1 : q11EdgeS003G007082P08AtanDown = N3.frac (-56000661041) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-56000661041 : Int) * (-56000661041 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3136074037028975203681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G007082P08AtanDown * q11EdgeS003G007082P08AtanDown) = N3.frac (3136074037028975203681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082P08AtanDown ^ 2) = (q11EdgeS003G007082P08AtanDown * q11EdgeS003G007082P08AtanDown) := pow_two q11EdgeS003G007082P08AtanDown
  have hBridge8 : (q11EdgeS003G007082P08AtanDown ^ 2) = N3.frac (3136074037028975203681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G007082P08AtanDown ^ 2)) = N3.frac (-3136074037028975203681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3136074037028975203681) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G007082P08AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G007082P08AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-3136074037028975203681 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G007082P08AtanDown ^ 2)) * q11EdgeS003G007082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G007082P08AtanDown ^ 2)) * q11EdgeS003G007082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G007082P08AtanDown ^ 2)) * q11EdgeS003G007082P08AtanH6)) = q11EdgeS003G007082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G007082P08AtanDown ^ 2) 5 0 q11EdgeS003G007082P08AtanH6 q11EdgeS003G007082P08AtanH5 q11EdgeS003G007082P08AtanH6_exact hBridge33
private theorem root158SharedFracBridge_7d557c823d5d17a1 : q11EdgeS003G007082P08AtanH4 = N3.frac (13269959349427660144934807) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G007082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G007082P08AtanH4_exact : hsum (-q11EdgeS003G007082P08AtanDown ^ 2) 4 2 = q11EdgeS003G007082P08AtanH4 := by
  have hBridge1 : q11EdgeS003G007082P08AtanDown = N3.frac (-56000661041) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-56000661041 : Int) * (-56000661041 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3136074037028975203681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G007082P08AtanDown * q11EdgeS003G007082P08AtanDown) = N3.frac (3136074037028975203681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082P08AtanDown ^ 2) = (q11EdgeS003G007082P08AtanDown * q11EdgeS003G007082P08AtanDown) := pow_two q11EdgeS003G007082P08AtanDown
  have hBridge8 : (q11EdgeS003G007082P08AtanDown ^ 2) = N3.frac (3136074037028975203681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G007082P08AtanDown ^ 2)) = N3.frac (-3136074037028975203681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3136074037028975203681) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G007082P08AtanH4 = N3.frac (13269959349427660144934807) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7d557c823d5d17a1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G007082P08AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3136074037028975203681 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-3136074037028975203681 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G007082P08AtanDown ^ 2)) * q11EdgeS003G007082P08AtanH5) = N3.frac (-3136074037028975203681) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-3136074037028975203681 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13269959349427660144934807 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G007082P08AtanDown ^ 2)) * q11EdgeS003G007082P08AtanH5)) = N3.frac (13269959349427660144934807) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13269959349427660144934807 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13269959349427660144934807 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G007082P08AtanDown ^ 2)) * q11EdgeS003G007082P08AtanH5)) = q11EdgeS003G007082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G007082P08AtanDown ^ 2) 4 1 q11EdgeS003G007082P08AtanH5 q11EdgeS003G007082P08AtanH4 q11EdgeS003G007082P08AtanH5_exact hBridge33
private theorem root158SharedFracBridge_7a811f71278125e1 : q11EdgeS003G007082P08AtanH3 = N3.frac (144397353070842198933208552704955554808844281782655) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G007082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G007082P08AtanH3_exact : hsum (-q11EdgeS003G007082P08AtanDown ^ 2) 3 3 = q11EdgeS003G007082P08AtanH3 := by
  have hBridge1 : q11EdgeS003G007082P08AtanDown = N3.frac (-56000661041) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-56000661041 : Int) * (-56000661041 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3136074037028975203681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G007082P08AtanDown * q11EdgeS003G007082P08AtanDown) = N3.frac (3136074037028975203681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082P08AtanDown ^ 2) = (q11EdgeS003G007082P08AtanDown * q11EdgeS003G007082P08AtanDown) := pow_two q11EdgeS003G007082P08AtanDown
  have hBridge8 : (q11EdgeS003G007082P08AtanDown ^ 2) = N3.frac (3136074037028975203681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G007082P08AtanDown ^ 2)) = N3.frac (-3136074037028975203681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3136074037028975203681) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G007082P08AtanH3 = N3.frac (144397353070842198933208552704955554808844281782655) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_7a811f71278125e1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G007082P08AtanH4 = N3.frac (13269959349427660144934807) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7d557c823d5d17a1
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-3136074037028975203681 : Int) * (13269959349427660144934807 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-41615574988169995565177961993780591013291424567 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G007082P08AtanDown ^ 2)) * q11EdgeS003G007082P08AtanH4) = N3.frac (-41615574988169995565177961993780591013291424567) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-41615574988169995565177961993780591013291424567 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144397353070842198933208552704955554808844281782655 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G007082P08AtanDown ^ 2)) * q11EdgeS003G007082P08AtanH4)) = N3.frac (144397353070842198933208552704955554808844281782655) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144397353070842198933208552704955554808844281782655 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144397353070842198933208552704955554808844281782655 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G007082P08AtanDown ^ 2)) * q11EdgeS003G007082P08AtanH4)) = q11EdgeS003G007082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G007082P08AtanDown ^ 2) 3 2 q11EdgeS003G007082P08AtanH4 q11EdgeS003G007082P08AtanH3 q11EdgeS003G007082P08AtanH4_exact hBridge33
private theorem root158SharedFracBridge_b4586affd285ce82 : q11EdgeS003G007082P08AtanH2 = N3.frac (1222160811941514468478651921200939247091424218730938262755707599563795739493) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G007082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G007082P08AtanH2_exact : hsum (-q11EdgeS003G007082P08AtanDown ^ 2) 2 4 = q11EdgeS003G007082P08AtanH2 := by
  have hBridge1 : q11EdgeS003G007082P08AtanDown = N3.frac (-56000661041) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-56000661041 : Int) * (-56000661041 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3136074037028975203681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G007082P08AtanDown * q11EdgeS003G007082P08AtanDown) = N3.frac (3136074037028975203681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082P08AtanDown ^ 2) = (q11EdgeS003G007082P08AtanDown * q11EdgeS003G007082P08AtanDown) := pow_two q11EdgeS003G007082P08AtanDown
  have hBridge8 : (q11EdgeS003G007082P08AtanDown ^ 2) = N3.frac (3136074037028975203681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G007082P08AtanDown ^ 2)) = N3.frac (-3136074037028975203681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3136074037028975203681) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G007082P08AtanH2 = N3.frac (1222160811941514468478651921200939247091424218730938262755707599563795739493) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b4586affd285ce82
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G007082P08AtanH3 = N3.frac (144397353070842198933208552704955554808844281782655) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_7a811f71278125e1
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-3136074037028975203681 : Int) * (144397353070842198933208552704955554808844281782655 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-452840789981174384514649362780656875404424360773135044513099586397953055 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G007082P08AtanDown ^ 2)) * q11EdgeS003G007082P08AtanH3) = N3.frac (-452840789981174384514649362780656875404424360773135044513099586397953055) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-452840789981174384514649362780656875404424360773135044513099586397953055 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1222160811941514468478651921200939247091424218730938262755707599563795739493 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G007082P08AtanDown ^ 2)) * q11EdgeS003G007082P08AtanH3)) = N3.frac (1222160811941514468478651921200939247091424218730938262755707599563795739493) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1222160811941514468478651921200939247091424218730938262755707599563795739493 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1222160811941514468478651921200939247091424218730938262755707599563795739493 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G007082P08AtanDown ^ 2)) * q11EdgeS003G007082P08AtanH3)) = q11EdgeS003G007082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G007082P08AtanDown ^ 2) 2 3 q11EdgeS003G007082P08AtanH3 q11EdgeS003G007082P08AtanH2 q11EdgeS003G007082P08AtanH3_exact hBridge33
private theorem root158SharedFracBridge_da90b493809d00c4 : q11EdgeS003G007082P08AtanH1 = N3.frac (2463232239697247109720737373728210479539688880887405863910788893126608588008801981864974920721071547) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G007082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G007082P08AtanH1_exact : hsum (-q11EdgeS003G007082P08AtanDown ^ 2) 1 5 = q11EdgeS003G007082P08AtanH1 := by
  have hBridge1 : q11EdgeS003G007082P08AtanDown = N3.frac (-56000661041) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-56000661041 : Int) * (-56000661041 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3136074037028975203681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G007082P08AtanDown * q11EdgeS003G007082P08AtanDown) = N3.frac (3136074037028975203681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082P08AtanDown ^ 2) = (q11EdgeS003G007082P08AtanDown * q11EdgeS003G007082P08AtanDown) := pow_two q11EdgeS003G007082P08AtanDown
  have hBridge8 : (q11EdgeS003G007082P08AtanDown ^ 2) = N3.frac (3136074037028975203681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G007082P08AtanDown ^ 2)) = N3.frac (-3136074037028975203681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3136074037028975203681) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G007082P08AtanH1 = N3.frac (2463232239697247109720737373728210479539688880887405863910788893126608588008801981864974920721071547) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_da90b493809d00c4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G007082P08AtanH2 = N3.frac (1222160811941514468478651921200939247091424218730938262755707599563795739493) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b4586affd285ce82
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-3136074037028975203681 : Int) * (1222160811941514468478651921200939247091424218730938262755707599563795739493 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-3832786791404035445512696897622212826434842434528085378044163908055195267837853411546289690673733 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G007082P08AtanDown ^ 2)) * q11EdgeS003G007082P08AtanH2) = N3.frac (-3832786791404035445512696897622212826434842434528085378044163908055195267837853411546289690673733) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-3832786791404035445512696897622212826434842434528085378044163908055195267837853411546289690673733 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2463232239697247109720737373728210479539688880887405863910788893126608588008801981864974920721071547 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G007082P08AtanDown ^ 2)) * q11EdgeS003G007082P08AtanH2)) = N3.frac (2463232239697247109720737373728210479539688880887405863910788893126608588008801981864974920721071547) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2463232239697247109720737373728210479539688880887405863910788893126608588008801981864974920721071547 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2463232239697247109720737373728210479539688880887405863910788893126608588008801981864974920721071547 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G007082P08AtanDown ^ 2)) * q11EdgeS003G007082P08AtanH2)) = q11EdgeS003G007082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G007082P08AtanDown ^ 2) 1 4 q11EdgeS003G007082P08AtanH2 q11EdgeS003G007082P08AtanH1 q11EdgeS003G007082P08AtanH2_exact hBridge33
private theorem root158SharedFracBridge_54ef864ec14a1cf3 : q11EdgeS003G007082P08AtanH0 = N3.frac (8939770948897050993100732602643412390852641550225870591739695406548487156466247369944161937575502766011470515771107165783333) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G007082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G007082P08AtanH0_exact : hsum (-q11EdgeS003G007082P08AtanDown ^ 2) 0 6 = q11EdgeS003G007082P08AtanH0 := by
  have hBridge1 : q11EdgeS003G007082P08AtanDown = N3.frac (-56000661041) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-56000661041 : Int) * (-56000661041 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3136074037028975203681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G007082P08AtanDown * q11EdgeS003G007082P08AtanDown) = N3.frac (3136074037028975203681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082P08AtanDown ^ 2) = (q11EdgeS003G007082P08AtanDown * q11EdgeS003G007082P08AtanDown) := pow_two q11EdgeS003G007082P08AtanDown
  have hBridge8 : (q11EdgeS003G007082P08AtanDown ^ 2) = N3.frac (3136074037028975203681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G007082P08AtanDown ^ 2)) = N3.frac (-3136074037028975203681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3136074037028975203681) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G007082P08AtanH0 = N3.frac (8939770948897050993100732602643412390852641550225870591739695406548487156466247369944161937575502766011470515771107165783333) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_54ef864ec14a1cf3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G007082P08AtanH1 = N3.frac (2463232239697247109720737373728210479539688880887405863910788893126608588008801981864974920721071547) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_da90b493809d00c4
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-3136074037028975203681 : Int) * (2463232239697247109720737373728210479539688880887405863910788893126608588008801981864974920721071547 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-7724878674087270057027328347023753699789021927388880218539263864856853822107369447559211540174819913933975114462898764507 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G007082P08AtanDown ^ 2)) * q11EdgeS003G007082P08AtanH1) = N3.frac (-7724878674087270057027328347023753699789021927388880218539263864856853822107369447559211540174819913933975114462898764507) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-7724878674087270057027328347023753699789021927388880218539263864856853822107369447559211540174819913933975114462898764507 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8939770948897050993100732602643412390852641550225870591739695406548487156466247369944161937575502766011470515771107165783333 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G007082P08AtanDown ^ 2)) * q11EdgeS003G007082P08AtanH1)) = N3.frac (8939770948897050993100732602643412390852641550225870591739695406548487156466247369944161937575502766011470515771107165783333) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8939770948897050993100732602643412390852641550225870591739695406548487156466247369944161937575502766011470515771107165783333 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8939770948897050993100732602643412390852641550225870591739695406548487156466247369944161937575502766011470515771107165783333 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G007082P08AtanDown ^ 2)) * q11EdgeS003G007082P08AtanH1)) = q11EdgeS003G007082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G007082P08AtanDown ^ 2) 0 5 q11EdgeS003G007082P08AtanH1 q11EdgeS003G007082P08AtanH0 q11EdgeS003G007082P08AtanH1_exact hBridge33
theorem q11EdgeS003G007082P08AtanP0_exact : (q11EdgeS003G007082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G007082P08AtanP0 := by
  have hBridge1 : q11EdgeS003G007082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G007082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_d9add524b7a8660f : q11EdgeS003G007082P08AtanP1 = N3.frac (3136074037028975203681) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G007082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G007082P08AtanP1_exact : (q11EdgeS003G007082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G007082P08AtanP1 := by
  have hBridge1 : q11EdgeS003G007082P08AtanP1 = N3.frac (3136074037028975203681) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d9add524b7a8660f
  have hBridge2 : q11EdgeS003G007082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G007082P08AtanDown = N3.frac (-56000661041) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-56000661041 : Int) * (-56000661041 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3136074037028975203681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G007082P08AtanDown * q11EdgeS003G007082P08AtanDown) = N3.frac (3136074037028975203681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G007082P08AtanDown ^ 2) = (q11EdgeS003G007082P08AtanDown * q11EdgeS003G007082P08AtanDown) := pow_two q11EdgeS003G007082P08AtanDown
  have hBridge10 : (q11EdgeS003G007082P08AtanDown ^ 2) = N3.frac (3136074037028975203681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (3136074037028975203681 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3136074037028975203681 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G007082P08AtanP0 * (q11EdgeS003G007082P08AtanDown ^ 2)) = N3.frac (3136074037028975203681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3136074037028975203681 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (3136074037028975203681 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G007082P08AtanP0 * (q11EdgeS003G007082P08AtanDown ^ 2)) = q11EdgeS003G007082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G007082P08AtanDown ^ 2) 0 q11EdgeS003G007082P08AtanP0 q11EdgeS003G007082P08AtanP1 q11EdgeS003G007082P08AtanP0_exact hBridge19
private theorem root158SharedFracBridge_6dd828908e13163b : q11EdgeS003G007082P08AtanP2 = N3.frac (9834960365727214136962381422822355435949761) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G007082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G007082P08AtanP2_exact : (q11EdgeS003G007082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G007082P08AtanP2 := by
  have hBridge1 : q11EdgeS003G007082P08AtanP2 = N3.frac (9834960365727214136962381422822355435949761) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6dd828908e13163b
  have hBridge2 : q11EdgeS003G007082P08AtanP1 = N3.frac (3136074037028975203681) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d9add524b7a8660f
  have hBridge3 : q11EdgeS003G007082P08AtanDown = N3.frac (-56000661041) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-56000661041 : Int) * (-56000661041 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3136074037028975203681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G007082P08AtanDown * q11EdgeS003G007082P08AtanDown) = N3.frac (3136074037028975203681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G007082P08AtanDown ^ 2) = (q11EdgeS003G007082P08AtanDown * q11EdgeS003G007082P08AtanDown) := pow_two q11EdgeS003G007082P08AtanDown
  have hBridge10 : (q11EdgeS003G007082P08AtanDown ^ 2) = N3.frac (3136074037028975203681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3136074037028975203681 : Int) * (3136074037028975203681 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (9834960365727214136962381422822355435949761 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G007082P08AtanP1 * (q11EdgeS003G007082P08AtanDown ^ 2)) = N3.frac (9834960365727214136962381422822355435949761) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9834960365727214136962381422822355435949761 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (9834960365727214136962381422822355435949761 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G007082P08AtanP1 * (q11EdgeS003G007082P08AtanDown ^ 2)) = q11EdgeS003G007082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G007082P08AtanDown ^ 2) 1 q11EdgeS003G007082P08AtanP1 q11EdgeS003G007082P08AtanP2 q11EdgeS003G007082P08AtanP1_exact hBridge19
private theorem root158SharedFracBridge_fcf73c8ddf87bddb : q11EdgeS003G007082P08AtanP3 = N3.frac (30843163858166110859058594707107495778228950239091978874658270241) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G007082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G007082P08AtanP3_exact : (q11EdgeS003G007082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G007082P08AtanP3 := by
  have hBridge1 : q11EdgeS003G007082P08AtanP3 = N3.frac (30843163858166110859058594707107495778228950239091978874658270241) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_fcf73c8ddf87bddb
  have hBridge2 : q11EdgeS003G007082P08AtanP2 = N3.frac (9834960365727214136962381422822355435949761) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6dd828908e13163b
  have hBridge3 : q11EdgeS003G007082P08AtanDown = N3.frac (-56000661041) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-56000661041 : Int) * (-56000661041 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3136074037028975203681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G007082P08AtanDown * q11EdgeS003G007082P08AtanDown) = N3.frac (3136074037028975203681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G007082P08AtanDown ^ 2) = (q11EdgeS003G007082P08AtanDown * q11EdgeS003G007082P08AtanDown) := pow_two q11EdgeS003G007082P08AtanDown
  have hBridge10 : (q11EdgeS003G007082P08AtanDown ^ 2) = N3.frac (3136074037028975203681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9834960365727214136962381422822355435949761 : Int) * (3136074037028975203681 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (30843163858166110859058594707107495778228950239091978874658270241 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G007082P08AtanP2 * (q11EdgeS003G007082P08AtanDown ^ 2)) = N3.frac (30843163858166110859058594707107495778228950239091978874658270241) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (30843163858166110859058594707107495778228950239091978874658270241 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (30843163858166110859058594707107495778228950239091978874658270241 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G007082P08AtanP2 * (q11EdgeS003G007082P08AtanDown ^ 2)) = q11EdgeS003G007082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G007082P08AtanDown ^ 2) 2 q11EdgeS003G007082P08AtanP2 q11EdgeS003G007082P08AtanP3 q11EdgeS003G007082P08AtanP2_exact hBridge19
private theorem root158SharedFracBridge_7e76ed66dcd2d91e : q11EdgeS003G007082P08AtanP4 = N3.frac (96726445395425177653314245979938285543742988915117328842396782286516405466504115957121) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G007082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G007082P08AtanP4_exact : (q11EdgeS003G007082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G007082P08AtanP4 := by
  have hBridge1 : q11EdgeS003G007082P08AtanP4 = N3.frac (96726445395425177653314245979938285543742988915117328842396782286516405466504115957121) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_7e76ed66dcd2d91e
  have hBridge2 : q11EdgeS003G007082P08AtanP3 = N3.frac (30843163858166110859058594707107495778228950239091978874658270241) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_fcf73c8ddf87bddb
  have hBridge3 : q11EdgeS003G007082P08AtanDown = N3.frac (-56000661041) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-56000661041 : Int) * (-56000661041 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3136074037028975203681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G007082P08AtanDown * q11EdgeS003G007082P08AtanDown) = N3.frac (3136074037028975203681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G007082P08AtanDown ^ 2) = (q11EdgeS003G007082P08AtanDown * q11EdgeS003G007082P08AtanDown) := pow_two q11EdgeS003G007082P08AtanDown
  have hBridge10 : (q11EdgeS003G007082P08AtanDown ^ 2) = N3.frac (3136074037028975203681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (30843163858166110859058594707107495778228950239091978874658270241 : Int) * (3136074037028975203681 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (96726445395425177653314245979938285543742988915117328842396782286516405466504115957121 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G007082P08AtanP3 * (q11EdgeS003G007082P08AtanDown ^ 2)) = N3.frac (96726445395425177653314245979938285543742988915117328842396782286516405466504115957121) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (96726445395425177653314245979938285543742988915117328842396782286516405466504115957121 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (96726445395425177653314245979938285543742988915117328842396782286516405466504115957121 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G007082P08AtanP3 * (q11EdgeS003G007082P08AtanDown ^ 2)) = q11EdgeS003G007082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G007082P08AtanDown ^ 2) 3 q11EdgeS003G007082P08AtanP3 q11EdgeS003G007082P08AtanP4 q11EdgeS003G007082P08AtanP3_exact hBridge19
private theorem root158SharedFracBridge_8240addf069b79a5 : q11EdgeS003G007082P08AtanP5 = N3.frac (303341294098693766671342962928016470037992462600918142730363063604306697073039256955104511950359423237362401) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G007082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G007082P08AtanP5_exact : (q11EdgeS003G007082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G007082P08AtanP5 := by
  have hBridge1 : q11EdgeS003G007082P08AtanP5 = N3.frac (303341294098693766671342962928016470037992462600918142730363063604306697073039256955104511950359423237362401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8240addf069b79a5
  have hBridge2 : q11EdgeS003G007082P08AtanP4 = N3.frac (96726445395425177653314245979938285543742988915117328842396782286516405466504115957121) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_7e76ed66dcd2d91e
  have hBridge3 : q11EdgeS003G007082P08AtanDown = N3.frac (-56000661041) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-56000661041 : Int) * (-56000661041 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3136074037028975203681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G007082P08AtanDown * q11EdgeS003G007082P08AtanDown) = N3.frac (3136074037028975203681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G007082P08AtanDown ^ 2) = (q11EdgeS003G007082P08AtanDown * q11EdgeS003G007082P08AtanDown) := pow_two q11EdgeS003G007082P08AtanDown
  have hBridge10 : (q11EdgeS003G007082P08AtanDown ^ 2) = N3.frac (3136074037028975203681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (96726445395425177653314245979938285543742988915117328842396782286516405466504115957121 : Int) * (3136074037028975203681 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (303341294098693766671342962928016470037992462600918142730363063604306697073039256955104511950359423237362401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G007082P08AtanP4 * (q11EdgeS003G007082P08AtanDown ^ 2)) = N3.frac (303341294098693766671342962928016470037992462600918142730363063604306697073039256955104511950359423237362401) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (303341294098693766671342962928016470037992462600918142730363063604306697073039256955104511950359423237362401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (303341294098693766671342962928016470037992462600918142730363063604306697073039256955104511950359423237362401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G007082P08AtanP4 * (q11EdgeS003G007082P08AtanDown ^ 2)) = q11EdgeS003G007082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G007082P08AtanDown ^ 2) 4 q11EdgeS003G007082P08AtanP4 q11EdgeS003G007082P08AtanP5 q11EdgeS003G007082P08AtanP4_exact hBridge19
private theorem root158SharedFracBridge_89bf5d67f8a9cb34 : q11EdgeS003G007082P08AtanP6 = N3.frac (951300756781684213053102353166553203331181874925106345191156273556466373306996250955158613553061469139390476985543096978186198081) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G007082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G007082P08AtanP6_exact : (q11EdgeS003G007082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G007082P08AtanP6 := by
  have hBridge1 : q11EdgeS003G007082P08AtanP6 = N3.frac (951300756781684213053102353166553203331181874925106345191156273556466373306996250955158613553061469139390476985543096978186198081) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_89bf5d67f8a9cb34
  have hBridge2 : q11EdgeS003G007082P08AtanP5 = N3.frac (303341294098693766671342962928016470037992462600918142730363063604306697073039256955104511950359423237362401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8240addf069b79a5
  have hBridge3 : q11EdgeS003G007082P08AtanDown = N3.frac (-56000661041) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-56000661041 : Int) * (-56000661041 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3136074037028975203681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G007082P08AtanDown * q11EdgeS003G007082P08AtanDown) = N3.frac (3136074037028975203681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G007082P08AtanDown ^ 2) = (q11EdgeS003G007082P08AtanDown * q11EdgeS003G007082P08AtanDown) := pow_two q11EdgeS003G007082P08AtanDown
  have hBridge10 : (q11EdgeS003G007082P08AtanDown ^ 2) = N3.frac (3136074037028975203681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (303341294098693766671342962928016470037992462600918142730363063604306697073039256955104511950359423237362401 : Int) * (3136074037028975203681 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (951300756781684213053102353166553203331181874925106345191156273556466373306996250955158613553061469139390476985543096978186198081 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G007082P08AtanP5 * (q11EdgeS003G007082P08AtanDown ^ 2)) = N3.frac (951300756781684213053102353166553203331181874925106345191156273556466373306996250955158613553061469139390476985543096978186198081) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (951300756781684213053102353166553203331181874925106345191156273556466373306996250955158613553061469139390476985543096978186198081 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (951300756781684213053102353166553203331181874925106345191156273556466373306996250955158613553061469139390476985543096978186198081 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G007082P08AtanP5 * (q11EdgeS003G007082P08AtanDown ^ 2)) = q11EdgeS003G007082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G007082P08AtanDown ^ 2) 5 q11EdgeS003G007082P08AtanP5 q11EdgeS003G007082P08AtanP6 q11EdgeS003G007082P08AtanP5_exact hBridge19
def q11EdgeS003G007082P08AtanSeries : QI := ⟨((-605228259821271923040662553521705858888712176233603526945170070850650868068507891503184334988848662011899615380511889189474808420842002952824184021790263586333 : Rat) / (3465 * 2 ^ 520)), ((-605228259810455035914959516282683548306466900430633912901380643645700639461636748717891503208355318646981742217583648280097410221415176638058466840153195827683 : Rat) / (3465 * 2 ^ 520))⟩
def q11EdgeS003G007082P08AtanShifted : QI := ⟨((220143046567020421689774235689554469342780668267533545895034235745944428537671226493959025048658458207372762012640324060558105765207642144081533144527028603460977566822788723 : Rat) / (330448150634765625 * 2 ^ 520)), ((220143046568052000435567536426112894601861322609401626181215496858152488025054397448794033566015924102598529369304998909341000845621299092921135125695402276848559297477382541 : Rat) / (330448150634765625 * 2 ^ 520))⟩
def q11EdgeS003G007082P08AtanPositive : QI := ⟨((1561501028698140071100814665717379294392710432308438878271690835962818062296845729674944885487821564473299688015145239122215092651281169784548385795736516503419511451149233779 : Rat) / (330448150634765625 * 2 ^ 520)), ((1561501028699171649852279115682117785441588937800060774089087429419795731532008702925006445807450129034860720806764542923261898911945824556411456673870636620271984855852421517 : Rat) / (330448150634765625 * 2 ^ 520))⟩
def q11EdgeS003G007082P08AtanValue : QI := ⟨((1513704250019 : Rat) / 1099511627776), ((1513704250021 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_01b41e064eeab57e : q11EdgeS003G007082P08AtanSeries.lo = N3.frac (-605228259821271923040662553521705858888712176233603526945170070850650868068507891503184334988848662011899615380511889189474808420842002952824184021790263586333) (((3465 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G007082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3ad98d54e7daf781 : q11EdgeS003G007082P08AtanSeries.hi = N3.frac (-605228259810455035914959516282683548306466900430633912901380643645700639461636748717891503208355318646981742217583648280097410221415176638058466840153195827683) (((3465 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G007082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G007082P08AtanSeries_exact : atser q11EdgeS003G007082P08AtanRatio = q11EdgeS003G007082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G007082P08AtanRatio q11EdgeS003G007082P08AtanDown q11EdgeS003G007082P08AtanUp q11EdgeS003G007082P08AtanH0 q11EdgeS003G007082P08AtanP6 q11EdgeS003G007082P08AtanSeries
    q11EdgeS003G007082P08AtanDown_exact q11EdgeS003G007082P08AtanUp_exact q11EdgeS003G007082P08AtanH0_exact q11EdgeS003G007082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G007082P08AtanDown = N3.frac (-56000661041) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G007082P08AtanUp = N3.frac (-3500041315) (68719476736) := rfl
  have hBridge6 : q11EdgeS003G007082P08AtanH0 = N3.frac (8939770948897050993100732602643412390852641550225870591739695406548487156466247369944161937575502766011470515771107165783333) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_54ef864ec14a1cf3
  have hBridge7 : q11EdgeS003G007082P08AtanP6 = N3.frac (951300756781684213053102353166553203331181874925106345191156273556466373306996250955158613553061469139390476985543096978186198081) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_89bf5d67f8a9cb34
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-56000661041 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 56000661040 rfl
  have hBridge11 : q11EdgeS003G007082P08AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-56000661041 : Int) * (8939770948897050993100732602643412390852641550225870591739695406548487156466247369944161937575502766011470515771107165783333 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (-500633082693362685469126556049411477891718188433671755997144776966706520980608250321500743762979531744566295871663217132318624580229653 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G007082P08AtanDown * q11EdgeS003G007082P08AtanH0) = N3.frac (-500633082693362685469126556049411477891718188433671755997144776966706520980608250321500743762979531744566295871663217132318624580229653) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G007082P08AtanDown) = N3.frac (56000661041) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-56000661041) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (56000661041 : Int) * (951300756781684213053102353166553203331181874925106345191156273556466373306996250955158613553061469139390476985543096978186198081 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (53273471228577879652287612613159618958042268243603737697928282826296344945279667283597610007976504001112488083010710431172796649718565662321 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G007082P08AtanDown) * q11EdgeS003G007082P08AtanP6) = N3.frac (53273471228577879652287612613159618958042268243603737697928282826296344945279667283597610007976504001112488083010710431172796649718565662321) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (53273471228577879652287612613159618958042268243603737697928282826296344945279667283597610007976504001112488083010710431172796649718565662321 : Int) * 1 * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (4097959325275221511714431739473816842926328326431056745994483294330488072713820560276739231382808000085576006385439263936368973055274281717 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G007082P08AtanDown) * q11EdgeS003G007082P08AtanP6) / (13 : Rat)) = N3.frac (4097959325275221511714431739473816842926328326431056745994483294330488072713820560276739231382808000085576006385439263936368973055274281717) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt32 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt33 : ((-500633082693362685469126556049411477891718188433671755997144776966706520980608250321500743762979531744566295871663217132318624580229653 : Int) * ((1 * 2 ^ 520 : Nat) : Int) - (4097959325275221511714431739473816842926328326431056745994483294330488072713820560276739231382808000085576006385439263936368973055274281717 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((3465 * 2 ^ 520 : Nat) : Int) : Int) = (-605228259821271923040662553521705858888712176233603526945170070850650868068507891503184334988848662011899615380511889189474808420842002952824184021790263586333 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G007082P08AtanDown * q11EdgeS003G007082P08AtanH0) - (((-q11EdgeS003G007082P08AtanDown) * q11EdgeS003G007082P08AtanP6) / (13 : Rat))) = N3.frac (-605228259821271923040662553521705858888712176233603526945170070850650868068507891503184334988848662011899615380511889189474808420842002952824184021790263586333) (((3465 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt37 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt38 : ((-500633082693362685469126556049411477891718188433671755997144776966706520980608250321500743762979531744566295871663217132318624580229653 : Int) * ((1 * 2 ^ 520 : Nat) : Int) + (4097959325275221511714431739473816842926328326431056745994483294330488072713820560276739231382808000085576006385439263936368973055274281717 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((3465 * 2 ^ 520 : Nat) : Int) : Int) = (-605228259821271894641804429364420782707700221680052805465714768683427618326738661792901991082072179294096741897652448596433084169747903873787200748739491287523 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G007082P08AtanDown * q11EdgeS003G007082P08AtanH0) + (((-q11EdgeS003G007082P08AtanDown) * q11EdgeS003G007082P08AtanP6) / (13 : Rat))) = N3.frac (-605228259821271894641804429364420782707700221680052805465714768683427618326738661792901991082072179294096741897652448596433084169747903873787200748739491287523) (((3465 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-3500041315 : Int) * 1099511627776 - (-56000661041 : Int) * 68719476736) * (1099511627776 : Int) = (1 : Int) * 68719476736 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS003G007082P08AtanUp - q11EdgeS003G007082P08AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt48 : ((-605228259821271894641804429364420782707700221680052805465714768683427618326738661792901991082072179294096741897652448596433084169747903873787200748739491287523 : Int) * 1099511627776 + (1 : Int) * ((3465 * 2 ^ 520 : Nat) : Int)) * (((3465 * 2 ^ 520 : Nat) : Int) : Int) = (-605228259810455035914959516282683548306466900430633912901380643645700639461636748717891503208355318646981742217583648280097410221415176638058466840153195827683 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G007082P08AtanDown * q11EdgeS003G007082P08AtanH0) + (((-q11EdgeS003G007082P08AtanDown) * q11EdgeS003G007082P08AtanP6) / (13 : Rat))) + (q11EdgeS003G007082P08AtanUp - q11EdgeS003G007082P08AtanDown)) = N3.frac (-605228259810455035914959516282683548306466900430633912901380643645700639461636748717891503208355318646981742217583648280097410221415176638058466840153195827683) (((3465 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G007082P08AtanSeries.lo = N3.frac (-605228259821271923040662553521705858888712176233603526945170070850650868068507891503184334988848662011899615380511889189474808420842002952824184021790263586333) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_01b41e064eeab57e
  have hBridge53 : q11EdgeS003G007082P08AtanSeries.hi = N3.frac (-605228259810455035914959516282683548306466900430633912901380643645700639461636748717891503208355318646981742217583648280097410221415176638058466840153195827683) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3ad98d54e7daf781
  have hInt54 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt55 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt56 : (-605228259821271923040662553521705858888712176233603526945170070850650868068507891503184334988848662011899615380511889189474808420842002952824184021790263586333 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) = (-605228259821271923040662553521705858888712176233603526945170070850650868068507891503184334988848662011899615380511889189474808420842002952824184021790263586333 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G007082P08AtanDown * q11EdgeS003G007082P08AtanH0) - (((-q11EdgeS003G007082P08AtanDown) * q11EdgeS003G007082P08AtanP6) / (13 : Rat))) = q11EdgeS003G007082P08AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt59 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt60 : (-605228259810455035914959516282683548306466900430633912901380643645700639461636748717891503208355318646981742217583648280097410221415176638058466840153195827683 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) = (-605228259810455035914959516282683548306466900430633912901380643645700639461636748717891503208355318646981742217583648280097410221415176638058466840153195827683 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G007082P08AtanDown * q11EdgeS003G007082P08AtanH0) + (((-q11EdgeS003G007082P08AtanDown) * q11EdgeS003G007082P08AtanP6) / (13 : Rat))) + (q11EdgeS003G007082P08AtanUp - q11EdgeS003G007082P08AtanDown)) = q11EdgeS003G007082P08AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_767deeabe7e760f1 : q11EdgeS003G007082P08AtanShifted.lo = N3.frac (220143046567020421689774235689554469342780668267533545895034235745944428537671226493959025048658458207372762012640324060558105765207642144081533144527028603460977566822788723) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G007082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_40f8ce14e7ed6223 : q11EdgeS003G007082P08AtanShifted.hi = N3.frac (220143046568052000435567536426112894601861322609401626181215496858152488025054397448794033566015924102598529369304998909341000845621299092921135125695402276848559297477382541) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G007082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G007082P08AtanShifted_exact : atanS q11EdgeS003G007082P08AtanReduced = q11EdgeS003G007082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G007082P08AtanReduced q11EdgeS003G007082P08AtanRatio q11EdgeS003G007082P08AtanIndex q11EdgeS003G007082P08AtanSeries q11EdgeS003G007082P08AtanShifted
    q11EdgeS003G007082P08AtanIndex_exact q11EdgeS003G007082P08AtanRatio_exact q11EdgeS003G007082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G007082P08AtanSeries.lo = N3.frac (-605228259821271923040662553521705858888712176233603526945170070850650868068507891503184334988848662011899615380511889189474808420842002952824184021790263586333) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_01b41e064eeab57e
  have hBridge9 : q11EdgeS003G007082P08AtanSeries.hi = N3.frac (-605228259810455035914959516282683548306466900430633912901380643645700639461636748717891503208355318646981742217583648280097410221415176638058466840153195827683) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3ad98d54e7daf781
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt12 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt13 : ((244978663126864154172 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) + (-605228259821271923040662553521705858888712176233603526945170070850650868068507891503184334988848662011899615380511889189474808420842002952824184021790263586333 : Int) * 1000000000000000000000) * (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) = (220143046567020421689774235689554469342780668267533545895034235745944428537671226493959025048658458207372762012640324060558105765207642144081533144527028603460977566822788723 : Int) * 1000000000000000000000 * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G007082P08AtanSeries.lo) = N3.frac (220143046567020421689774235689554469342780668267533545895034235745944428537671226493959025048658458207372762012640324060558105765207642144081533144527028603460977566822788723) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt17 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt18 : ((244978663126864154174 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) + (-605228259810455035914959516282683548306466900430633912901380643645700639461636748717891503208355318646981742217583648280097410221415176638058466840153195827683 : Int) * 1000000000000000000000) * (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) = (220143046568052000435567536426112894601861322609401626181215496858152488025054397448794033566015924102598529369304998909341000845621299092921135125695402276848559297477382541 : Int) * 1000000000000000000000 * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G007082P08AtanSeries.hi) = N3.frac (220143046568052000435567536426112894601861322609401626181215496858152488025054397448794033566015924102598529369304998909341000845621299092921135125695402276848559297477382541) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G007082P08AtanShifted.lo = N3.frac (220143046567020421689774235689554469342780668267533545895034235745944428537671226493959025048658458207372762012640324060558105765207642144081533144527028603460977566822788723) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_767deeabe7e760f1
  have hBridge21 : q11EdgeS003G007082P08AtanShifted.hi = N3.frac (220143046568052000435567536426112894601861322609401626181215496858152488025054397448794033566015924102598529369304998909341000845621299092921135125695402276848559297477382541) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_40f8ce14e7ed6223
  have hInt22 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt23 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt24 : (220143046567020421689774235689554469342780668267533545895034235745944428537671226493959025048658458207372762012640324060558105765207642144081533144527028603460977566822788723 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) = (220143046567020421689774235689554469342780668267533545895034235745944428537671226493959025048658458207372762012640324060558105765207642144081533144527028603460977566822788723 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G007082P08AtanSeries.lo) = q11EdgeS003G007082P08AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt27 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt28 : (220143046568052000435567536426112894601861322609401626181215496858152488025054397448794033566015924102598529369304998909341000845621299092921135125695402276848559297477382541 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) = (220143046568052000435567536426112894601861322609401626181215496858152488025054397448794033566015924102598529369304998909341000845621299092921135125695402276848559297477382541 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G007082P08AtanSeries.hi) = q11EdgeS003G007082P08AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G007082P08AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_c0bf041fbb210b91 : q11EdgeS003G007082P08AtanPositive.lo = N3.frac (1561501028698140071100814665717379294392710432308438878271690835962818062296845729674944885487821564473299688015145239122215092651281169784548385795736516503419511451149233779) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G007082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_74184a7a7b837994 : q11EdgeS003G007082P08AtanPositive.hi = N3.frac (1561501028699171649852279115682117785441588937800060774089087429419795731532008702925006445807450129034860720806764542923261898911945824556411456673870636620271984855852421517) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G007082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G007082P08AtanPositive_exact : atanP q11EdgeS003G007082P08AtanMagnitude = q11EdgeS003G007082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G007082P08AtanMagnitude q11EdgeS003G007082P08AtanReduced q11EdgeS003G007082P08AtanShifted q11EdgeS003G007082P08AtanPositive
    q11EdgeS003G007082P08AtanReduced_exact q11EdgeS003G007082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G007082P08AtanMagnitude = N3.frac (5714619333041497271791) (1123293124350000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1123293124350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1123293124349999999999 rfl
  have hInt7 : (1 : Int) * 1123293124350000000000 < (5714619333041497271791 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4591326208691497271790 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G007082P08AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G007082P08AtanShifted.lo = N3.frac (220143046567020421689774235689554469342780668267533545895034235745944428537671226493959025048658458207372762012640324060558105765207642144081533144527028603460977566822788723) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_767deeabe7e760f1
  have hBridge24 : q11EdgeS003G007082P08AtanShifted.hi = N3.frac (220143046568052000435567536426112894601861322609401626181215496858152488025054397448794033566015924102598529369304998909341000845621299092921135125695402276848559297477382541) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_40f8ce14e7ed6223
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt32 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt33 : ((157079632679489661923 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) - (220143046568052000435567536426112894601861322609401626181215496858152488025054397448794033566015924102598529369304998909341000845621299092921135125695402276848559297477382541 : Int) * 100000000000000000000) * (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) = (1561501028698140071100814665717379294392710432308438878271690835962818062296845729674944885487821564473299688015145239122215092651281169784548385795736516503419511451149233779 : Int) * 100000000000000000000 * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G007082P08AtanShifted.hi) = N3.frac (1561501028698140071100814665717379294392710432308438878271690835962818062296845729674944885487821564473299688015145239122215092651281169784548385795736516503419511451149233779) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt42 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt43 : ((314159265358979323847 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) - (220143046567020421689774235689554469342780668267533545895034235745944428537671226493959025048658458207372762012640324060558105765207642144081533144527028603460977566822788723 : Int) * 200000000000000000000) * (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) = (1561501028699171649852279115682117785441588937800060774089087429419795731532008702925006445807450129034860720806764542923261898911945824556411456673870636620271984855852421517 : Int) * 200000000000000000000 * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G007082P08AtanShifted.lo) = N3.frac (1561501028699171649852279115682117785441588937800060774089087429419795731532008702925006445807450129034860720806764542923261898911945824556411456673870636620271984855852421517) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G007082P08AtanPositive.lo = N3.frac (1561501028698140071100814665717379294392710432308438878271690835962818062296845729674944885487821564473299688015145239122215092651281169784548385795736516503419511451149233779) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c0bf041fbb210b91
  have hBridge46 : q11EdgeS003G007082P08AtanPositive.hi = N3.frac (1561501028699171649852279115682117785441588937800060774089087429419795731532008702925006445807450129034860720806764542923261898911945824556411456673870636620271984855852421517) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_74184a7a7b837994
  have hInt47 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt48 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt49 : (1561501028698140071100814665717379294392710432308438878271690835962818062296845729674944885487821564473299688015145239122215092651281169784548385795736516503419511451149233779 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) = (1561501028698140071100814665717379294392710432308438878271690835962818062296845729674944885487821564473299688015145239122215092651281169784548385795736516503419511451149233779 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G007082P08AtanShifted.hi) = q11EdgeS003G007082P08AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt52 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt53 : (1561501028699171649852279115682117785441588937800060774089087429419795731532008702925006445807450129034860720806764542923261898911945824556411456673870636620271984855852421517 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) = (1561501028699171649852279115682117785441588937800060774089087429419795731532008702925006445807450129034860720806764542923261898911945824556411456673870636620271984855852421517 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G007082P08AtanShifted.lo) = q11EdgeS003G007082P08AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G007082P08AtanValue_exact : atanI q11EdgeS003G007082P08AtanArgument = q11EdgeS003G007082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G007082P08AtanArgument q11EdgeS003G007082P08AtanMagnitude q11EdgeS003G007082P08AtanPositive q11EdgeS003G007082P08AtanValue
    q11EdgeS003G007082P08AtanMagnitude_exact q11EdgeS003G007082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G007082P08AtanArgument = N3.frac (5714619333041497271791) (1123293124350000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1123293124350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1123293124349999999999 rfl
  have hInt7 : (0 : Int) * 1123293124350000000000 ≤ (5714619333041497271791 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5714619333041497271791 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G007082P08AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G007082P08AtanPositive.lo = N3.frac (1561501028698140071100814665717379294392710432308438878271690835962818062296845729674944885487821564473299688015145239122215092651281169784548385795736516503419511451149233779) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c0bf041fbb210b91
  have hBridge10 : q11EdgeS003G007082P08AtanPositive.hi = N3.frac (1561501028699171649852279115682117785441588937800060774089087429419795731532008702925006445807450129034860720806764542923261898911945824556411456673870636620271984855852421517) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_74184a7a7b837994
  have hInt11 : 0 < ((330448150634765625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt12 : (1513704250019 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) ≤ (1561501028698140071100814665717379294392710432308438878271690835962818062296845729674944885487821564473299688015145239122215092651281169784548385795736516503419511451149233779 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 163042393302074051429771718131610709405320228642831898899803977693784016418300719942519082459187007112143633095138380343133534158135834742641294462018009851765938243453845504 rfl
  have hInt13 : (1561501028698140071100814665717379294392710432308438878271690835962818062296845729674944885487821564473299688015145239122215092651281169784548385795736516503419511451149233779 : Int) * 1099511627776 < ((1513704250019 : Int)+1) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 971187452333939106529798511819152396837746240311090050656156481351526344035919013324534004531738783340638602955061184261560245235013453950337040347700774148234061756546154495 rfl
  have hBridge14 : (rdn q11EdgeS003G007082P08AtanPositive.lo) = N3.frac (1513704250019) 1099511627776 := root129_rdn_cert (1513704250019 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((330448150634765625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt16 : ((1513704250021 : Int)-1) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) < (1561501028699171649852279115682117785441588937800060774089087429419795731532008702925006445807450129034860720806764542923261898911945824556411456673870636620271984855852421517 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 163045379867872017996325583495258755513599560197724479782671644685031310783212265916679860256540140944415530237776820167942082645237531448971094978269588708716702187957256191 rfl
  have hInt17 : (1561501028699171649852279115682117785441588937800060774089087429419795731532008702925006445807450129034860720806764542923261898911945824556411456673870636620271984855852421517 : Int) * 1099511627776 ≤ (1513704250021 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 971184465768141139963244646455504350729466908756197469773288814360279049671007467350373226734385649508366705812422744436751696747911757244007239831449195291283297812042743808 rfl
  have hBridge18 : (rup q11EdgeS003G007082P08AtanPositive.hi) = N3.frac (1513704250021) 1099511627776 := root129_rup_cert (1513704250021 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G007082P08AtanValue.lo = N3.frac (1513704250019) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G007082P08AtanValue.hi = N3.frac (1513704250021) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1513704250019 : Int) * 1099511627776 = (1513704250019 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G007082P08AtanPositive.lo) = q11EdgeS003G007082P08AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1513704250021 : Int) * 1099511627776 = (1513704250021 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G007082P08AtanPositive.hi) = q11EdgeS003G007082P08AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G007082P08 : EV := ⟨⟨((-364953305043 : Rat) / 549755813888), ((-729906610059 : Rat) / 1099511627776)⟩, ⟨((157193162577 : Rat) / 1099511627776), ((314386325199 : Rat) / 2199023255552)⟩, ⟨((1513704250019 : Rat) / 1099511627776), ((1513704250021 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G007082P08AtU_exact : edge q11EdgeS003G007082P08U q11EdgeS003G007082Y = q11EdgeS003G007082P08 := by
  refine q11Edge082_exact q11EdgeS003G007082P08U q11EdgeS003G007082Y q11EdgeS003G007082P08LogArgument q11EdgeS003G007082P08AtanArgument q11EdgeS003G007082P08LogValue q11EdgeS003G007082P08AtanValue q11EdgeS003G007082P08
    q11EdgeS003G007082P08LogArgument_exact q11EdgeS003G007082P08AtanArgument_exact q11EdgeS003G007082P08LogValue_exact q11EdgeS003G007082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G007082P08U = N3.frac (5714619333041497271791) (5048122173231326045000) := rfl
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
  have hInt18 : (0 : Int) * 5048122173231326045000 ≤ (5714619333041497271791 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5714619333041497271791 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G007082P08U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1009624434646265209 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1009624434646265208 rfl
  have hInt22 : (0 : Int) * 1009624434646265209 ≤ (224658624870000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 224658624870000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G007082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G007082P08LogValue.lo = N3.frac (157193162577) (549755813888) := rfl
  have hBridge25 : q11EdgeS003G007082P08LogValue.hi = N3.frac (314386325199) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (157193162577 : Int) * (1099511627776 : Int) = (157193162577 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G007082P08LogValue.lo) = N3.frac (157193162577) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (314386325199 : Int) * (2199023255552 : Int) = (314386325199 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G007082P08LogValue.hi) = N3.frac (314386325199) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G007082P08AtanValue.lo = N3.frac (1513704250019) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G007082P08AtanValue.hi = N3.frac (1513704250021) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((157193162577 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-942318465199 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G007082P08LogValue.lo) - (1 : Rat)) = N3.frac (-942318465199) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5048122173231326045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5550469027901693953532934225920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (5714619333041497271791 : Int) * (-942318465199 : Int) * (5550469027901693953532934225920000 : Int) = (-5384991319108196737731040877901409 : Int) * 5048122173231326045000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS003G007082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G007082P08LogValue.lo) - (1 : Rat))) = N3.frac (-5384991319108196737731040877901409) (5550469027901693953532934225920000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1009624434646265209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8672607856096396802395209728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (224658624870000000 : Int) * (1513704250019 : Int) * (8672607856096396802395209728 : Int) = (2656771213040181338847890625 : Int) * 1009624434646265209 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G007082Y * q11EdgeS003G007082P08AtanValue.lo) = N3.frac (2656771213040181338847890625) (8672607856096396802395209728) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5550469027901693953532934225920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8672607856096396802395209728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5550469027901693953532934225920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-5384991319108196737731040877901409 : Int) * 8672607856096396802395209728 + (2656771213040181338847890625 : Int) * 5550469027901693953532934225920000) * (5550469027901693953532934225920000 : Int) = (-3684657742762480680868390877901409 : Int) * 5550469027901693953532934225920000 * 8672607856096396802395209728 := rfl
  have hBridge57 : ((q11EdgeS003G007082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G007082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS003G007082Y * q11EdgeS003G007082P08AtanValue.lo)) = N3.frac (-3684657742762480680868390877901409) (5550469027901693953532934225920000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((314386325199 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1884636930353 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G007082P08LogValue.hi) - (1 : Rat)) = N3.frac (-1884636930353) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5048122173231326045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (382790967441496134726409256960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (5714619333041497271791 : Int) * (-1884636930353 : Int) * (382790967441496134726409256960000 : Int) = (-371378711653766745016386702709387 : Int) * 5048122173231326045000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G007082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G007082P08LogValue.hi) - (1 : Rat))) = N3.frac (-371378711653766745016386702709387) (382790967441496134726409256960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1009624434646265209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8672607856096396802395209728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (224658624870000000 : Int) * (1513704250021 : Int) * (8672607856096396802395209728 : Int) = (2656771213043691629861484375 : Int) * 1009624434646265209 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G007082Y * q11EdgeS003G007082P08AtanValue.hi) = N3.frac (2656771213043691629861484375) (8672607856096396802395209728) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (382790967441496134726409256960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8672607856096396802395209728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11100938055803387907065868451840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-371378711653766745016386702709387 : Int) * 8672607856096396802395209728 + (2656771213043691629861484375 : Int) * 382790967441496134726409256960000) * (11100938055803387907065868451840000 : Int) = (-7369315485263310319252514378572223 : Int) * 382790967441496134726409256960000 * 8672607856096396802395209728 := rfl
  have hBridge77 : ((q11EdgeS003G007082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G007082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS003G007082Y * q11EdgeS003G007082P08AtanValue.hi)) = N3.frac (-7369315485263310319252514378572223) (11100938055803387907065868451840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5550469027901693953532934225920000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-729906610086 : Int) * 5550469027901693953532934225920000 ≤ (-3684657742762480680868390877901409 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 844166918909988810865798195183616 rfl
  have hInt80 : (-3684657742762480680868390877901409 : Int) * 1099511627776 < ((-729906610086 : Int)+1) * 5550469027901693953532934225920000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4706302108991705142667136030736383 rfl
  have hBridge81 : (rdn ((q11EdgeS003G007082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G007082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS003G007082Y * q11EdgeS003G007082P08AtanValue.lo))) = N3.frac (-729906610086) 1099511627776 := root129_rdn_cert (-729906610086 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11100938055803387907065868451840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-729906610059 : Int)-1) * 11100938055803387907065868451840000 < (-7369315485263310319252514378572223 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 752308018096046847644764001533951 rfl
  have hInt84 : (-7369315485263310319252514378572223 : Int) * 1099511627776 ≤ (-729906610059 : Int) * 11100938055803387907065868451840000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10348630037707341059421104450306048 rfl
  have hBridge85 : (rup ((q11EdgeS003G007082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G007082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS003G007082Y * q11EdgeS003G007082P08AtanValue.hi))) = N3.frac (-729906610059) 1099511627776 := root129_rup_cert (-729906610059 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G007082P08.g.lo = N3.frac (-364953305043) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-729906610086 : Int) * 549755813888 = (-364953305043 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G007082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G007082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS003G007082Y * q11EdgeS003G007082P08AtanValue.lo))) = q11EdgeS003G007082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G007082P08.g.hi = N3.frac (-729906610059) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-729906610059 : Int) * 1099511627776 = (-729906610059 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G007082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G007082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS003G007082Y * q11EdgeS003G007082P08AtanValue.hi))) = q11EdgeS003G007082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G007082P08.l.lo = N3.frac (157193162577) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (157193162577 : Int) * 1099511627776 = (157193162577 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G007082P08LogValue.lo) = q11EdgeS003G007082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G007082P08.l.hi = N3.frac (314386325199) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (314386325199 : Int) * 2199023255552 = (314386325199 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G007082P08LogValue.hi) = q11EdgeS003G007082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G007082P08.a.lo = N3.frac (1513704250019) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1513704250019 : Int) * 1099511627776 = (1513704250019 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G007082P08AtanValue.lo = q11EdgeS003G007082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G007082P08.a.hi = N3.frac (1513704250021) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1513704250021 : Int) * 1099511627776 = (1513704250021 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G007082P08AtanValue.hi = q11EdgeS003G007082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G007082P08_exact : edge (q11EdgeS003G007082X - pinnedEdge 8) q11EdgeS003G007082Y = q11EdgeS003G007082P08 := by
  rw [q11EdgeS003G007082P08U_exact]
  exact q11EdgeS003G007082P08AtU_exact

end Li2Lean.P0.Q11Data
end
