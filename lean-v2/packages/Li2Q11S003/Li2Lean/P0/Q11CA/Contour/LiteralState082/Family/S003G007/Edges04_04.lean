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
def q11EdgeS003G007082P04U : Rat := ((8238680419657160294291 : Rat) / 5048122173231326045000)
def q11EdgeS003G007082P04LogArgument : Rat := ((69137642500454267421793438028250633727192681 : Rat) / 25483537475869766202967303309095342025000000)
def q11EdgeS003G007082P04AtanArgument : Rat := ((8238680419657160294291 : Rat) / 1123293124350000000000)
theorem q11EdgeS003G007082P04U_exact : q11EdgeS003G007082X - pinnedEdge 4 = q11EdgeS003G007082P04U := by
  have hBridge1 : q11EdgeS003G007082X = N3.frac (12024772049580654828041) (5048122173231326045000) := rfl
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5048122173231326045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5048122173231326045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12024772049580654828041 : Int) * 32 - (24 : Int) * 5048122173231326045000) * (5048122173231326045000 : Int) = (8238680419657160294291 : Int) * 5048122173231326045000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G007082X - pinnedEdge 4) = N3.frac (8238680419657160294291) (5048122173231326045000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G007082P04U = N3.frac (8238680419657160294291) (5048122173231326045000) := rfl
  have hInt9 : (5048122173231326045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5048122173231326045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (8238680419657160294291 : Int) * 5048122173231326045000 = (8238680419657160294291 : Int) * 5048122173231326045000 := rfl
  have hBridge12 : (q11EdgeS003G007082X - pinnedEdge 4) = q11EdgeS003G007082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G007082P04LogArgument_exact : q11EdgeS003G007082P04U ^ 2 + q11EdgeS003G007082Y ^ 2 = q11EdgeS003G007082P04LogArgument := by
  have hBridge1 : q11EdgeS003G007082P04U = N3.frac (8238680419657160294291) (5048122173231326045000) := rfl
  have hInt2 : (5048122173231326045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5048122173231326045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25483537475869766202967303309095342025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8238680419657160294291 : Int) * (8238680419657160294291 : Int) * (25483537475869766202967303309095342025000000 : Int) = (67875855057242282858870938028250633727192681 : Int) * 5048122173231326045000 * 5048122173231326045000 := rfl
  have hBridge6 : (q11EdgeS003G007082P04U * q11EdgeS003G007082P04U) = N3.frac (67875855057242282858870938028250633727192681) (25483537475869766202967303309095342025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082P04U ^ 2) = (q11EdgeS003G007082P04U * q11EdgeS003G007082P04U) := pow_two q11EdgeS003G007082P04U
  have hBridge8 : (q11EdgeS003G007082P04U ^ 2) = N3.frac (67875855057242282858870938028250633727192681) (25483537475869766202967303309095342025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((67875855057242282858870938028250633727192681 : Int) * 1019341499034790648118692132363813681 + (50471497728479382516900000000000000 : Int) * 25483537475869766202967303309095342025000000) * (25483537475869766202967303309095342025000000 : Int) = (69137642500454267421793438028250633727192681 : Int) * 25483537475869766202967303309095342025000000 * 1019341499034790648118692132363813681 := rfl
  have hBridge21 : ((q11EdgeS003G007082P04U ^ 2) + (q11EdgeS003G007082Y ^ 2)) = N3.frac (69137642500454267421793438028250633727192681) (25483537475869766202967303309095342025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G007082P04LogArgument = N3.frac (69137642500454267421793438028250633727192681) (25483537475869766202967303309095342025000000) := rfl
  have hInt23 : (25483537475869766202967303309095342025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25483537475869766202967303309095342025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (69137642500454267421793438028250633727192681 : Int) * 25483537475869766202967303309095342025000000 = (69137642500454267421793438028250633727192681 : Int) * 25483537475869766202967303309095342025000000 := rfl
  have hBridge26 : ((q11EdgeS003G007082P04U ^ 2) + (q11EdgeS003G007082Y ^ 2)) = q11EdgeS003G007082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G007082P04AtanArgument_exact : q11EdgeS003G007082P04U / q11EdgeS003G007082Y = q11EdgeS003G007082P04AtanArgument := by
  have hBridge1 : q11EdgeS003G007082P04U = N3.frac (8238680419657160294291) (5048122173231326045000) := rfl
  have hBridge2 : q11EdgeS003G007082Y = N3.frac (224658624870000000) (1009624434646265209) := rfl
  have hInt3 : (5048122173231326045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1009624434646265209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1123293124350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (224658624870000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8238680419657160294291 : Int) * 1009624434646265209 * (1123293124350000000000 : Int) = (8238680419657160294291 : Int) * 5048122173231326045000 * (224658624870000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G007082P04U / q11EdgeS003G007082Y) = N3.frac (8238680419657160294291) (1123293124350000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G007082P04AtanArgument = N3.frac (8238680419657160294291) (1123293124350000000000) := rfl
  have hInt10 : (1123293124350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1123293124350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (8238680419657160294291 : Int) * 1123293124350000000000 = (8238680419657160294291 : Int) * 1123293124350000000000 := rfl
  have hBridge13 : (q11EdgeS003G007082P04U / q11EdgeS003G007082Y) = q11EdgeS003G007082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G007082P04LogK : Int := 2
def q11EdgeS003G007082P04LogDown : Rat := ((745752448205 : Rat) / 1099511627776)
def q11EdgeS003G007082P04LogUp : Rat := ((372876224103 : Rat) / 549755813888)
def q11EdgeS003G007082P04LogY : Rat := ((-353759179571 : Rat) / 1845264075981)
theorem q11EdgeS003G007082P04LogK_exact : logRed q11EdgeS003G007082P04LogArgument = q11EdgeS003G007082P04LogK := by
  have hBridge1 : q11EdgeS003G007082P04LogArgument = N3.frac (69137642500454267421793438028250633727192681) (25483537475869766202967303309095342025000000) := rfl
  have hInt2 : (25483537475869766202967303309095342025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-7602477778208874314241490190631850611482279 : Int) * 69137642500454267421793438028250633727192681 + (20625762465087803103067609470211270574151474 : Int) * 25483537475869766202967303309095342025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G007082P04LogArgument.num = (69137642500454267421793438028250633727192681 : Int) ∧ q11EdgeS003G007082P04LogArgument.den = (25483537475869766202967303309095342025000000 : Nat) := N3.canonical hInt2 (-7602477778208874314241490190631850611482279) (20625762465087803103067609470211270574151474) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 69137642500454267421793438028250633727192681 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (69137642500454267421793438028250633727192681 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 69137642500454267421793438028250633727192681 = 145 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25483537475869766202967303309095342025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25483537475869766202967303309095342025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25483537475869766202967303309095342025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (25483537475869766202967303309095342025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (50967074951739532405934606618190684050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (69137642500454267421793438028250633727192681 : Int) * 1 * (50967074951739532405934606618190684050000000 : Int) = (69137642500454267421793438028250633727192681 : Int) * 25483537475869766202967303309095342025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS003G007082P04LogArgument / pow2z (1 : Int)) = N3.frac (69137642500454267421793438028250633727192681) (50967074951739532405934606618190684050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (50967074951739532405934606618190684050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50967074951739532405934606618190684049999999 rfl
  have hInt41 : (4 : Int) * 50967074951739532405934606618190684050000000 < (69137642500454267421793438028250633727192681 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3544627694404672641641887611989164981578042 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS003G007082P04LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (145 : Int) - 144 = 1 := rfl
  have he : (Nat.log2 q11EdgeS003G007082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G007082P04LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 69137642500454267421793438028250633727192681 : Int) - (Nat.log2 25483537475869766202967303309095342025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS003G007082P04LogArgument (1) he hBridge42
theorem q11EdgeS003G007082P04LogDown_exact : rdn (q11EdgeS003G007082P04LogArgument / pow2z q11EdgeS003G007082P04LogK) = q11EdgeS003G007082P04LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G007082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G007082P04LogK]
  have hBridge8 : pow2z q11EdgeS003G007082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G007082P04LogArgument = N3.frac (69137642500454267421793438028250633727192681) (25483537475869766202967303309095342025000000) := rfl
  have hInt10 : (25483537475869766202967303309095342025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (101934149903479064811869213236381368100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (69137642500454267421793438028250633727192681 : Int) * 1 * (101934149903479064811869213236381368100000000 : Int) = (69137642500454267421793438028250633727192681 : Int) * 25483537475869766202967303309095342025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G007082P04LogArgument / pow2z q11EdgeS003G007082P04LogK) = N3.frac (69137642500454267421793438028250633727192681) (101934149903479064811869213236381368100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (101934149903479064811869213236381368100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (745752448205 : Int) * 101934149903479064811869213236381368100000000 ≤ (69137642500454267421793438028250633727192681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 54653361966376310378637527466901340603507456 rfl
  have hInt18 : (69137642500454267421793438028250633727192681 : Int) * 1099511627776 < ((745752448205 : Int)+1) * 101934149903479064811869213236381368100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 47280787937102754433231685769480027496492543 rfl
  have hBridge19 : (rdn (q11EdgeS003G007082P04LogArgument / pow2z q11EdgeS003G007082P04LogK)) = N3.frac (745752448205) 1099511627776 := root129_rdn_cert (745752448205 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G007082P04LogDown = N3.frac (745752448205) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (745752448205 : Int) * 1099511627776 = (745752448205 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G007082P04LogArgument / pow2z q11EdgeS003G007082P04LogK)) = q11EdgeS003G007082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G007082P04LogUp_exact : rup (q11EdgeS003G007082P04LogArgument / pow2z q11EdgeS003G007082P04LogK) = q11EdgeS003G007082P04LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G007082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G007082P04LogK]
  have hBridge8 : pow2z q11EdgeS003G007082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G007082P04LogArgument = N3.frac (69137642500454267421793438028250633727192681) (25483537475869766202967303309095342025000000) := rfl
  have hInt10 : (25483537475869766202967303309095342025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (101934149903479064811869213236381368100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (69137642500454267421793438028250633727192681 : Int) * 1 * (101934149903479064811869213236381368100000000 : Int) = (69137642500454267421793438028250633727192681 : Int) * 25483537475869766202967303309095342025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G007082P04LogArgument / pow2z q11EdgeS003G007082P04LogK) = N3.frac (69137642500454267421793438028250633727192681) (101934149903479064811869213236381368100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (101934149903479064811869213236381368100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((745752448206 : Int)-1) * 101934149903479064811869213236381368100000000 < (69137642500454267421793438028250633727192681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54653361966376310378637527466901340603507455 rfl
  have hInt18 : (69137642500454267421793438028250633727192681 : Int) * 1099511627776 ≤ (745752448206 : Int) * 101934149903479064811869213236381368100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 47280787937102754433231685769480027496492544 rfl
  have hBridge19 : (rup (q11EdgeS003G007082P04LogArgument / pow2z q11EdgeS003G007082P04LogK)) = N3.frac (745752448206) 1099511627776 := root129_rup_cert (745752448206 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G007082P04LogUp = N3.frac (372876224103) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (745752448206 : Int) * 549755813888 = (372876224103 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G007082P04LogArgument / pow2z q11EdgeS003G007082P04LogK)) = q11EdgeS003G007082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G007082P04LogY_exact : logCoordinate q11EdgeS003G007082P04LogDown = q11EdgeS003G007082P04LogY := by
  have hBridge1 : q11EdgeS003G007082P04LogDown = N3.frac (745752448205) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((745752448205 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-353759179571 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G007082P04LogDown - (1 : Rat)) = N3.frac (-353759179571) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((745752448205 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1845264075981 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G007082P04LogDown + (1 : Rat)) = N3.frac (1845264075981) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1845264075981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1845264075981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-353759179571 : Int) * 1099511627776 * (1845264075981 : Int) = (-353759179571 : Int) * 1099511627776 * (1845264075981 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G007082P04LogDown - (1 : Rat)) / (q11EdgeS003G007082P04LogDown + (1 : Rat))) = N3.frac (-353759179571) (1845264075981) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G007082P04LogDown = ((q11EdgeS003G007082P04LogDown - (1 : Rat)) / (q11EdgeS003G007082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G007082P04LogDown = N3.frac (-353759179571) (1845264075981) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G007082P04LogY = N3.frac (-353759179571) (1845264075981) := rfl
  have hInt23 : (1845264075981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1845264075981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-353759179571 : Int) * 1845264075981 = (-353759179571 : Int) * 1845264075981 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G007082P04LogDown = q11EdgeS003G007082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G007082P04LogH0 : Rat := ((2832127217527792687988121941664238141088582744939298440645539132743823424270912395077544429279829847656602417097720259695764 : Rat) / 2797083612885876044591800181553764962433882954408491301658180100984980526955421106670799886668222109925455031409888920219895)
def q11EdgeS003G007082P04LogH1 : Rat := ((280022762656324272050851737929521873517657872697561687353296773602406831841719516903582338165799509 : Rat) / 821463734307201001896697269555042190760771276718519177399773739640044273301761515581762510127089695)
def q11EdgeS003G007082P04LogH2 : Rat := ((49554439082309378312982994321276375990169127559586805442994693201489063584 : Rat) / 241252232744557707778271212567567039796784859991378305502698869426260511495)
def q11EdgeS003G007082P04LogH3 : Rat := ((14587729589550424337027432215403240703883092120239 : Rat) / 99193296457145433903128581061744013330073030951413)
def q11EdgeS003G007082P04LogH4 : Rat := ((476312402782010794641140 : Rat) / 4161666067907350128026219)
def q11EdgeS003G007082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G007082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G007082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G007082P04LogP1 : Rat := ((125145557130747023744041 : Rat) / 3404999510106013741112361)
def q11EdgeS003G007082P04LogP2 : Rat := ((15661410469565067242175256969598821033483009681 : Rat) / 11594021663822193573092951033190858700917626994321)
def q11EdgeS003G007082P04LogP3 : Rat := ((1959955938667034694293872578973473613748914621920100554444661669060921 : Rat) / 39477638085473079454626198420147333784928431634952813627714360451569901881)
def q11EdgeS003G007082P04LogP4 : Rat := ((245279777896202300005904356661059931436632097004360130726565885813521093579484139297939721761 : Rat) / 134421338341178345764914098654461449397217118008484956301781157395643608358470066186106592566251041)
def q11EdgeS003G007082P04LogP5 : Rat := ((30695674457726125963447868960268137884876023478064132263979389676941927996654290764906268509101253018077436021776201 : Rat) / 457704591199506989115021847890616084761908119812298576634974925615724086229068908364312708727527254351438096048890914217801)
def q11EdgeS003G007082P04LogP6 : Rat := ((3841427281516177064311515839740587155174492013375335487733404238876818003235773258278602551609578514960493965540642143632512028078009368241 : Rat) / 1558483908807594586215588284550339852407985754417118433395297818752105525580179437158778226679274417337063139020394670073306618904798604815967338161)
theorem q11EdgeS003G007082P04LogH6_exact : hsum (q11EdgeS003G007082P04LogY ^ 2) 6 0 = q11EdgeS003G007082P04LogH6 := by
  have hBridge1 : q11EdgeS003G007082P04LogY = N3.frac (-353759179571) (1845264075981) := rfl
  have hInt2 : (1845264075981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1845264075981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3404999510106013741112361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-353759179571 : Int) * (-353759179571 : Int) * (3404999510106013741112361 : Int) = (125145557130747023744041 : Int) * 1845264075981 * 1845264075981 := rfl
  have hBridge6 : (q11EdgeS003G007082P04LogY * q11EdgeS003G007082P04LogY) = N3.frac (125145557130747023744041) (3404999510106013741112361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082P04LogY ^ 2) = (q11EdgeS003G007082P04LogY * q11EdgeS003G007082P04LogY) := pow_two q11EdgeS003G007082P04LogY
  have hBridge8 : (q11EdgeS003G007082P04LogY ^ 2) = N3.frac (125145557130747023744041) (3404999510106013741112361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G007082P04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G007082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G007082P04LogH5_exact : hsum (q11EdgeS003G007082P04LogY ^ 2) 5 1 = q11EdgeS003G007082P04LogH5 := by
  have hBridge1 : q11EdgeS003G007082P04LogY = N3.frac (-353759179571) (1845264075981) := rfl
  have hInt2 : (1845264075981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1845264075981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3404999510106013741112361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-353759179571 : Int) * (-353759179571 : Int) * (3404999510106013741112361 : Int) = (125145557130747023744041 : Int) * 1845264075981 * 1845264075981 := rfl
  have hBridge6 : (q11EdgeS003G007082P04LogY * q11EdgeS003G007082P04LogY) = N3.frac (125145557130747023744041) (3404999510106013741112361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082P04LogY ^ 2) = (q11EdgeS003G007082P04LogY * q11EdgeS003G007082P04LogY) := pow_two q11EdgeS003G007082P04LogY
  have hBridge8 : (q11EdgeS003G007082P04LogY ^ 2) = N3.frac (125145557130747023744041) (3404999510106013741112361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G007082P04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G007082P04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3404999510106013741112361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (125145557130747023744041 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3404999510106013741112361 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G007082P04LogY ^ 2) * q11EdgeS003G007082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G007082P04LogY ^ 2) * q11EdgeS003G007082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G007082P04LogY ^ 2) * q11EdgeS003G007082P04LogH6)) = q11EdgeS003G007082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G007082P04LogY ^ 2) 5 0 q11EdgeS003G007082P04LogH6 q11EdgeS003G007082P04LogH5 q11EdgeS003G007082P04LogH6_exact hBridge32
theorem q11EdgeS003G007082P04LogH4_exact : hsum (q11EdgeS003G007082P04LogY ^ 2) 4 2 = q11EdgeS003G007082P04LogH4 := by
  have hBridge1 : q11EdgeS003G007082P04LogY = N3.frac (-353759179571) (1845264075981) := rfl
  have hInt2 : (1845264075981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1845264075981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3404999510106013741112361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-353759179571 : Int) * (-353759179571 : Int) * (3404999510106013741112361 : Int) = (125145557130747023744041 : Int) * 1845264075981 * 1845264075981 := rfl
  have hBridge6 : (q11EdgeS003G007082P04LogY * q11EdgeS003G007082P04LogY) = N3.frac (125145557130747023744041) (3404999510106013741112361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082P04LogY ^ 2) = (q11EdgeS003G007082P04LogY * q11EdgeS003G007082P04LogY) := pow_two q11EdgeS003G007082P04LogY
  have hBridge8 : (q11EdgeS003G007082P04LogY ^ 2) = N3.frac (125145557130747023744041) (3404999510106013741112361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G007082P04LogH4 = N3.frac (476312402782010794641140) (4161666067907350128026219) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G007082P04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3404999510106013741112361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (37454994611166151152235971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (125145557130747023744041 : Int) * (1 : Int) * (37454994611166151152235971 : Int) = (125145557130747023744041 : Int) * 3404999510106013741112361 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G007082P04LogY ^ 2) * q11EdgeS003G007082P04LogH5) = N3.frac (125145557130747023744041) (37454994611166151152235971) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (37454994611166151152235971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4161666067907350128026219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 37454994611166151152235971 + (125145557130747023744041 : Int) * 9) * (4161666067907350128026219 : Int) = (476312402782010794641140 : Int) * 9 * 37454994611166151152235971 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G007082P04LogY ^ 2) * q11EdgeS003G007082P04LogH5)) = N3.frac (476312402782010794641140) (4161666067907350128026219) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4161666067907350128026219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4161666067907350128026219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (476312402782010794641140 : Int) * 4161666067907350128026219 = (476312402782010794641140 : Int) * 4161666067907350128026219 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G007082P04LogY ^ 2) * q11EdgeS003G007082P04LogH5)) = q11EdgeS003G007082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G007082P04LogY ^ 2) 4 1 q11EdgeS003G007082P04LogH5 q11EdgeS003G007082P04LogH4 q11EdgeS003G007082P04LogH5_exact hBridge32
theorem q11EdgeS003G007082P04LogH3_exact : hsum (q11EdgeS003G007082P04LogY ^ 2) 3 3 = q11EdgeS003G007082P04LogH3 := by
  have hBridge1 : q11EdgeS003G007082P04LogY = N3.frac (-353759179571) (1845264075981) := rfl
  have hInt2 : (1845264075981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1845264075981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3404999510106013741112361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-353759179571 : Int) * (-353759179571 : Int) * (3404999510106013741112361 : Int) = (125145557130747023744041 : Int) * 1845264075981 * 1845264075981 := rfl
  have hBridge6 : (q11EdgeS003G007082P04LogY * q11EdgeS003G007082P04LogY) = N3.frac (125145557130747023744041) (3404999510106013741112361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082P04LogY ^ 2) = (q11EdgeS003G007082P04LogY * q11EdgeS003G007082P04LogY) := pow_two q11EdgeS003G007082P04LogY
  have hBridge8 : (q11EdgeS003G007082P04LogY ^ 2) = N3.frac (125145557130747023744041) (3404999510106013741112361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G007082P04LogH3 = N3.frac (14587729589550424337027432215403240703883092120239) (99193296457145433903128581061744013330073030951413) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G007082P04LogH4 = N3.frac (476312402782010794641140) (4161666067907350128026219) := rfl
  have hInt19 : (3404999510106013741112361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4161666067907350128026219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14170470922449347700446940151677716190010432993059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (125145557130747023744041 : Int) * (476312402782010794641140 : Int) * (14170470922449347700446940151677716190010432993059 : Int) = (59608381014439519511498866246503501981808446740 : Int) * 3404999510106013741112361 * 4161666067907350128026219 := rfl
  have hBridge23 : ((q11EdgeS003G007082P04LogY ^ 2) * q11EdgeS003G007082P04LogH4) = N3.frac (59608381014439519511498866246503501981808446740) (14170470922449347700446940151677716190010432993059) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14170470922449347700446940151677716190010432993059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (99193296457145433903128581061744013330073030951413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 14170470922449347700446940151677716190010432993059 + (59608381014439519511498866246503501981808446740 : Int) * 7) * (99193296457145433903128581061744013330073030951413 : Int) = (14587729589550424337027432215403240703883092120239 : Int) * 7 * 14170470922449347700446940151677716190010432993059 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G007082P04LogY ^ 2) * q11EdgeS003G007082P04LogH4)) = N3.frac (14587729589550424337027432215403240703883092120239) (99193296457145433903128581061744013330073030951413) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (99193296457145433903128581061744013330073030951413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (99193296457145433903128581061744013330073030951413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (14587729589550424337027432215403240703883092120239 : Int) * 99193296457145433903128581061744013330073030951413 = (14587729589550424337027432215403240703883092120239 : Int) * 99193296457145433903128581061744013330073030951413 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G007082P04LogY ^ 2) * q11EdgeS003G007082P04LogH4)) = q11EdgeS003G007082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G007082P04LogY ^ 2) 3 2 q11EdgeS003G007082P04LogH4 q11EdgeS003G007082P04LogH3 q11EdgeS003G007082P04LogH4_exact hBridge32
theorem q11EdgeS003G007082P04LogH2_exact : hsum (q11EdgeS003G007082P04LogY ^ 2) 2 4 = q11EdgeS003G007082P04LogH2 := by
  have hBridge1 : q11EdgeS003G007082P04LogY = N3.frac (-353759179571) (1845264075981) := rfl
  have hInt2 : (1845264075981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1845264075981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3404999510106013741112361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-353759179571 : Int) * (-353759179571 : Int) * (3404999510106013741112361 : Int) = (125145557130747023744041 : Int) * 1845264075981 * 1845264075981 := rfl
  have hBridge6 : (q11EdgeS003G007082P04LogY * q11EdgeS003G007082P04LogY) = N3.frac (125145557130747023744041) (3404999510106013741112361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082P04LogY ^ 2) = (q11EdgeS003G007082P04LogY * q11EdgeS003G007082P04LogY) := pow_two q11EdgeS003G007082P04LogY
  have hBridge8 : (q11EdgeS003G007082P04LogY ^ 2) = N3.frac (125145557130747023744041) (3404999510106013741112361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G007082P04LogH2 = N3.frac (49554439082309378312982994321276375990169127559586805442994693201489063584) (241252232744557707778271212567567039796784859991378305502698869426260511495) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G007082P04LogH3 = N3.frac (14587729589550424337027432215403240703883092120239) (99193296457145433903128581061744013330073030951413) := rfl
  have hInt19 : (3404999510106013741112361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (99193296457145433903128581061744013330073030951413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (48250446548911541555654242513513407959356971998275661100539773885252102299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (125145557130747023744041 : Int) * (14587729589550424337027432215403240703883092120239 : Int) * (48250446548911541555654242513513407959356971998275661100539773885252102299 : Int) = (260798506679567351465750361552593606162431112262228868490983863247392257 : Int) * 3404999510106013741112361 * 99193296457145433903128581061744013330073030951413 := rfl
  have hBridge23 : ((q11EdgeS003G007082P04LogY ^ 2) * q11EdgeS003G007082P04LogH3) = N3.frac (260798506679567351465750361552593606162431112262228868490983863247392257) (48250446548911541555654242513513407959356971998275661100539773885252102299) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (48250446548911541555654242513513407959356971998275661100539773885252102299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (241252232744557707778271212567567039796784859991378305502698869426260511495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 48250446548911541555654242513513407959356971998275661100539773885252102299 + (260798506679567351465750361552593606162431112262228868490983863247392257 : Int) * 5) * (241252232744557707778271212567567039796784859991378305502698869426260511495 : Int) = (49554439082309378312982994321276375990169127559586805442994693201489063584 : Int) * 5 * 48250446548911541555654242513513407959356971998275661100539773885252102299 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G007082P04LogY ^ 2) * q11EdgeS003G007082P04LogH3)) = N3.frac (49554439082309378312982994321276375990169127559586805442994693201489063584) (241252232744557707778271212567567039796784859991378305502698869426260511495) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (241252232744557707778271212567567039796784859991378305502698869426260511495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (241252232744557707778271212567567039796784859991378305502698869426260511495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (49554439082309378312982994321276375990169127559586805442994693201489063584 : Int) * 241252232744557707778271212567567039796784859991378305502698869426260511495 = (49554439082309378312982994321276375990169127559586805442994693201489063584 : Int) * 241252232744557707778271212567567039796784859991378305502698869426260511495 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G007082P04LogY ^ 2) * q11EdgeS003G007082P04LogH3)) = q11EdgeS003G007082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G007082P04LogY ^ 2) 2 3 q11EdgeS003G007082P04LogH3 q11EdgeS003G007082P04LogH2 q11EdgeS003G007082P04LogH3_exact hBridge32
theorem q11EdgeS003G007082P04LogH1_exact : hsum (q11EdgeS003G007082P04LogY ^ 2) 1 5 = q11EdgeS003G007082P04LogH1 := by
  have hBridge1 : q11EdgeS003G007082P04LogY = N3.frac (-353759179571) (1845264075981) := rfl
  have hInt2 : (1845264075981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1845264075981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3404999510106013741112361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-353759179571 : Int) * (-353759179571 : Int) * (3404999510106013741112361 : Int) = (125145557130747023744041 : Int) * 1845264075981 * 1845264075981 := rfl
  have hBridge6 : (q11EdgeS003G007082P04LogY * q11EdgeS003G007082P04LogY) = N3.frac (125145557130747023744041) (3404999510106013741112361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082P04LogY ^ 2) = (q11EdgeS003G007082P04LogY * q11EdgeS003G007082P04LogY) := pow_two q11EdgeS003G007082P04LogY
  have hBridge8 : (q11EdgeS003G007082P04LogY ^ 2) = N3.frac (125145557130747023744041) (3404999510106013741112361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G007082P04LogH1 = N3.frac (280022762656324272050851737929521873517657872697561687353296773602406831841719516903582338165799509) (821463734307201001896697269555042190760771276718519177399773739640044273301761515581762510127089695) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G007082P04LogH2 = N3.frac (49554439082309378312982994321276375990169127559586805442994693201489063584) (241252232744557707778271212567567039796784859991378305502698869426260511495) := rfl
  have hInt19 : (3404999510106013741112361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (241252232744557707778271212567567039796784859991378305502698869426260511495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (821463734307201001896697269555042190760771276718519177399773739640044273301761515581762510127089695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (125145557130747023744041 : Int) * (49554439082309378312982994321276375990169127559586805442994693201489063584 : Int) * (821463734307201001896697269555042190760771276718519177399773739640044273301761515581762510127089695 : Int) = (6201517887257271418619314744507809930734113791388628220038860389058740741132345042994834790102944 : Int) * 3404999510106013741112361 * 241252232744557707778271212567567039796784859991378305502698869426260511495 := rfl
  have hBridge23 : ((q11EdgeS003G007082P04LogY ^ 2) * q11EdgeS003G007082P04LogH2) = N3.frac (6201517887257271418619314744507809930734113791388628220038860389058740741132345042994834790102944) (821463734307201001896697269555042190760771276718519177399773739640044273301761515581762510127089695) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (821463734307201001896697269555042190760771276718519177399773739640044273301761515581762510127089695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (821463734307201001896697269555042190760771276718519177399773739640044273301761515581762510127089695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 821463734307201001896697269555042190760771276718519177399773739640044273301761515581762510127089695 + (6201517887257271418619314744507809930734113791388628220038860389058740741132345042994834790102944 : Int) * 3) * (821463734307201001896697269555042190760771276718519177399773739640044273301761515581762510127089695 : Int) = (280022762656324272050851737929521873517657872697561687353296773602406831841719516903582338165799509 : Int) * 3 * 821463734307201001896697269555042190760771276718519177399773739640044273301761515581762510127089695 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G007082P04LogY ^ 2) * q11EdgeS003G007082P04LogH2)) = N3.frac (280022762656324272050851737929521873517657872697561687353296773602406831841719516903582338165799509) (821463734307201001896697269555042190760771276718519177399773739640044273301761515581762510127089695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (821463734307201001896697269555042190760771276718519177399773739640044273301761515581762510127089695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (821463734307201001896697269555042190760771276718519177399773739640044273301761515581762510127089695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (280022762656324272050851737929521873517657872697561687353296773602406831841719516903582338165799509 : Int) * 821463734307201001896697269555042190760771276718519177399773739640044273301761515581762510127089695 = (280022762656324272050851737929521873517657872697561687353296773602406831841719516903582338165799509 : Int) * 821463734307201001896697269555042190760771276718519177399773739640044273301761515581762510127089695 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G007082P04LogY ^ 2) * q11EdgeS003G007082P04LogH2)) = q11EdgeS003G007082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G007082P04LogY ^ 2) 1 4 q11EdgeS003G007082P04LogH2 q11EdgeS003G007082P04LogH1 q11EdgeS003G007082P04LogH2_exact hBridge32
theorem q11EdgeS003G007082P04LogH0_exact : hsum (q11EdgeS003G007082P04LogY ^ 2) 0 6 = q11EdgeS003G007082P04LogH0 := by
  have hBridge1 : q11EdgeS003G007082P04LogY = N3.frac (-353759179571) (1845264075981) := rfl
  have hInt2 : (1845264075981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1845264075981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3404999510106013741112361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-353759179571 : Int) * (-353759179571 : Int) * (3404999510106013741112361 : Int) = (125145557130747023744041 : Int) * 1845264075981 * 1845264075981 := rfl
  have hBridge6 : (q11EdgeS003G007082P04LogY * q11EdgeS003G007082P04LogY) = N3.frac (125145557130747023744041) (3404999510106013741112361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082P04LogY ^ 2) = (q11EdgeS003G007082P04LogY * q11EdgeS003G007082P04LogY) := pow_two q11EdgeS003G007082P04LogY
  have hBridge8 : (q11EdgeS003G007082P04LogY ^ 2) = N3.frac (125145557130747023744041) (3404999510106013741112361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G007082P04LogH0 = N3.frac (2832127217527792687988121941664238141088582744939298440645539132743823424270912395077544429279829847656602417097720259695764) (2797083612885876044591800181553764962433882954408491301658180100984980526955421106670799886668222109925455031409888920219895) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G007082P04LogH1 = N3.frac (280022762656324272050851737929521873517657872697561687353296773602406831841719516903582338165799509) (821463734307201001896697269555042190760771276718519177399773739640044273301761515581762510127089695) := rfl
  have hInt19 : (3404999510106013741112361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (821463734307201001896697269555042190760771276718519177399773739640044273301761515581762510127089695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2797083612885876044591800181553764962433882954408491301658180100984980526955421106670799886668222109925455031409888920219895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (125145557130747023744041 : Int) * (280022762656324272050851737929521873517657872697561687353296773602406831841719516903582338165799509 : Int) * (2797083612885876044591800181553764962433882954408491301658180100984980526955421106670799886668222109925455031409888920219895 : Int) = (35043604641916643396321760110473178654699790530807138987359031758842897315491288406744542611607737731147385687831339475869 : Int) * 3404999510106013741112361 * 821463734307201001896697269555042190760771276718519177399773739640044273301761515581762510127089695 := rfl
  have hBridge23 : ((q11EdgeS003G007082P04LogY ^ 2) * q11EdgeS003G007082P04LogH1) = N3.frac (35043604641916643396321760110473178654699790530807138987359031758842897315491288406744542611607737731147385687831339475869) (2797083612885876044591800181553764962433882954408491301658180100984980526955421106670799886668222109925455031409888920219895) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2797083612885876044591800181553764962433882954408491301658180100984980526955421106670799886668222109925455031409888920219895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2797083612885876044591800181553764962433882954408491301658180100984980526955421106670799886668222109925455031409888920219895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2797083612885876044591800181553764962433882954408491301658180100984980526955421106670799886668222109925455031409888920219895 + (35043604641916643396321760110473178654699790530807138987359031758842897315491288406744542611607737731147385687831339475869 : Int) * 1) * (2797083612885876044591800181553764962433882954408491301658180100984980526955421106670799886668222109925455031409888920219895 : Int) = (2832127217527792687988121941664238141088582744939298440645539132743823424270912395077544429279829847656602417097720259695764 : Int) * 1 * 2797083612885876044591800181553764962433882954408491301658180100984980526955421106670799886668222109925455031409888920219895 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G007082P04LogY ^ 2) * q11EdgeS003G007082P04LogH1)) = N3.frac (2832127217527792687988121941664238141088582744939298440645539132743823424270912395077544429279829847656602417097720259695764) (2797083612885876044591800181553764962433882954408491301658180100984980526955421106670799886668222109925455031409888920219895) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2797083612885876044591800181553764962433882954408491301658180100984980526955421106670799886668222109925455031409888920219895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2797083612885876044591800181553764962433882954408491301658180100984980526955421106670799886668222109925455031409888920219895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2832127217527792687988121941664238141088582744939298440645539132743823424270912395077544429279829847656602417097720259695764 : Int) * 2797083612885876044591800181553764962433882954408491301658180100984980526955421106670799886668222109925455031409888920219895 = (2832127217527792687988121941664238141088582744939298440645539132743823424270912395077544429279829847656602417097720259695764 : Int) * 2797083612885876044591800181553764962433882954408491301658180100984980526955421106670799886668222109925455031409888920219895 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G007082P04LogY ^ 2) * q11EdgeS003G007082P04LogH1)) = q11EdgeS003G007082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G007082P04LogY ^ 2) 0 5 q11EdgeS003G007082P04LogH1 q11EdgeS003G007082P04LogH0 q11EdgeS003G007082P04LogH1_exact hBridge32
theorem q11EdgeS003G007082P04LogP0_exact : (q11EdgeS003G007082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G007082P04LogP0 := by
  have hBridge1 : q11EdgeS003G007082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G007082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G007082P04LogP1_exact : (q11EdgeS003G007082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G007082P04LogP1 := by
  have hBridge1 : q11EdgeS003G007082P04LogP1 = N3.frac (125145557130747023744041) (3404999510106013741112361) := rfl
  have hBridge2 : q11EdgeS003G007082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G007082P04LogY = N3.frac (-353759179571) (1845264075981) := rfl
  have hInt4 : (1845264075981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1845264075981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3404999510106013741112361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-353759179571 : Int) * (-353759179571 : Int) * (3404999510106013741112361 : Int) = (125145557130747023744041 : Int) * 1845264075981 * 1845264075981 := rfl
  have hBridge8 : (q11EdgeS003G007082P04LogY * q11EdgeS003G007082P04LogY) = N3.frac (125145557130747023744041) (3404999510106013741112361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G007082P04LogY ^ 2) = (q11EdgeS003G007082P04LogY * q11EdgeS003G007082P04LogY) := pow_two q11EdgeS003G007082P04LogY
  have hBridge10 : (q11EdgeS003G007082P04LogY ^ 2) = N3.frac (125145557130747023744041) (3404999510106013741112361) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3404999510106013741112361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3404999510106013741112361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (125145557130747023744041 : Int) * (3404999510106013741112361 : Int) = (125145557130747023744041 : Int) * 1 * 3404999510106013741112361 := rfl
  have hBridge15 : (q11EdgeS003G007082P04LogP0 * (q11EdgeS003G007082P04LogY ^ 2)) = N3.frac (125145557130747023744041) (3404999510106013741112361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3404999510106013741112361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3404999510106013741112361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (125145557130747023744041 : Int) * 3404999510106013741112361 = (125145557130747023744041 : Int) * 3404999510106013741112361 := rfl
  have hBridge19 : (q11EdgeS003G007082P04LogP0 * (q11EdgeS003G007082P04LogY ^ 2)) = q11EdgeS003G007082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G007082P04LogY ^ 2) 0 q11EdgeS003G007082P04LogP0 q11EdgeS003G007082P04LogP1 q11EdgeS003G007082P04LogP0_exact hBridge19
theorem q11EdgeS003G007082P04LogP2_exact : (q11EdgeS003G007082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G007082P04LogP2 := by
  have hBridge1 : q11EdgeS003G007082P04LogP2 = N3.frac (15661410469565067242175256969598821033483009681) (11594021663822193573092951033190858700917626994321) := rfl
  have hBridge2 : q11EdgeS003G007082P04LogP1 = N3.frac (125145557130747023744041) (3404999510106013741112361) := rfl
  have hBridge3 : q11EdgeS003G007082P04LogY = N3.frac (-353759179571) (1845264075981) := rfl
  have hInt4 : (1845264075981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1845264075981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3404999510106013741112361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-353759179571 : Int) * (-353759179571 : Int) * (3404999510106013741112361 : Int) = (125145557130747023744041 : Int) * 1845264075981 * 1845264075981 := rfl
  have hBridge8 : (q11EdgeS003G007082P04LogY * q11EdgeS003G007082P04LogY) = N3.frac (125145557130747023744041) (3404999510106013741112361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G007082P04LogY ^ 2) = (q11EdgeS003G007082P04LogY * q11EdgeS003G007082P04LogY) := pow_two q11EdgeS003G007082P04LogY
  have hBridge10 : (q11EdgeS003G007082P04LogY ^ 2) = N3.frac (125145557130747023744041) (3404999510106013741112361) := hBridge9.trans hBridge8
  have hInt11 : (3404999510106013741112361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3404999510106013741112361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11594021663822193573092951033190858700917626994321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (125145557130747023744041 : Int) * (125145557130747023744041 : Int) * (11594021663822193573092951033190858700917626994321 : Int) = (15661410469565067242175256969598821033483009681 : Int) * 3404999510106013741112361 * 3404999510106013741112361 := rfl
  have hBridge15 : (q11EdgeS003G007082P04LogP1 * (q11EdgeS003G007082P04LogY ^ 2)) = N3.frac (15661410469565067242175256969598821033483009681) (11594021663822193573092951033190858700917626994321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11594021663822193573092951033190858700917626994321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11594021663822193573092951033190858700917626994321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (15661410469565067242175256969598821033483009681 : Int) * 11594021663822193573092951033190858700917626994321 = (15661410469565067242175256969598821033483009681 : Int) * 11594021663822193573092951033190858700917626994321 := rfl
  have hBridge19 : (q11EdgeS003G007082P04LogP1 * (q11EdgeS003G007082P04LogY ^ 2)) = q11EdgeS003G007082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G007082P04LogY ^ 2) 1 q11EdgeS003G007082P04LogP1 q11EdgeS003G007082P04LogP2 q11EdgeS003G007082P04LogP1_exact hBridge19
theorem q11EdgeS003G007082P04LogP3_exact : (q11EdgeS003G007082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G007082P04LogP3 := by
  have hBridge1 : q11EdgeS003G007082P04LogP3 = N3.frac (1959955938667034694293872578973473613748914621920100554444661669060921) (39477638085473079454626198420147333784928431634952813627714360451569901881) := rfl
  have hBridge2 : q11EdgeS003G007082P04LogP2 = N3.frac (15661410469565067242175256969598821033483009681) (11594021663822193573092951033190858700917626994321) := rfl
  have hBridge3 : q11EdgeS003G007082P04LogY = N3.frac (-353759179571) (1845264075981) := rfl
  have hInt4 : (1845264075981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1845264075981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3404999510106013741112361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-353759179571 : Int) * (-353759179571 : Int) * (3404999510106013741112361 : Int) = (125145557130747023744041 : Int) * 1845264075981 * 1845264075981 := rfl
  have hBridge8 : (q11EdgeS003G007082P04LogY * q11EdgeS003G007082P04LogY) = N3.frac (125145557130747023744041) (3404999510106013741112361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G007082P04LogY ^ 2) = (q11EdgeS003G007082P04LogY * q11EdgeS003G007082P04LogY) := pow_two q11EdgeS003G007082P04LogY
  have hBridge10 : (q11EdgeS003G007082P04LogY ^ 2) = N3.frac (125145557130747023744041) (3404999510106013741112361) := hBridge9.trans hBridge8
  have hInt11 : (11594021663822193573092951033190858700917626994321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3404999510106013741112361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (39477638085473079454626198420147333784928431634952813627714360451569901881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (15661410469565067242175256969598821033483009681 : Int) * (125145557130747023744041 : Int) * (39477638085473079454626198420147333784928431634952813627714360451569901881 : Int) = (1959955938667034694293872578973473613748914621920100554444661669060921 : Int) * 11594021663822193573092951033190858700917626994321 * 3404999510106013741112361 := rfl
  have hBridge15 : (q11EdgeS003G007082P04LogP2 * (q11EdgeS003G007082P04LogY ^ 2)) = N3.frac (1959955938667034694293872578973473613748914621920100554444661669060921) (39477638085473079454626198420147333784928431634952813627714360451569901881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (39477638085473079454626198420147333784928431634952813627714360451569901881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (39477638085473079454626198420147333784928431634952813627714360451569901881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1959955938667034694293872578973473613748914621920100554444661669060921 : Int) * 39477638085473079454626198420147333784928431634952813627714360451569901881 = (1959955938667034694293872578973473613748914621920100554444661669060921 : Int) * 39477638085473079454626198420147333784928431634952813627714360451569901881 := rfl
  have hBridge19 : (q11EdgeS003G007082P04LogP2 * (q11EdgeS003G007082P04LogY ^ 2)) = q11EdgeS003G007082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G007082P04LogY ^ 2) 2 q11EdgeS003G007082P04LogP2 q11EdgeS003G007082P04LogP3 q11EdgeS003G007082P04LogP2_exact hBridge19
theorem q11EdgeS003G007082P04LogP4_exact : (q11EdgeS003G007082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G007082P04LogP4 := by
  have hBridge1 : q11EdgeS003G007082P04LogP4 = N3.frac (245279777896202300005904356661059931436632097004360130726565885813521093579484139297939721761) (134421338341178345764914098654461449397217118008484956301781157395643608358470066186106592566251041) := rfl
  have hBridge2 : q11EdgeS003G007082P04LogP3 = N3.frac (1959955938667034694293872578973473613748914621920100554444661669060921) (39477638085473079454626198420147333784928431634952813627714360451569901881) := rfl
  have hBridge3 : q11EdgeS003G007082P04LogY = N3.frac (-353759179571) (1845264075981) := rfl
  have hInt4 : (1845264075981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1845264075981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3404999510106013741112361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-353759179571 : Int) * (-353759179571 : Int) * (3404999510106013741112361 : Int) = (125145557130747023744041 : Int) * 1845264075981 * 1845264075981 := rfl
  have hBridge8 : (q11EdgeS003G007082P04LogY * q11EdgeS003G007082P04LogY) = N3.frac (125145557130747023744041) (3404999510106013741112361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G007082P04LogY ^ 2) = (q11EdgeS003G007082P04LogY * q11EdgeS003G007082P04LogY) := pow_two q11EdgeS003G007082P04LogY
  have hBridge10 : (q11EdgeS003G007082P04LogY ^ 2) = N3.frac (125145557130747023744041) (3404999510106013741112361) := hBridge9.trans hBridge8
  have hInt11 : (39477638085473079454626198420147333784928431634952813627714360451569901881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3404999510106013741112361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (134421338341178345764914098654461449397217118008484956301781157395643608358470066186106592566251041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1959955938667034694293872578973473613748914621920100554444661669060921 : Int) * (125145557130747023744041 : Int) * (134421338341178345764914098654461449397217118008484956301781157395643608358470066186106592566251041 : Int) = (245279777896202300005904356661059931436632097004360130726565885813521093579484139297939721761 : Int) * 39477638085473079454626198420147333784928431634952813627714360451569901881 * 3404999510106013741112361 := rfl
  have hBridge15 : (q11EdgeS003G007082P04LogP3 * (q11EdgeS003G007082P04LogY ^ 2)) = N3.frac (245279777896202300005904356661059931436632097004360130726565885813521093579484139297939721761) (134421338341178345764914098654461449397217118008484956301781157395643608358470066186106592566251041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (134421338341178345764914098654461449397217118008484956301781157395643608358470066186106592566251041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (134421338341178345764914098654461449397217118008484956301781157395643608358470066186106592566251041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (245279777896202300005904356661059931436632097004360130726565885813521093579484139297939721761 : Int) * 134421338341178345764914098654461449397217118008484956301781157395643608358470066186106592566251041 = (245279777896202300005904356661059931436632097004360130726565885813521093579484139297939721761 : Int) * 134421338341178345764914098654461449397217118008484956301781157395643608358470066186106592566251041 := rfl
  have hBridge19 : (q11EdgeS003G007082P04LogP3 * (q11EdgeS003G007082P04LogY ^ 2)) = q11EdgeS003G007082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G007082P04LogY ^ 2) 3 q11EdgeS003G007082P04LogP3 q11EdgeS003G007082P04LogP4 q11EdgeS003G007082P04LogP3_exact hBridge19
theorem q11EdgeS003G007082P04LogP5_exact : (q11EdgeS003G007082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G007082P04LogP5 := by
  have hBridge1 : q11EdgeS003G007082P04LogP5 = N3.frac (30695674457726125963447868960268137884876023478064132263979389676941927996654290764906268509101253018077436021776201) (457704591199506989115021847890616084761908119812298576634974925615724086229068908364312708727527254351438096048890914217801) := rfl
  have hBridge2 : q11EdgeS003G007082P04LogP4 = N3.frac (245279777896202300005904356661059931436632097004360130726565885813521093579484139297939721761) (134421338341178345764914098654461449397217118008484956301781157395643608358470066186106592566251041) := rfl
  have hBridge3 : q11EdgeS003G007082P04LogY = N3.frac (-353759179571) (1845264075981) := rfl
  have hInt4 : (1845264075981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1845264075981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3404999510106013741112361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-353759179571 : Int) * (-353759179571 : Int) * (3404999510106013741112361 : Int) = (125145557130747023744041 : Int) * 1845264075981 * 1845264075981 := rfl
  have hBridge8 : (q11EdgeS003G007082P04LogY * q11EdgeS003G007082P04LogY) = N3.frac (125145557130747023744041) (3404999510106013741112361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G007082P04LogY ^ 2) = (q11EdgeS003G007082P04LogY * q11EdgeS003G007082P04LogY) := pow_two q11EdgeS003G007082P04LogY
  have hBridge10 : (q11EdgeS003G007082P04LogY ^ 2) = N3.frac (125145557130747023744041) (3404999510106013741112361) := hBridge9.trans hBridge8
  have hInt11 : (134421338341178345764914098654461449397217118008484956301781157395643608358470066186106592566251041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3404999510106013741112361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (457704591199506989115021847890616084761908119812298576634974925615724086229068908364312708727527254351438096048890914217801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (245279777896202300005904356661059931436632097004360130726565885813521093579484139297939721761 : Int) * (125145557130747023744041 : Int) * (457704591199506989115021847890616084761908119812298576634974925615724086229068908364312708727527254351438096048890914217801 : Int) = (30695674457726125963447868960268137884876023478064132263979389676941927996654290764906268509101253018077436021776201 : Int) * 134421338341178345764914098654461449397217118008484956301781157395643608358470066186106592566251041 * 3404999510106013741112361 := rfl
  have hBridge15 : (q11EdgeS003G007082P04LogP4 * (q11EdgeS003G007082P04LogY ^ 2)) = N3.frac (30695674457726125963447868960268137884876023478064132263979389676941927996654290764906268509101253018077436021776201) (457704591199506989115021847890616084761908119812298576634974925615724086229068908364312708727527254351438096048890914217801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (457704591199506989115021847890616084761908119812298576634974925615724086229068908364312708727527254351438096048890914217801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (457704591199506989115021847890616084761908119812298576634974925615724086229068908364312708727527254351438096048890914217801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (30695674457726125963447868960268137884876023478064132263979389676941927996654290764906268509101253018077436021776201 : Int) * 457704591199506989115021847890616084761908119812298576634974925615724086229068908364312708727527254351438096048890914217801 = (30695674457726125963447868960268137884876023478064132263979389676941927996654290764906268509101253018077436021776201 : Int) * 457704591199506989115021847890616084761908119812298576634974925615724086229068908364312708727527254351438096048890914217801 := rfl
  have hBridge19 : (q11EdgeS003G007082P04LogP4 * (q11EdgeS003G007082P04LogY ^ 2)) = q11EdgeS003G007082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G007082P04LogY ^ 2) 4 q11EdgeS003G007082P04LogP4 q11EdgeS003G007082P04LogP5 q11EdgeS003G007082P04LogP4_exact hBridge19
theorem q11EdgeS003G007082P04LogP6_exact : (q11EdgeS003G007082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G007082P04LogP6 := by
  have hBridge1 : q11EdgeS003G007082P04LogP6 = N3.frac (3841427281516177064311515839740587155174492013375335487733404238876818003235773258278602551609578514960493965540642143632512028078009368241) (1558483908807594586215588284550339852407985754417118433395297818752105525580179437158778226679274417337063139020394670073306618904798604815967338161) := rfl
  have hBridge2 : q11EdgeS003G007082P04LogP5 = N3.frac (30695674457726125963447868960268137884876023478064132263979389676941927996654290764906268509101253018077436021776201) (457704591199506989115021847890616084761908119812298576634974925615724086229068908364312708727527254351438096048890914217801) := rfl
  have hBridge3 : q11EdgeS003G007082P04LogY = N3.frac (-353759179571) (1845264075981) := rfl
  have hInt4 : (1845264075981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1845264075981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3404999510106013741112361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-353759179571 : Int) * (-353759179571 : Int) * (3404999510106013741112361 : Int) = (125145557130747023744041 : Int) * 1845264075981 * 1845264075981 := rfl
  have hBridge8 : (q11EdgeS003G007082P04LogY * q11EdgeS003G007082P04LogY) = N3.frac (125145557130747023744041) (3404999510106013741112361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G007082P04LogY ^ 2) = (q11EdgeS003G007082P04LogY * q11EdgeS003G007082P04LogY) := pow_two q11EdgeS003G007082P04LogY
  have hBridge10 : (q11EdgeS003G007082P04LogY ^ 2) = N3.frac (125145557130747023744041) (3404999510106013741112361) := hBridge9.trans hBridge8
  have hInt11 : (457704591199506989115021847890616084761908119812298576634974925615724086229068908364312708727527254351438096048890914217801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3404999510106013741112361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1558483908807594586215588284550339852407985754417118433395297818752105525580179437158778226679274417337063139020394670073306618904798604815967338161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (30695674457726125963447868960268137884876023478064132263979389676941927996654290764906268509101253018077436021776201 : Int) * (125145557130747023744041 : Int) * (1558483908807594586215588284550339852407985754417118433395297818752105525580179437158778226679274417337063139020394670073306618904798604815967338161 : Int) = (3841427281516177064311515839740587155174492013375335487733404238876818003235773258278602551609578514960493965540642143632512028078009368241 : Int) * 457704591199506989115021847890616084761908119812298576634974925615724086229068908364312708727527254351438096048890914217801 * 3404999510106013741112361 := rfl
  have hBridge15 : (q11EdgeS003G007082P04LogP5 * (q11EdgeS003G007082P04LogY ^ 2)) = N3.frac (3841427281516177064311515839740587155174492013375335487733404238876818003235773258278602551609578514960493965540642143632512028078009368241) (1558483908807594586215588284550339852407985754417118433395297818752105525580179437158778226679274417337063139020394670073306618904798604815967338161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1558483908807594586215588284550339852407985754417118433395297818752105525580179437158778226679274417337063139020394670073306618904798604815967338161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1558483908807594586215588284550339852407985754417118433395297818752105525580179437158778226679274417337063139020394670073306618904798604815967338161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3841427281516177064311515839740587155174492013375335487733404238876818003235773258278602551609578514960493965540642143632512028078009368241 : Int) * 1558483908807594586215588284550339852407985754417118433395297818752105525580179437158778226679274417337063139020394670073306618904798604815967338161 = (3841427281516177064311515839740587155174492013375335487733404238876818003235773258278602551609578514960493965540642143632512028078009368241 : Int) * 1558483908807594586215588284550339852407985754417118433395297818752105525580179437158778226679274417337063139020394670073306618904798604815967338161 := rfl
  have hBridge19 : (q11EdgeS003G007082P04LogP5 * (q11EdgeS003G007082P04LogY ^ 2)) = q11EdgeS003G007082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G007082P04LogY ^ 2) 5 q11EdgeS003G007082P04LogP5 q11EdgeS003G007082P04LogP6 q11EdgeS003G007082P04LogP5_exact hBridge19
def q11EdgeS003G007082P04LogPositive : QI := ⟨((548692960543 : Rat) / 549755813888), ((548692961623 : Rat) / 549755813888)⟩
theorem q11EdgeS003G007082P04LogPositive_exact : logPos q11EdgeS003G007082P04LogArgument q11EdgeS003G007082P04LogK = q11EdgeS003G007082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G007082P04LogArgument q11EdgeS003G007082P04LogK q11EdgeS003G007082P04LogDown q11EdgeS003G007082P04LogUp q11EdgeS003G007082P04LogY q11EdgeS003G007082P04LogH0 q11EdgeS003G007082P04LogP6 q11EdgeS003G007082P04LogPositive
    q11EdgeS003G007082P04LogDown_exact q11EdgeS003G007082P04LogUp_exact q11EdgeS003G007082P04LogY_exact q11EdgeS003G007082P04LogH0_exact q11EdgeS003G007082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G007082P04LogDown = N3.frac (745752448205) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G007082P04LogUp = N3.frac (372876224103) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G007082P04LogY = N3.frac (-353759179571) (1845264075981) := rfl
  have hBridge7 : q11EdgeS003G007082P04LogH0 = N3.frac (2832127217527792687988121941664238141088582744939298440645539132743823424270912395077544429279829847656602417097720259695764) (2797083612885876044591800181553764962433882954408491301658180100984980526955421106670799886668222109925455031409888920219895) := rfl
  have hBridge8 : q11EdgeS003G007082P04LogP6 = N3.frac (3841427281516177064311515839740587155174492013375335487733404238876818003235773258278602551609578514960493965540642143632512028078009368241) (1558483908807594586215588284550339852407985754417118433395297818752105525580179437158778226679274417337063139020394670073306618904798604815967338161) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (745752448205 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 745752448204 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G007082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1845264075981 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1845264075980 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-353759179571 : Int) * 1 < (0 : Int) * 1845264075981 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 353759179570 rfl
  have hBridge16 : q11EdgeS003G007082P04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G007082P04LogY) = N3.frac (353759179571) (1845264075981) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-353759179571) (1845264075981))
  have hInt18 : (1845264075981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2797083612885876044591800181553764962433882954408491301658180100984980526955421106670799886668222109925455031409888920219895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5161357908373453164229391314344196144277212206672491052174557637154131360031673591579637988026996392387668987325536010035414374507841995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-353759179571 : Int) * (2832127217527792687988121941664238141088582744939298440645539132743823424270912395077544429279829847656602417097720259695764 : Int) * (5161357908373453164229391314344196144277212206672491052174557637154131360031673591579637988026996392387668987325536010035414374507841995 : Int) = (-1001891000913330992193250804676244407142263176684873368559085563220429836687769817722246736227334037285477588013825062004438530704037244 : Int) * 1845264075981 * 2797083612885876044591800181553764962433882954408491301658180100984980526955421106670799886668222109925455031409888920219895 := rfl
  have hBridge22 : (q11EdgeS003G007082P04LogY * q11EdgeS003G007082P04LogH0) = N3.frac (-1001891000913330992193250804676244407142263176684873368559085563220429836687769817722246736227334037285477588013825062004438530704037244) (5161357908373453164229391314344196144277212206672491052174557637154131360031673591579637988026996392387668987325536010035414374507841995) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (5161357908373453164229391314344196144277212206672491052174557637154131360031673591579637988026996392387668987325536010035414374507841995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5161357908373453164229391314344196144277212206672491052174557637154131360031673591579637988026996392387668987325536010035414374507841995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-1001891000913330992193250804676244407142263176684873368559085563220429836687769817722246736227334037285477588013825062004438530704037244 : Int) * (5161357908373453164229391314344196144277212206672491052174557637154131360031673591579637988026996392387668987325536010035414374507841995 : Int) = (-2003782001826661984386501609352488814284526353369746737118171126440859673375539635444493472454668074570955176027650124008877061408074488 : Int) * 1 * 5161357908373453164229391314344196144277212206672491052174557637154131360031673591579637988026996392387668987325536010035414374507841995 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G007082P04LogY * q11EdgeS003G007082P04LogH0)) = N3.frac (-2003782001826661984386501609352488814284526353369746737118171126440859673375539635444493472454668074570955176027650124008877061408074488) (5161357908373453164229391314344196144277212206672491052174557637154131360031673591579637988026996392387668987325536010035414374507841995) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1845264075981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1558483908807594586215588284550339852407985754417118433395297818752105525580179437158778226679274417337063139020394670073306618904798604815967338161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2875814369917103091648365555549111765833141750949915235247816522029908817157914168036969560436233069751007979848723916386757491666654503722633946806333824810941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (353759179571 : Int) * (3841427281516177064311515839740587155174492013375335487733404238876818003235773258278602551609578514960493965540642143632512028078009368241 : Int) * (2875814369917103091648365555549111765833141750949915235247816522029908817157914168036969560436233069751007979848723916386757491666654503722633946806333824810941 : Int) = (1358940163490819651235209147434001229484349161998350640627450217915956839355769571126419922401791680957532894726553910187944196774665910095788183404611 : Int) * 1845264075981 * 1558483908807594586215588284550339852407985754417118433395297818752105525580179437158778226679274417337063139020394670073306618904798604815967338161 := rfl
  have hBridge32 : ((-q11EdgeS003G007082P04LogY) * q11EdgeS003G007082P04LogP6) = N3.frac (1358940163490819651235209147434001229484349161998350640627450217915956839355769571126419922401791680957532894726553910187944196774665910095788183404611) (2875814369917103091648365555549111765833141750949915235247816522029908817157914168036969560436233069751007979848723916386757491666654503722633946806333824810941) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1845264075981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1845264075981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3404999510106013741112361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-353759179571 : Int) * (-353759179571 : Int) * (3404999510106013741112361 : Int) = (125145557130747023744041 : Int) * 1845264075981 * 1845264075981 := rfl
  have hBridge37 : (q11EdgeS003G007082P04LogY * q11EdgeS003G007082P04LogY) = N3.frac (125145557130747023744041) (3404999510106013741112361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G007082P04LogY ^ 2) = (q11EdgeS003G007082P04LogY * q11EdgeS003G007082P04LogY) := pow_two q11EdgeS003G007082P04LogY
  have hBridge39 : (q11EdgeS003G007082P04LogY ^ 2) = N3.frac (125145557130747023744041) (3404999510106013741112361) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3404999510106013741112361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3404999510106013741112361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3404999510106013741112361 - (125145557130747023744041 : Int) * 1) * (3404999510106013741112361 : Int) = (3279853952975266717368320 : Int) * 1 * 3404999510106013741112361 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G007082P04LogY ^ 2)) = N3.frac (3279853952975266717368320) (3404999510106013741112361) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (2875814369917103091648365555549111765833141750949915235247816522029908817157914168036969560436233069751007979848723916386757491666654503722633946806333824810941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3404999510106013741112361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (2770118204481625882425884175133580168220304128566720720356366314987195526316488274932028927993783651260029576033659928353817030388049347025906664376981436497920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3279853952975266717368320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1358940163490819651235209147434001229484349161998350640627450217915956839355769571126419922401791680957532894726553910187944196774665910095788183404611 : Int) * 3404999510106013741112361 * (2770118204481625882425884175133580168220304128566720720356366314987195526316488274932028927993783651260029576033659928353817030388049347025906664376981436497920 : Int) = (1358940163490819651235209147434001229484349161998350640627450217915956839355769571126419922401791680957532894726553910187944196774665910095788183404611 : Int) * 2875814369917103091648365555549111765833141750949915235247816522029908817157914168036969560436233069751007979848723916386757491666654503722633946806333824810941 * (3279853952975266717368320 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G007082P04LogY) * q11EdgeS003G007082P04LogP6) / ((1 : Rat) - (q11EdgeS003G007082P04LogY ^ 2))) = N3.frac (1358940163490819651235209147434001229484349161998350640627450217915956839355769571126419922401791680957532894726553910187944196774665910095788183404611) (2770118204481625882425884175133580168220304128566720720356366314987195526316488274932028927993783651260029576033659928353817030388049347025906664376981436497920) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2770118204481625882425884175133580168220304128566720720356366314987195526316488274932028927993783651260029576033659928353817030388049347025906664376981436497920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1385059102240812941212942087566790084110152064283360360178183157493597763158244137466014463996891825630014788016829964176908515194024673512953332188490718248960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (1358940163490819651235209147434001229484349161998350640627450217915956839355769571126419922401791680957532894726553910187944196774665910095788183404611 : Int) * (1385059102240812941212942087566790084110152064283360360178183157493597763158244137466014463996891825630014788016829964176908515194024673512953332188490718248960 : Int) = (1358940163490819651235209147434001229484349161998350640627450217915956839355769571126419922401791680957532894726553910187944196774665910095788183404611 : Int) * 1 * 2770118204481625882425884175133580168220304128566720720356366314987195526316488274932028927993783651260029576033659928353817030388049347025906664376981436497920 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G007082P04LogY) * q11EdgeS003G007082P04LogP6) / ((1 : Rat) - (q11EdgeS003G007082P04LogY ^ 2)))) = N3.frac (1358940163490819651235209147434001229484349161998350640627450217915956839355769571126419922401791680957532894726553910187944196774665910095788183404611) (1385059102240812941212942087566790084110152064283360360178183157493597763158244137466014463996891825630014788016829964176908515194024673512953332188490718248960) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS003G007082P04LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS003G007082P04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G007082P04LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G007082P04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((372876224103 : Int) * 1099511627776 - (745752448205 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS003G007082P04LogUp - q11EdgeS003G007082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (745752448205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (745752448205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (745752448205 : Int) = (1 : Int) * 1099511627776 * (745752448205 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G007082P04LogUp - q11EdgeS003G007082P04LogDown) / q11EdgeS003G007082P04LogDown) = N3.frac (1) (745752448205) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (5161357908373453164229391314344196144277212206672491052174557637154131360031673591579637988026996392387668987325536010035414374507841995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1385059102240812941212942087566790084110152064283360360178183157493597763158244137466014463996891825630014788016829964176908515194024673512953332188490718248960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (3047130024929788470668472592646938185042334541423392792392002946485915078948137102425231820793162016386032533637025921189198733426854281728497330814679580147712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-2003782001826661984386501609352488814284526353369746737118171126440859673375539635444493472454668074570955176027650124008877061408074488 : Int) * 1385059102240812941212942087566790084110152064283360360178183157493597763158244137466014463996891825630014788016829964176908515194024673512953332188490718248960 - (1358940163490819651235209147434001229484349161998350640627450217915956839355769571126419922401791680957532894726553910187944196774665910095788183404611 : Int) * 5161357908373453164229391314344196144277212206672491052174557637154131360031673591579637988026996392387668987325536010035414374507841995) * (3047130024929788470668472592646938185042334541423392792392002946485915078948137102425231820793162016386032533637025921189198733426854281728497330814679580147712 : Int) = (-1182980220516205035946062292746444300733222127323968632045147244295564896808615861771083482073461363589729527071703671083934771401164006614138550333720823945773 : Int) * 5161357908373453164229391314344196144277212206672491052174557637154131360031673591579637988026996392387668987325536010035414374507841995 * 1385059102240812941212942087566790084110152064283360360178183157493597763158244137466014463996891825630014788016829964176908515194024673512953332188490718248960 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G007082P04LogY * q11EdgeS003G007082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G007082P04LogY) * q11EdgeS003G007082P04LogP6) / ((1 : Rat) - (q11EdgeS003G007082P04LogY ^ 2))))) = N3.frac (-1182980220516205035946062292746444300733222127323968632045147244295564896808615861771083482073461363589729527071703671083934771401164006614138550333720823945773) (3047130024929788470668472592646938185042334541423392792392002946485915078948137102425231820793162016386032533637025921189198733426854281728497330814679580147712) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G007082P04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (3047130024929788470668472592646938185042334541423392792392002946485915078948137102425231820793162016386032533637025921189198733426854281728497330814679580147712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (1452984821762937770208584114383191196938674231254288097568513367884595431779926825726142797848301895325676218813431702227210394586016789306877770812358656000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-1182980220516205035946062292746444300733222127323968632045147244295564896808615861771083482073461363589729527071703671083934771401164006614138550333720823945773 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 3047130024929788470668472592646938185042334541423392792392002946485915078948137102425231820793162016386032533637025921189198733426854281728497330814679580147712) * (1452984821762937770208584114383191196938674231254288097568513367884595431779926825726142797848301895325676218813431702227210394586016789306877770812358656000000000000000000000 : Int) = (1450175738641296599493479418789013770052218728450237274263016849039543372835638122203711957078503786228379133382793842775002386705159301501244160503670281505173132365877386479 : Int) * 3047130024929788470668472592646938185042334541423392792392002946485915078948137102425231820793162016386032533637025921189198733426854281728497330814679580147712 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G007082P04LogY * q11EdgeS003G007082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G007082P04LogY) * q11EdgeS003G007082P04LogP6) / ((1 : Rat) - (q11EdgeS003G007082P04LogY ^ 2))))) + ((q11EdgeS003G007082P04LogK : Rat) * L2.lo)) = N3.frac (1450175738641296599493479418789013770052218728450237274263016849039543372835638122203711957078503786228379133382793842775002386705159301501244160503670281505173132365877386479) (1452984821762937770208584114383191196938674231254288097568513367884595431779926825726142797848301895325676218813431702227210394586016789306877770812358656000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (5161357908373453164229391314344196144277212206672491052174557637154131360031673591579637988026996392387668987325536010035414374507841995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1385059102240812941212942087566790084110152064283360360178183157493597763158244137466014463996891825630014788016829964176908515194024673512953332188490718248960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (15235650124648942353342362963234690925211672707116963961960014732429575394740685512126159103965810081930162668185129605945993667134271408642486654073397900738560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-2003782001826661984386501609352488814284526353369746737118171126440859673375539635444493472454668074570955176027650124008877061408074488 : Int) * 1385059102240812941212942087566790084110152064283360360178183157493597763158244137466014463996891825630014788016829964176908515194024673512953332188490718248960 + (1358940163490819651235209147434001229484349161998350640627450217915956839355769571126419922401791680957532894726553910187944196774665910095788183404611 : Int) * 5161357908373453164229391314344196144277212206672491052174557637154131360031673591579637988026996392387668987325536010035414374507841995) * (15235650124648942353342362963234690925211672707116963961960014732429575394740685512126159103965810081930162668185129605945993667134271408642486654073397900738560 : Int) = (-5914901072684341582932279136557620260118083587964161596262022127673919689892028843028486845586068525109230654292794671435487832871047704028042729561264084827423 : Int) * 5161357908373453164229391314344196144277212206672491052174557637154131360031673591579637988026996392387668987325536010035414374507841995 * 1385059102240812941212942087566790084110152064283360360178183157493597763158244137466014463996891825630014788016829964176908515194024673512953332188490718248960 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G007082P04LogY * q11EdgeS003G007082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G007082P04LogY) * q11EdgeS003G007082P04LogP6) / ((1 : Rat) - (q11EdgeS003G007082P04LogY ^ 2))))) = N3.frac (-5914901072684341582932279136557620260118083587964161596262022127673919689892028843028486845586068525109230654292794671435487832871047704028042729561264084827423) (15235650124648942353342362963234690925211672707116963961960014732429575394740685512126159103965810081930162668185129605945993667134271408642486654073397900738560) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (15235650124648942353342362963234690925211672707116963961960014732429575394740685512126159103965810081930162668185129605945993667134271408642486654073397900738560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (745752448205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (15235650124648942353342362963234690925211672707116963961960014732429575394740685512126159103965810081930162668185129605945993667134271408642486654073397900738560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-5914901072684341582932279136557620260118083587964161596262022127673919689892028843028486845586068525109230654292794671435487832871047704028042729561264084827423 : Int) * 745752448205 + (1 : Int) * 15235650124648942353342362963234690925211672707116963961960014732429575394740685512126159103965810081930162668185129605945993667134271408642486654073397900738560) * (15235650124648942353342362963234690925211672707116963961960014732429575394740685512126159103965810081930162668185129605945993667134271408642486654073397900738560 : Int) = (-5914901072663911680004946322420831618875577040442244738316791476438849615768396586176148530690725661212362128045500187478943367870707030198884299130386024316191 : Int) * 15235650124648942353342362963234690925211672707116963961960014732429575394740685512126159103965810081930162668185129605945993667134271408642486654073397900738560 * 745752448205 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G007082P04LogY * q11EdgeS003G007082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G007082P04LogY) * q11EdgeS003G007082P04LogP6) / ((1 : Rat) - (q11EdgeS003G007082P04LogY ^ 2))))) + ((q11EdgeS003G007082P04LogUp - q11EdgeS003G007082P04LogDown) / q11EdgeS003G007082P04LogDown)) = N3.frac (-5914901072663911680004946322420831618875577040442244738316791476438849615768396586176148530690725661212362128045500187478943367870707030198884299130386024316191) (15235650124648942353342362963234690925211672707116963961960014732429575394740685512126159103965810081930162668185129605945993667134271408642486654073397900738560) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G007082P04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (15235650124648942353342362963234690925211672707116963961960014732429575394740685512126159103965810081930162668185129605945993667134271408642486654073397900738560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (1452984821762937770208584114383191196938674231254288097568513367884595431779926825726142797848301895325676218813431702227210394586016789306877770812358656000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-5914901072663911680004946322420831618875577040442244738316791476438849615768396586176148530690725661212362128045500187478943367870707030198884299130386024316191 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 15235650124648942353342362963234690925211672707116963961960014732429575394740685512126159103965810081930162668185129605945993667134271408642486654073397900738560) * (1452984821762937770208584114383191196938674231254288097568513367884595431779926825726142797848301895325676218813431702227210394586016789306877770812358656000000000000000000000 : Int) = (1450175741494414876066263503257920913597104203809588222955278362792786704382288317529957077171473921703589115827647605220890029992005773486460343200249894068302459501740385041 : Int) * 15235650124648942353342362963234690925211672707116963961960014732429575394740685512126159103965810081930162668185129605945993667134271408642486654073397900738560 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G007082P04LogY * q11EdgeS003G007082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G007082P04LogY) * q11EdgeS003G007082P04LogP6) / ((1 : Rat) - (q11EdgeS003G007082P04LogY ^ 2))))) + ((q11EdgeS003G007082P04LogUp - q11EdgeS003G007082P04LogDown) / q11EdgeS003G007082P04LogDown)) + ((q11EdgeS003G007082P04LogK : Rat) * L2.hi)) = N3.frac (1450175741494414876066263503257920913597104203809588222955278362792786704382288317529957077171473921703589115827647605220890029992005773486460343200249894068302459501740385041) (1452984821762937770208584114383191196938674231254288097568513367884595431779926825726142797848301895325676218813431702227210394586016789306877770812358656000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (1452984821762937770208584114383191196938674231254288097568513367884595431779926825726142797848301895325676218813431702227210394586016789306877770812358656000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1097385921086 : Int) * 1452984821762937770208584114383191196938674231254288097568513367884595431779926825726142797848301895325676218813431702227210394586016789306877770812358656000000000000000000000 ≤ (1450175738641296599493479418789013770052218728450237274263016849039543372835638122203711957078503786228379133382793842775002386705159301501244160503670281505173132365877386479 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 456163386643004144357076607199729918033394200929327236242066803982856552719927190096469111577517303404448843012934613385182981631669366866509053404037716306555205953943240704 rfl
  have hInt115 : (1450175738641296599493479418789013770052218728450237274263016849039543372835638122203711957078503786228379133382793842775002386705159301501244160503670281505173132365877386479 : Int) * 1099511627776 < ((1097385921086 : Int)+1) * 1452984821762937770208584114383191196938674231254288097568513367884595431779926825726142797848301895325676218813431702227210394586016789306877770812358656000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 996821435119933625851507507183461278905280030324960861326446563901738879059999635629673686270784591921227375800497088842027412954347422440368717408320939693444794046056759295 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G007082P04LogY * q11EdgeS003G007082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G007082P04LogY) * q11EdgeS003G007082P04LogP6) / ((1 : Rat) - (q11EdgeS003G007082P04LogY ^ 2))))) + ((q11EdgeS003G007082P04LogK : Rat) * L2.lo))) = N3.frac (1097385921086) 1099511627776 := root129_rdn_cert (1097385921086 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (1452984821762937770208584114383191196938674231254288097568513367884595431779926825726142797848301895325676218813431702227210394586016789306877770812358656000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1097385923246 : Int)-1) * 1452984821762937770208584114383191196938674231254288097568513367884595431779926825726142797848301895325676218813431702227210394586016789306877770812358656000000000000000000000 < (1450175741494414876066263503257920913597104203809588222955278362792786704382288317529957077171473921703589115827647605220890029992005773486460343200249894068302459501740385041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 498653712457953518617947512721455659295229062399640067328092209415927283086029814752366667997096388615036925969831292362944372689248497290656786383445451862888661386910498815 rfl
  have hInt119 : (1450175741494414876066263503257920913597104203809588222955278362792786704382288317529957077171473921703589115827647605220890029992005773486460343200249894068302459501740385041 : Int) * 1099511627776 ≤ (1097385923246 : Int) * 1452984821762937770208584114383191196938674231254288097568513367884595431779926825726142797848301895325676218813431702227210394586016789306877770812358656000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 954331109304984251590636601661735537643445168854648030240421158468668148693897010973776129851205506710639292843600409864266021896768292016220984428913204137111338613089501184 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G007082P04LogY * q11EdgeS003G007082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G007082P04LogY) * q11EdgeS003G007082P04LogP6) / ((1 : Rat) - (q11EdgeS003G007082P04LogY ^ 2))))) + ((q11EdgeS003G007082P04LogUp - q11EdgeS003G007082P04LogDown) / q11EdgeS003G007082P04LogDown)) + ((q11EdgeS003G007082P04LogK : Rat) * L2.hi))) = N3.frac (1097385923246) 1099511627776 := root129_rup_cert (1097385923246 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G007082P04LogPositive.lo = N3.frac (548692960543) (549755813888) := rfl
  have hBridge122 : q11EdgeS003G007082P04LogPositive.hi = N3.frac (548692961623) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1097385921086 : Int) * 549755813888 = (548692960543 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G007082P04LogY * q11EdgeS003G007082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G007082P04LogY) * q11EdgeS003G007082P04LogP6) / ((1 : Rat) - (q11EdgeS003G007082P04LogY ^ 2))))) + ((q11EdgeS003G007082P04LogK : Rat) * L2.lo))) = q11EdgeS003G007082P04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1097385923246 : Int) * 549755813888 = (548692961623 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G007082P04LogY * q11EdgeS003G007082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G007082P04LogY) * q11EdgeS003G007082P04LogP6) / ((1 : Rat) - (q11EdgeS003G007082P04LogY ^ 2))))) + ((q11EdgeS003G007082P04LogUp - q11EdgeS003G007082P04LogDown) / q11EdgeS003G007082P04LogDown)) + ((q11EdgeS003G007082P04LogK : Rat) * L2.hi))) = q11EdgeS003G007082P04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G007082P04LogValue : QI := ⟨((548692960543 : Rat) / 549755813888), ((548692961623 : Rat) / 549755813888)⟩
theorem q11EdgeS003G007082P04LogValue_exact : logI q11EdgeS003G007082P04LogArgument = q11EdgeS003G007082P04LogValue := by
  refine q11LogI082_exact q11EdgeS003G007082P04LogArgument q11EdgeS003G007082P04LogK q11EdgeS003G007082P04LogPositive q11EdgeS003G007082P04LogValue q11EdgeS003G007082P04LogK_exact q11EdgeS003G007082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G007082P04LogArgument = N3.frac (69137642500454267421793438028250633727192681) (25483537475869766202967303309095342025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25483537475869766202967303309095342025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25483537475869766202967303309095342024999999 rfl
  have hInt7 : (0 : Int) * 25483537475869766202967303309095342025000000 < (69137642500454267421793438028250633727192681 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 69137642500454267421793438028250633727192680 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G007082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G007082P04LogPositive.lo = N3.frac (548692960543) (549755813888) := rfl
  have hBridge10 : q11EdgeS003G007082P04LogPositive.hi = N3.frac (548692961623) (549755813888) := rfl
  have hBridge11 : q11EdgeS003G007082P04LogValue.lo = N3.frac (548692960543) (549755813888) := rfl
  have hBridge12 : q11EdgeS003G007082P04LogValue.hi = N3.frac (548692961623) (549755813888) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (548692960543 : Int) * 549755813888 = (548692960543 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS003G007082P04LogPositive.lo = q11EdgeS003G007082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (548692961623 : Int) * 549755813888 = (548692961623 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS003G007082P04LogPositive.hi = q11EdgeS003G007082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G007082P04AtanMagnitude : Rat := ((8238680419657160294291 : Rat) / 1123293124350000000000)
def q11EdgeS003G007082P04AtanReduced : Rat := ((1123293124350000000000 : Rat) / 8238680419657160294291)
def q11EdgeS003G007082P04AtanRatio : Rat := ((-3745507922257160294291 : Rat) / 34078014802978641177164)
def q11EdgeS003G007082P04AtanDown : Rat := ((-120847107329 : Rat) / 1099511627776)
def q11EdgeS003G007082P04AtanUp : Rat := ((-472059013 : Rat) / 4294967296)
def q11EdgeS003G007082P04AtanIndex : Nat := 1
theorem q11EdgeS003G007082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G007082P04AtanArgument = q11EdgeS003G007082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS003G007082P04AtanArgument = N3.frac (8238680419657160294291) (1123293124350000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1123293124350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1123293124349999999999 rfl
  have hInt5 : (0 : Int) * 1123293124350000000000 ≤ (8238680419657160294291 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8238680419657160294291 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G007082P04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G007082P04AtanMagnitude = N3.frac (8238680419657160294291) (1123293124350000000000) := rfl
  have hInt8 : (1123293124350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1123293124350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8238680419657160294291 : Int) * 1123293124350000000000 = (8238680419657160294291 : Int) * 1123293124350000000000 := rfl
  have hBridge11 : q11EdgeS003G007082P04AtanArgument = q11EdgeS003G007082P04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G007082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS003G007082P04AtanMagnitude = q11EdgeS003G007082P04AtanReduced := by
  have hBridge1 : q11EdgeS003G007082P04AtanMagnitude = N3.frac (8238680419657160294291) (1123293124350000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1123293124350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1123293124349999999999 rfl
  have hInt5 : (1 : Int) * 1123293124350000000000 < (8238680419657160294291 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7115387295307160294290 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G007082P04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1123293124350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (8238680419657160294291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8238680419657160294291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1123293124350000000000 * (8238680419657160294291 : Int) = (1123293124350000000000 : Int) * 1 * (8238680419657160294291 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G007082P04AtanMagnitude) = N3.frac (1123293124350000000000) (8238680419657160294291) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G007082P04AtanReduced = N3.frac (1123293124350000000000) (8238680419657160294291) := rfl
  have hInt14 : (8238680419657160294291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (8238680419657160294291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1123293124350000000000 : Int) * 8238680419657160294291 = (1123293124350000000000 : Int) * 8238680419657160294291 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G007082P04AtanMagnitude) = q11EdgeS003G007082P04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G007082P04AtanIndex_exact : atIdx q11EdgeS003G007082P04AtanReduced = q11EdgeS003G007082P04AtanIndex := by
  have hBridge1 : q11EdgeS003G007082P04AtanReduced = N3.frac (1123293124350000000000) (8238680419657160294291) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (8238680419657160294291 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8238680419657160294290 rfl
  have hInt12 : (1 : Int) * 8238680419657160294291 ≤ (1123293124350000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 747664575142839705709 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G007082P04AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8238680419657160294291 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8238680419657160294290 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (1123293124350000000000 : Int) * 8 < (3 : Int) * 8238680419657160294291 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15729696264171480882872 rfl
  have hBridge25 : q11EdgeS003G007082P04AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G007082P04AtanIndex]
theorem q11EdgeS003G007082P04AtanRatio_exact : (q11EdgeS003G007082P04AtanReduced - (q11EdgeS003G007082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS003G007082P04AtanReduced * ((q11EdgeS003G007082P04AtanIndex : Rat) / 4)) = q11EdgeS003G007082P04AtanRatio := by
  have hBridge1 : q11EdgeS003G007082P04AtanReduced = N3.frac (1123293124350000000000) (8238680419657160294291) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G007082P04AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G007082P04AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G007082P04AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G007082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (8238680419657160294291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (32954721678628641177164 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1123293124350000000000 : Int) * 4 - (1 : Int) * 8238680419657160294291) * (32954721678628641177164 : Int) = (-3745507922257160294291 : Int) * 8238680419657160294291 * 4 := rfl
  have hBridge16 : (q11EdgeS003G007082P04AtanReduced - ((q11EdgeS003G007082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (-3745507922257160294291) (32954721678628641177164) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (8238680419657160294291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8238680419657160294291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1123293124350000000000 : Int) * (1 : Int) * (8238680419657160294291 : Int) = (280823281087500000000 : Int) * 8238680419657160294291 * 4 := rfl
  have hBridge22 : (q11EdgeS003G007082P04AtanReduced * ((q11EdgeS003G007082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (280823281087500000000) (8238680419657160294291) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (8238680419657160294291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8238680419657160294291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 8238680419657160294291 + (280823281087500000000 : Int) * 1) * (8238680419657160294291 : Int) = (8519503700744660294291 : Int) * 1 * 8238680419657160294291 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G007082P04AtanReduced * ((q11EdgeS003G007082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (8519503700744660294291) (8238680419657160294291) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (32954721678628641177164 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (8238680419657160294291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (34078014802978641177164 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8519503700744660294291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-3745507922257160294291 : Int) * 8238680419657160294291 * (34078014802978641177164 : Int) = (-3745507922257160294291 : Int) * 32954721678628641177164 * (8519503700744660294291 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G007082P04AtanReduced - ((q11EdgeS003G007082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G007082P04AtanReduced * ((q11EdgeS003G007082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-3745507922257160294291) (34078014802978641177164) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G007082P04AtanRatio = N3.frac (-3745507922257160294291) (34078014802978641177164) := rfl
  have hInt35 : (34078014802978641177164 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (34078014802978641177164 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-3745507922257160294291 : Int) * 34078014802978641177164 = (-3745507922257160294291 : Int) * 34078014802978641177164 := rfl
  have hBridge38 : ((q11EdgeS003G007082P04AtanReduced - ((q11EdgeS003G007082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G007082P04AtanReduced * ((q11EdgeS003G007082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G007082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G007082P04AtanDown_exact : rdn q11EdgeS003G007082P04AtanRatio = q11EdgeS003G007082P04AtanDown := by
  have hBridge1 : q11EdgeS003G007082P04AtanRatio = N3.frac (-3745507922257160294291) (34078014802978641177164) := rfl
  have hInt2 : 0 < (34078014802978641177164 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-120847107329 : Int) * 34078014802978641177164 ≤ (-3745507922257160294291 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5936663984064202008140 rfl
  have hInt4 : (-3745507922257160294291 : Int) * 1099511627776 < ((-120847107329 : Int)+1) * 34078014802978641177164 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28141350818914439169023 rfl
  have hBridge5 : (rdn q11EdgeS003G007082P04AtanRatio) = N3.frac (-120847107329) 1099511627776 := root129_rdn_cert (-120847107329 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G007082P04AtanDown = N3.frac (-120847107329) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-120847107329 : Int) * 1099511627776 = (-120847107329 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G007082P04AtanRatio) = q11EdgeS003G007082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G007082P04AtanUp_exact : rup q11EdgeS003G007082P04AtanRatio = q11EdgeS003G007082P04AtanUp := by
  have hBridge1 : q11EdgeS003G007082P04AtanRatio = N3.frac (-3745507922257160294291) (34078014802978641177164) := rfl
  have hInt2 : 0 < (34078014802978641177164 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-120847107328 : Int)-1) * 34078014802978641177164 < (-3745507922257160294291 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5936663984064202008139 rfl
  have hInt4 : (-3745507922257160294291 : Int) * 1099511627776 ≤ (-120847107328 : Int) * 34078014802978641177164 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28141350818914439169024 rfl
  have hBridge5 : (rup q11EdgeS003G007082P04AtanRatio) = N3.frac (-120847107328) 1099511627776 := root129_rup_cert (-120847107328 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G007082P04AtanUp = N3.frac (-472059013) (4294967296) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-120847107328 : Int) * 4294967296 = (-472059013 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G007082P04AtanRatio) = q11EdgeS003G007082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G007082P04AtanH0 : Rat := ((8911725662269128146932846059421201004611102638159466990036407988723806735720253967772515374886332471486635693597527317969093 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS003G007082P04AtanH1 : Rat := ((2449336353774879663956000189664020763795771033650371964202819123140199391332239421386978440097380667 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS003G007082P04AtanH2 : Rat := ((1213958118878948644574201276507594224639802927045670644311278563777415812293 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS003G007082P04AtanH3 : Rat := ((143342649649001916597048155693993092155183055301695 : Rat) / (693 * 2 ^ 160))
def q11EdgeS003G007082P04AtanH4 : Rat := ((13166747805612839312139767 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G007082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G007082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G007082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G007082P04AtanP1 : Rat := ((14604023349786845514241 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G007082P04AtanP2 : Rat := ((213277498001119396325682077889499183733806081 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G007082P04AtanP3 : Rat := ((3114709560792464934667770514844603521656985408761161657260617899521 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G007082P04AtanP4 : Rat := ((45487291153617488095224986479560963296168121460702264271364109013727782598335010512578561 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G007082P04AtanP5 : Rat := ((664297462125982412956593480503415619309273666442246585271707141320656472123537802476833325537984807828956787201 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G007082P04AtanP6 : Rat := ((9701415648091989816576961165623210797022225947485763818615479620252352477220517681539573901208135121463544732690449422144738052029441 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G007082P04AtanH6_exact : hsum (-q11EdgeS003G007082P04AtanDown ^ 2) 6 0 = q11EdgeS003G007082P04AtanH6 := by
  have hBridge1 : q11EdgeS003G007082P04AtanDown = N3.frac (-120847107329) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-120847107329 : Int) * (-120847107329 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14604023349786845514241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G007082P04AtanDown * q11EdgeS003G007082P04AtanDown) = N3.frac (14604023349786845514241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082P04AtanDown ^ 2) = (q11EdgeS003G007082P04AtanDown * q11EdgeS003G007082P04AtanDown) := pow_two q11EdgeS003G007082P04AtanDown
  have hBridge8 : (q11EdgeS003G007082P04AtanDown ^ 2) = N3.frac (14604023349786845514241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G007082P04AtanDown ^ 2)) = N3.frac (-14604023349786845514241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14604023349786845514241) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G007082P04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G007082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G007082P04AtanH5_exact : hsum (-q11EdgeS003G007082P04AtanDown ^ 2) 5 1 = q11EdgeS003G007082P04AtanH5 := by
  have hBridge1 : q11EdgeS003G007082P04AtanDown = N3.frac (-120847107329) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-120847107329 : Int) * (-120847107329 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14604023349786845514241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G007082P04AtanDown * q11EdgeS003G007082P04AtanDown) = N3.frac (14604023349786845514241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082P04AtanDown ^ 2) = (q11EdgeS003G007082P04AtanDown * q11EdgeS003G007082P04AtanDown) := pow_two q11EdgeS003G007082P04AtanDown
  have hBridge8 : (q11EdgeS003G007082P04AtanDown ^ 2) = N3.frac (14604023349786845514241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G007082P04AtanDown ^ 2)) = N3.frac (-14604023349786845514241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14604023349786845514241) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G007082P04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G007082P04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-14604023349786845514241 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G007082P04AtanDown ^ 2)) * q11EdgeS003G007082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G007082P04AtanDown ^ 2)) * q11EdgeS003G007082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G007082P04AtanDown ^ 2)) * q11EdgeS003G007082P04AtanH6)) = q11EdgeS003G007082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G007082P04AtanDown ^ 2) 5 0 q11EdgeS003G007082P04AtanH6 q11EdgeS003G007082P04AtanH5 q11EdgeS003G007082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_ce0297f2a92ebd5c : q11EdgeS003G007082P04AtanH4 = N3.frac (13166747805612839312139767) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G007082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G007082P04AtanH4_exact : hsum (-q11EdgeS003G007082P04AtanDown ^ 2) 4 2 = q11EdgeS003G007082P04AtanH4 := by
  have hBridge1 : q11EdgeS003G007082P04AtanDown = N3.frac (-120847107329) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-120847107329 : Int) * (-120847107329 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14604023349786845514241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G007082P04AtanDown * q11EdgeS003G007082P04AtanDown) = N3.frac (14604023349786845514241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082P04AtanDown ^ 2) = (q11EdgeS003G007082P04AtanDown * q11EdgeS003G007082P04AtanDown) := pow_two q11EdgeS003G007082P04AtanDown
  have hBridge8 : (q11EdgeS003G007082P04AtanDown ^ 2) = N3.frac (14604023349786845514241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G007082P04AtanDown ^ 2)) = N3.frac (-14604023349786845514241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14604023349786845514241) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G007082P04AtanH4 = N3.frac (13166747805612839312139767) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ce0297f2a92ebd5c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G007082P04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-14604023349786845514241 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-14604023349786845514241 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G007082P04AtanDown ^ 2)) * q11EdgeS003G007082P04AtanH5) = N3.frac (-14604023349786845514241) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-14604023349786845514241 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13166747805612839312139767 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G007082P04AtanDown ^ 2)) * q11EdgeS003G007082P04AtanH5)) = N3.frac (13166747805612839312139767) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13166747805612839312139767 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13166747805612839312139767 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G007082P04AtanDown ^ 2)) * q11EdgeS003G007082P04AtanH5)) = q11EdgeS003G007082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G007082P04AtanDown ^ 2) 4 1 q11EdgeS003G007082P04AtanH5 q11EdgeS003G007082P04AtanH4 q11EdgeS003G007082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_79ea37b4de169e27 : q11EdgeS003G007082P04AtanH3 = N3.frac (143342649649001916597048155693993092155183055301695) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G007082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G007082P04AtanH3_exact : hsum (-q11EdgeS003G007082P04AtanDown ^ 2) 3 3 = q11EdgeS003G007082P04AtanH3 := by
  have hBridge1 : q11EdgeS003G007082P04AtanDown = N3.frac (-120847107329) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-120847107329 : Int) * (-120847107329 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14604023349786845514241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G007082P04AtanDown * q11EdgeS003G007082P04AtanDown) = N3.frac (14604023349786845514241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082P04AtanDown ^ 2) = (q11EdgeS003G007082P04AtanDown * q11EdgeS003G007082P04AtanDown) := pow_two q11EdgeS003G007082P04AtanDown
  have hBridge8 : (q11EdgeS003G007082P04AtanDown ^ 2) = N3.frac (14604023349786845514241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G007082P04AtanDown ^ 2)) = N3.frac (-14604023349786845514241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14604023349786845514241) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G007082P04AtanH3 = N3.frac (143342649649001916597048155693993092155183055301695) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_79ea37b4de169e27
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G007082P04AtanH4 = N3.frac (13166747805612839312139767) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ce0297f2a92ebd5c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-14604023349786845514241 : Int) * (13166747805612839312139767 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-192287492393924615016663249274132398679180921847 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G007082P04AtanDown ^ 2)) * q11EdgeS003G007082P04AtanH4) = N3.frac (-192287492393924615016663249274132398679180921847) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-192287492393924615016663249274132398679180921847 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143342649649001916597048155693993092155183055301695 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G007082P04AtanDown ^ 2)) * q11EdgeS003G007082P04AtanH4)) = N3.frac (143342649649001916597048155693993092155183055301695) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143342649649001916597048155693993092155183055301695 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143342649649001916597048155693993092155183055301695 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G007082P04AtanDown ^ 2)) * q11EdgeS003G007082P04AtanH4)) = q11EdgeS003G007082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G007082P04AtanDown ^ 2) 3 2 q11EdgeS003G007082P04AtanH4 q11EdgeS003G007082P04AtanH3 q11EdgeS003G007082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_cbcbfb16a09975fa : q11EdgeS003G007082P04AtanH2 = N3.frac (1213958118878948644574201276507594224639802927045670644311278563777415812293) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G007082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G007082P04AtanH2_exact : hsum (-q11EdgeS003G007082P04AtanDown ^ 2) 2 4 = q11EdgeS003G007082P04AtanH2 := by
  have hBridge1 : q11EdgeS003G007082P04AtanDown = N3.frac (-120847107329) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-120847107329 : Int) * (-120847107329 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14604023349786845514241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G007082P04AtanDown * q11EdgeS003G007082P04AtanDown) = N3.frac (14604023349786845514241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082P04AtanDown ^ 2) = (q11EdgeS003G007082P04AtanDown * q11EdgeS003G007082P04AtanDown) := pow_two q11EdgeS003G007082P04AtanDown
  have hBridge8 : (q11EdgeS003G007082P04AtanDown ^ 2) = N3.frac (14604023349786845514241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G007082P04AtanDown ^ 2)) = N3.frac (-14604023349786845514241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14604023349786845514241) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G007082P04AtanH2 = N3.frac (1213958118878948644574201276507594224639802927045670644311278563777415812293) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_cbcbfb16a09975fa
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G007082P04AtanH3 = N3.frac (143342649649001916597048155693993092155183055301695) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_79ea37b4de169e27
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-14604023349786845514241 : Int) * (143342649649001916597048155693993092155183055301695 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-2093379402494339165404778301449661365728682697826658733398906743673938495 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G007082P04AtanDown ^ 2)) * q11EdgeS003G007082P04AtanH3) = N3.frac (-2093379402494339165404778301449661365728682697826658733398906743673938495) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-2093379402494339165404778301449661365728682697826658733398906743673938495 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1213958118878948644574201276507594224639802927045670644311278563777415812293 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G007082P04AtanDown ^ 2)) * q11EdgeS003G007082P04AtanH3)) = N3.frac (1213958118878948644574201276507594224639802927045670644311278563777415812293) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1213958118878948644574201276507594224639802927045670644311278563777415812293 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1213958118878948644574201276507594224639802927045670644311278563777415812293 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G007082P04AtanDown ^ 2)) * q11EdgeS003G007082P04AtanH3)) = q11EdgeS003G007082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G007082P04AtanDown ^ 2) 2 3 q11EdgeS003G007082P04AtanH3 q11EdgeS003G007082P04AtanH2 q11EdgeS003G007082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_5e956e7a3fbeebbe : q11EdgeS003G007082P04AtanH1 = N3.frac (2449336353774879663956000189664020763795771033650371964202819123140199391332239421386978440097380667) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G007082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G007082P04AtanH1_exact : hsum (-q11EdgeS003G007082P04AtanDown ^ 2) 1 5 = q11EdgeS003G007082P04AtanH1 := by
  have hBridge1 : q11EdgeS003G007082P04AtanDown = N3.frac (-120847107329) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-120847107329 : Int) * (-120847107329 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14604023349786845514241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G007082P04AtanDown * q11EdgeS003G007082P04AtanDown) = N3.frac (14604023349786845514241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082P04AtanDown ^ 2) = (q11EdgeS003G007082P04AtanDown * q11EdgeS003G007082P04AtanDown) := pow_two q11EdgeS003G007082P04AtanDown
  have hBridge8 : (q11EdgeS003G007082P04AtanDown ^ 2) = N3.frac (14604023349786845514241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G007082P04AtanDown ^ 2)) = N3.frac (-14604023349786845514241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14604023349786845514241) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G007082P04AtanH1 = N3.frac (2449336353774879663956000189664020763795771033650371964202819123140199391332239421386978440097380667) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5e956e7a3fbeebbe
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G007082P04AtanH2 = N3.frac (1213958118878948644574201276507594224639802927045670644311278563777415812293) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_cbcbfb16a09975fa
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-14604023349786845514241 : Int) * (1213958118878948644574201276507594224639802927045670644311278563777415812293 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-17728672713771481210249880961811928570352689671561985086013933894464391944400413889542770314364613 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G007082P04AtanDown ^ 2)) * q11EdgeS003G007082P04AtanH2) = N3.frac (-17728672713771481210249880961811928570352689671561985086013933894464391944400413889542770314364613) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-17728672713771481210249880961811928570352689671561985086013933894464391944400413889542770314364613 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2449336353774879663956000189664020763795771033650371964202819123140199391332239421386978440097380667 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G007082P04AtanDown ^ 2)) * q11EdgeS003G007082P04AtanH2)) = N3.frac (2449336353774879663956000189664020763795771033650371964202819123140199391332239421386978440097380667) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2449336353774879663956000189664020763795771033650371964202819123140199391332239421386978440097380667 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2449336353774879663956000189664020763795771033650371964202819123140199391332239421386978440097380667 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G007082P04AtanDown ^ 2)) * q11EdgeS003G007082P04AtanH2)) = q11EdgeS003G007082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G007082P04AtanDown ^ 2) 1 4 q11EdgeS003G007082P04AtanH2 q11EdgeS003G007082P04AtanH1 q11EdgeS003G007082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_cb3da73454290af5 : q11EdgeS003G007082P04AtanH0 = N3.frac (8911725662269128146932846059421201004611102638159466990036407988723806735720253967772515374886332471486635693597527317969093) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G007082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G007082P04AtanH0_exact : hsum (-q11EdgeS003G007082P04AtanDown ^ 2) 0 6 = q11EdgeS003G007082P04AtanH0 := by
  have hBridge1 : q11EdgeS003G007082P04AtanDown = N3.frac (-120847107329) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-120847107329 : Int) * (-120847107329 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14604023349786845514241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G007082P04AtanDown * q11EdgeS003G007082P04AtanDown) = N3.frac (14604023349786845514241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082P04AtanDown ^ 2) = (q11EdgeS003G007082P04AtanDown * q11EdgeS003G007082P04AtanDown) := pow_two q11EdgeS003G007082P04AtanDown
  have hBridge8 : (q11EdgeS003G007082P04AtanDown ^ 2) = N3.frac (14604023349786845514241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G007082P04AtanDown ^ 2)) = N3.frac (-14604023349786845514241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14604023349786845514241) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G007082P04AtanH0 = N3.frac (8911725662269128146932846059421201004611102638159466990036407988723806735720253967772515374886332471486635693597527317969093) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_cb3da73454290af5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G007082P04AtanH1 = N3.frac (2449336353774879663956000189664020763795771033650371964202819123140199391332239421386978440097380667) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5e956e7a3fbeebbe
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-14604023349786845514241 : Int) * (2449336353774879663956000189664020763795771033650371964202819123140199391332239421386978440097380667 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-35770165302010116224913871569235139941327933993792481921826681689537274568100771619205774229345114438768797288042746578747 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G007082P04AtanDown ^ 2)) * q11EdgeS003G007082P04AtanH1) = N3.frac (-35770165302010116224913871569235139941327933993792481921826681689537274568100771619205774229345114438768797288042746578747) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-35770165302010116224913871569235139941327933993792481921826681689537274568100771619205774229345114438768797288042746578747 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8911725662269128146932846059421201004611102638159466990036407988723806735720253967772515374886332471486635693597527317969093 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G007082P04AtanDown ^ 2)) * q11EdgeS003G007082P04AtanH1)) = N3.frac (8911725662269128146932846059421201004611102638159466990036407988723806735720253967772515374886332471486635693597527317969093) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8911725662269128146932846059421201004611102638159466990036407988723806735720253967772515374886332471486635693597527317969093 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8911725662269128146932846059421201004611102638159466990036407988723806735720253967772515374886332471486635693597527317969093 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G007082P04AtanDown ^ 2)) * q11EdgeS003G007082P04AtanH1)) = q11EdgeS003G007082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G007082P04AtanDown ^ 2) 0 5 q11EdgeS003G007082P04AtanH1 q11EdgeS003G007082P04AtanH0 q11EdgeS003G007082P04AtanH1_exact hBridge33
theorem q11EdgeS003G007082P04AtanP0_exact : (q11EdgeS003G007082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G007082P04AtanP0 := by
  have hBridge1 : q11EdgeS003G007082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G007082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_e5a925d079a6e0bc : q11EdgeS003G007082P04AtanP1 = N3.frac (14604023349786845514241) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G007082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G007082P04AtanP1_exact : (q11EdgeS003G007082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G007082P04AtanP1 := by
  have hBridge1 : q11EdgeS003G007082P04AtanP1 = N3.frac (14604023349786845514241) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e5a925d079a6e0bc
  have hBridge2 : q11EdgeS003G007082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G007082P04AtanDown = N3.frac (-120847107329) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-120847107329 : Int) * (-120847107329 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14604023349786845514241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G007082P04AtanDown * q11EdgeS003G007082P04AtanDown) = N3.frac (14604023349786845514241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G007082P04AtanDown ^ 2) = (q11EdgeS003G007082P04AtanDown * q11EdgeS003G007082P04AtanDown) := pow_two q11EdgeS003G007082P04AtanDown
  have hBridge10 : (q11EdgeS003G007082P04AtanDown ^ 2) = N3.frac (14604023349786845514241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (14604023349786845514241 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14604023349786845514241 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G007082P04AtanP0 * (q11EdgeS003G007082P04AtanDown ^ 2)) = N3.frac (14604023349786845514241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14604023349786845514241 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (14604023349786845514241 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G007082P04AtanP0 * (q11EdgeS003G007082P04AtanDown ^ 2)) = q11EdgeS003G007082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G007082P04AtanDown ^ 2) 0 q11EdgeS003G007082P04AtanP0 q11EdgeS003G007082P04AtanP1 q11EdgeS003G007082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_edbe8a0732cedac8 : q11EdgeS003G007082P04AtanP2 = N3.frac (213277498001119396325682077889499183733806081) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G007082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G007082P04AtanP2_exact : (q11EdgeS003G007082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G007082P04AtanP2 := by
  have hBridge1 : q11EdgeS003G007082P04AtanP2 = N3.frac (213277498001119396325682077889499183733806081) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_edbe8a0732cedac8
  have hBridge2 : q11EdgeS003G007082P04AtanP1 = N3.frac (14604023349786845514241) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e5a925d079a6e0bc
  have hBridge3 : q11EdgeS003G007082P04AtanDown = N3.frac (-120847107329) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-120847107329 : Int) * (-120847107329 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14604023349786845514241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G007082P04AtanDown * q11EdgeS003G007082P04AtanDown) = N3.frac (14604023349786845514241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G007082P04AtanDown ^ 2) = (q11EdgeS003G007082P04AtanDown * q11EdgeS003G007082P04AtanDown) := pow_two q11EdgeS003G007082P04AtanDown
  have hBridge10 : (q11EdgeS003G007082P04AtanDown ^ 2) = N3.frac (14604023349786845514241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (14604023349786845514241 : Int) * (14604023349786845514241 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (213277498001119396325682077889499183733806081 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G007082P04AtanP1 * (q11EdgeS003G007082P04AtanDown ^ 2)) = N3.frac (213277498001119396325682077889499183733806081) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (213277498001119396325682077889499183733806081 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (213277498001119396325682077889499183733806081 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G007082P04AtanP1 * (q11EdgeS003G007082P04AtanDown ^ 2)) = q11EdgeS003G007082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G007082P04AtanDown ^ 2) 1 q11EdgeS003G007082P04AtanP1 q11EdgeS003G007082P04AtanP2 q11EdgeS003G007082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_f347c511c6439ccf : q11EdgeS003G007082P04AtanP3 = N3.frac (3114709560792464934667770514844603521656985408761161657260617899521) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G007082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G007082P04AtanP3_exact : (q11EdgeS003G007082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G007082P04AtanP3 := by
  have hBridge1 : q11EdgeS003G007082P04AtanP3 = N3.frac (3114709560792464934667770514844603521656985408761161657260617899521) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f347c511c6439ccf
  have hBridge2 : q11EdgeS003G007082P04AtanP2 = N3.frac (213277498001119396325682077889499183733806081) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_edbe8a0732cedac8
  have hBridge3 : q11EdgeS003G007082P04AtanDown = N3.frac (-120847107329) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-120847107329 : Int) * (-120847107329 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14604023349786845514241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G007082P04AtanDown * q11EdgeS003G007082P04AtanDown) = N3.frac (14604023349786845514241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G007082P04AtanDown ^ 2) = (q11EdgeS003G007082P04AtanDown * q11EdgeS003G007082P04AtanDown) := pow_two q11EdgeS003G007082P04AtanDown
  have hBridge10 : (q11EdgeS003G007082P04AtanDown ^ 2) = N3.frac (14604023349786845514241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (213277498001119396325682077889499183733806081 : Int) * (14604023349786845514241 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (3114709560792464934667770514844603521656985408761161657260617899521 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G007082P04AtanP2 * (q11EdgeS003G007082P04AtanDown ^ 2)) = N3.frac (3114709560792464934667770514844603521656985408761161657260617899521) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3114709560792464934667770514844603521656985408761161657260617899521 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (3114709560792464934667770514844603521656985408761161657260617899521 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G007082P04AtanP2 * (q11EdgeS003G007082P04AtanDown ^ 2)) = q11EdgeS003G007082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G007082P04AtanDown ^ 2) 2 q11EdgeS003G007082P04AtanP2 q11EdgeS003G007082P04AtanP3 q11EdgeS003G007082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_f65ffd56ab2fdf16 : q11EdgeS003G007082P04AtanP4 = N3.frac (45487291153617488095224986479560963296168121460702264271364109013727782598335010512578561) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G007082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G007082P04AtanP4_exact : (q11EdgeS003G007082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G007082P04AtanP4 := by
  have hBridge1 : q11EdgeS003G007082P04AtanP4 = N3.frac (45487291153617488095224986479560963296168121460702264271364109013727782598335010512578561) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f65ffd56ab2fdf16
  have hBridge2 : q11EdgeS003G007082P04AtanP3 = N3.frac (3114709560792464934667770514844603521656985408761161657260617899521) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f347c511c6439ccf
  have hBridge3 : q11EdgeS003G007082P04AtanDown = N3.frac (-120847107329) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-120847107329 : Int) * (-120847107329 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14604023349786845514241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G007082P04AtanDown * q11EdgeS003G007082P04AtanDown) = N3.frac (14604023349786845514241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G007082P04AtanDown ^ 2) = (q11EdgeS003G007082P04AtanDown * q11EdgeS003G007082P04AtanDown) := pow_two q11EdgeS003G007082P04AtanDown
  have hBridge10 : (q11EdgeS003G007082P04AtanDown ^ 2) = N3.frac (14604023349786845514241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3114709560792464934667770514844603521656985408761161657260617899521 : Int) * (14604023349786845514241 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (45487291153617488095224986479560963296168121460702264271364109013727782598335010512578561 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G007082P04AtanP3 * (q11EdgeS003G007082P04AtanDown ^ 2)) = N3.frac (45487291153617488095224986479560963296168121460702264271364109013727782598335010512578561) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (45487291153617488095224986479560963296168121460702264271364109013727782598335010512578561 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (45487291153617488095224986479560963296168121460702264271364109013727782598335010512578561 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G007082P04AtanP3 * (q11EdgeS003G007082P04AtanDown ^ 2)) = q11EdgeS003G007082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G007082P04AtanDown ^ 2) 3 q11EdgeS003G007082P04AtanP3 q11EdgeS003G007082P04AtanP4 q11EdgeS003G007082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_c07092cc1f2050dd : q11EdgeS003G007082P04AtanP5 = N3.frac (664297462125982412956593480503415619309273666442246585271707141320656472123537802476833325537984807828956787201) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G007082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G007082P04AtanP5_exact : (q11EdgeS003G007082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G007082P04AtanP5 := by
  have hBridge1 : q11EdgeS003G007082P04AtanP5 = N3.frac (664297462125982412956593480503415619309273666442246585271707141320656472123537802476833325537984807828956787201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c07092cc1f2050dd
  have hBridge2 : q11EdgeS003G007082P04AtanP4 = N3.frac (45487291153617488095224986479560963296168121460702264271364109013727782598335010512578561) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f65ffd56ab2fdf16
  have hBridge3 : q11EdgeS003G007082P04AtanDown = N3.frac (-120847107329) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-120847107329 : Int) * (-120847107329 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14604023349786845514241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G007082P04AtanDown * q11EdgeS003G007082P04AtanDown) = N3.frac (14604023349786845514241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G007082P04AtanDown ^ 2) = (q11EdgeS003G007082P04AtanDown * q11EdgeS003G007082P04AtanDown) := pow_two q11EdgeS003G007082P04AtanDown
  have hBridge10 : (q11EdgeS003G007082P04AtanDown ^ 2) = N3.frac (14604023349786845514241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (45487291153617488095224986479560963296168121460702264271364109013727782598335010512578561 : Int) * (14604023349786845514241 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (664297462125982412956593480503415619309273666442246585271707141320656472123537802476833325537984807828956787201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G007082P04AtanP4 * (q11EdgeS003G007082P04AtanDown ^ 2)) = N3.frac (664297462125982412956593480503415619309273666442246585271707141320656472123537802476833325537984807828956787201) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (664297462125982412956593480503415619309273666442246585271707141320656472123537802476833325537984807828956787201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (664297462125982412956593480503415619309273666442246585271707141320656472123537802476833325537984807828956787201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G007082P04AtanP4 * (q11EdgeS003G007082P04AtanDown ^ 2)) = q11EdgeS003G007082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G007082P04AtanDown ^ 2) 4 q11EdgeS003G007082P04AtanP4 q11EdgeS003G007082P04AtanP5 q11EdgeS003G007082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_6b9d8bfda8421b43 : q11EdgeS003G007082P04AtanP6 = N3.frac (9701415648091989816576961165623210797022225947485763818615479620252352477220517681539573901208135121463544732690449422144738052029441) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G007082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G007082P04AtanP6_exact : (q11EdgeS003G007082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G007082P04AtanP6 := by
  have hBridge1 : q11EdgeS003G007082P04AtanP6 = N3.frac (9701415648091989816576961165623210797022225947485763818615479620252352477220517681539573901208135121463544732690449422144738052029441) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_6b9d8bfda8421b43
  have hBridge2 : q11EdgeS003G007082P04AtanP5 = N3.frac (664297462125982412956593480503415619309273666442246585271707141320656472123537802476833325537984807828956787201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c07092cc1f2050dd
  have hBridge3 : q11EdgeS003G007082P04AtanDown = N3.frac (-120847107329) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-120847107329 : Int) * (-120847107329 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14604023349786845514241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G007082P04AtanDown * q11EdgeS003G007082P04AtanDown) = N3.frac (14604023349786845514241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G007082P04AtanDown ^ 2) = (q11EdgeS003G007082P04AtanDown * q11EdgeS003G007082P04AtanDown) := pow_two q11EdgeS003G007082P04AtanDown
  have hBridge10 : (q11EdgeS003G007082P04AtanDown ^ 2) = N3.frac (14604023349786845514241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (664297462125982412956593480503415619309273666442246585271707141320656472123537802476833325537984807828956787201 : Int) * (14604023349786845514241 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (9701415648091989816576961165623210797022225947485763818615479620252352477220517681539573901208135121463544732690449422144738052029441 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G007082P04AtanP5 * (q11EdgeS003G007082P04AtanDown ^ 2)) = N3.frac (9701415648091989816576961165623210797022225947485763818615479620252352477220517681539573901208135121463544732690449422144738052029441) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9701415648091989816576961165623210797022225947485763818615479620252352477220517681539573901208135121463544732690449422144738052029441 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (9701415648091989816576961165623210797022225947485763818615479620252352477220517681539573901208135121463544732690449422144738052029441 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G007082P04AtanP5 * (q11EdgeS003G007082P04AtanDown ^ 2)) = q11EdgeS003G007082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G007082P04AtanDown ^ 2) 5 q11EdgeS003G007082P04AtanP5 q11EdgeS003G007082P04AtanP6 q11EdgeS003G007082P04AtanP5_exact hBridge19
def q11EdgeS003G007082P04AtanSeries : QI := ⟨((-1301960238491517465790213292945492898582453122696857432528308673439828341139343348294639501838341146521152073648490284678520393295420461064146490311429978084717 : Rat) / (3465 * 2 ^ 520)), ((-1301960238480075634066044324893226177737209095263938227467925863427642728090073998601242530117694797485932645402098817028940520037947686417801516999569184893587 : Rat) / (3465 * 2 ^ 520))⟩
def q11EdgeS003G007082P04AtanShifted : QI := ⟨((153697507219348384302922854442626536632729995120021691190831717035886457244142149270042478527520030042961936448448658841342180083656809575786788053123094649376199734791538723 : Rat) / (330448150634765625 * 2 ^ 520)), ((153697507220439562409989532675260059000937575085778701894702624183025259418979372855121183251938596485053315366265145932652319260640095081028525514239867430933337129508632541 : Rat) / (330448150634765625 * 2 ^ 520))⟩
def q11EdgeS003G007082P04AtanPositive : QI := ⟨((1627946568045752509126392669468232129993634179832061802558203708637945290902920754268617735801898892090844902018185092098903774236262373796440995407192051349334733619117983779 : Rat) / (330448150634765625 * 2 ^ 520)), ((1627946568046843687239130496929045718151639610947572628793289948129853702825537780148922992328588557199271546370956208142477824593496657124706201765274570574356762687883671517 : Rat) / (330448150634765625 * 2 ^ 520))⟩
def q11EdgeS003G007082P04AtanValue : QI := ⟨((1578115924079 : Rat) / 1099511627776), ((1578115924081 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_55184c6fc991bc9e : q11EdgeS003G007082P04AtanSeries.lo = N3.frac (-1301960238491517465790213292945492898582453122696857432528308673439828341139343348294639501838341146521152073648490284678520393295420461064146490311429978084717) (((3465 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G007082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_961cde919cfbf818 : q11EdgeS003G007082P04AtanSeries.hi = N3.frac (-1301960238480075634066044324893226177737209095263938227467925863427642728090073998601242530117694797485932645402098817028940520037947686417801516999569184893587) (((3465 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G007082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G007082P04AtanSeries_exact : atser q11EdgeS003G007082P04AtanRatio = q11EdgeS003G007082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G007082P04AtanRatio q11EdgeS003G007082P04AtanDown q11EdgeS003G007082P04AtanUp q11EdgeS003G007082P04AtanH0 q11EdgeS003G007082P04AtanP6 q11EdgeS003G007082P04AtanSeries
    q11EdgeS003G007082P04AtanDown_exact q11EdgeS003G007082P04AtanUp_exact q11EdgeS003G007082P04AtanH0_exact q11EdgeS003G007082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G007082P04AtanDown = N3.frac (-120847107329) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G007082P04AtanUp = N3.frac (-472059013) (4294967296) := rfl
  have hBridge6 : q11EdgeS003G007082P04AtanH0 = N3.frac (8911725662269128146932846059421201004611102638159466990036407988723806735720253967772515374886332471486635693597527317969093) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_cb3da73454290af5
  have hBridge7 : q11EdgeS003G007082P04AtanP6 = N3.frac (9701415648091989816576961165623210797022225947485763818615479620252352477220517681539573901208135121463544732690449422144738052029441) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_6b9d8bfda8421b43
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-120847107329 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 120847107328 rfl
  have hBridge11 : q11EdgeS003G007082P04AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-120847107329 : Int) * (8911725662269128146932846059421201004611102638159466990036407988723806735720253967772515374886332471486635693597527317969093 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (-1076956267594840934855648529898308589422320544418692158362362369830938894329038669362543272565191291356923295853302741923620492075782597 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G007082P04AtanDown * q11EdgeS003G007082P04AtanH0) = N3.frac (-1076956267594840934855648529898308589422320544418692158362362369830938894329038669362543272565191291356923295853302741923620492075782597) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G007082P04AtanDown) = N3.frac (120847107329) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-120847107329) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (120847107329 : Int) * (9701415648091989816576961165623210797022225947485763818615479620252352477220517681539573901208135121463544732690449422144738052029441 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1172388018068212787429051049370733100361336572674300817887769753849448201879406927861955129200226747791439441872235356251171188746192242794873089 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G007082P04AtanDown) * q11EdgeS003G007082P04AtanP6) = N3.frac (1172388018068212787429051049370733100361336572674300817887769753849448201879406927861955129200226747791439441872235356251171188746192242794873089) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1172388018068212787429051049370733100361336572674300817887769753849448201879406927861955129200226747791439441872235356251171188746192242794873089 : Int) * 1 * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (90183693697554829802234696105441007720102813282638524452905365680726784759954379066304240707709749830110726297864258173167014518937864830374853 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G007082P04AtanDown) * q11EdgeS003G007082P04AtanP6) / (13 : Rat)) = N3.frac (90183693697554829802234696105441007720102813282638524452905365680726784759954379066304240707709749830110726297864258173167014518937864830374853) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt32 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt33 : ((-1076956267594840934855648529898308589422320544418692158362362369830938894329038669362543272565191291356923295853302741923620492075782597 : Int) * ((1 * 2 ^ 520 : Nat) : Int) - (90183693697554829802234696105441007720102813282638524452905365680726784759954379066304240707709749830110726297864258173167014518937864830374853 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((3465 * 2 ^ 520 : Nat) : Int) : Int) = (-1301960238491517465790213292945492898582453122696857432528308673439828341139343348294639501838341146521152073648490284678520393295420461064146490311429978084717 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G007082P04AtanDown * q11EdgeS003G007082P04AtanH0) - (((-q11EdgeS003G007082P04AtanDown) * q11EdgeS003G007082P04AtanP6) / (13 : Rat))) = N3.frac (-1301960238491517465790213292945492898582453122696857432528308673439828341139343348294639501838341146521152073648490284678520393295420461064146490311429978084717) (((3465 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt37 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt38 : ((-1076956267594840934855648529898308589422320544418692158362362369830938894329038669362543272565191291356923295853302741923620492075782597 : Int) * ((1 * 2 ^ 520 : Nat) : Int) + (90183693697554829802234696105441007720102813282638524452905365680726784759954379066304240707709749830110726297864258173167014518937864830374853 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((3465 * 2 ^ 520 : Nat) : Int) : Int) = (-1301960238490892492792889237974963412138442416513357120032259988465369706955175911676253017991411658133047645082167617345276193986280413653530250908155480353427 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G007082P04AtanDown * q11EdgeS003G007082P04AtanH0) + (((-q11EdgeS003G007082P04AtanDown) * q11EdgeS003G007082P04AtanP6) / (13 : Rat))) = N3.frac (-1301960238490892492792889237974963412138442416513357120032259988465369706955175911676253017991411658133047645082167617345276193986280413653530250908155480353427) (((3465 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-472059013 : Int) * 1099511627776 - (-120847107329 : Int) * 4294967296) * (1099511627776 : Int) = (1 : Int) * 4294967296 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS003G007082P04AtanUp - q11EdgeS003G007082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt48 : ((-1301960238490892492792889237974963412138442416513357120032259988465369706955175911676253017991411658133047645082167617345276193986280413653530250908155480353427 : Int) * 1099511627776 + (1 : Int) * ((3465 * 2 ^ 520 : Nat) : Int)) * (((3465 * 2 ^ 520 : Nat) : Int) : Int) = (-1301960238480075634066044324893226177737209095263938227467925863427642728090073998601242530117694797485932645402098817028940520037947686417801516999569184893587 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G007082P04AtanDown * q11EdgeS003G007082P04AtanH0) + (((-q11EdgeS003G007082P04AtanDown) * q11EdgeS003G007082P04AtanP6) / (13 : Rat))) + (q11EdgeS003G007082P04AtanUp - q11EdgeS003G007082P04AtanDown)) = N3.frac (-1301960238480075634066044324893226177737209095263938227467925863427642728090073998601242530117694797485932645402098817028940520037947686417801516999569184893587) (((3465 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G007082P04AtanSeries.lo = N3.frac (-1301960238491517465790213292945492898582453122696857432528308673439828341139343348294639501838341146521152073648490284678520393295420461064146490311429978084717) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_55184c6fc991bc9e
  have hBridge53 : q11EdgeS003G007082P04AtanSeries.hi = N3.frac (-1301960238480075634066044324893226177737209095263938227467925863427642728090073998601242530117694797485932645402098817028940520037947686417801516999569184893587) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_961cde919cfbf818
  have hInt54 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt55 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt56 : (-1301960238491517465790213292945492898582453122696857432528308673439828341139343348294639501838341146521152073648490284678520393295420461064146490311429978084717 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) = (-1301960238491517465790213292945492898582453122696857432528308673439828341139343348294639501838341146521152073648490284678520393295420461064146490311429978084717 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G007082P04AtanDown * q11EdgeS003G007082P04AtanH0) - (((-q11EdgeS003G007082P04AtanDown) * q11EdgeS003G007082P04AtanP6) / (13 : Rat))) = q11EdgeS003G007082P04AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt59 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt60 : (-1301960238480075634066044324893226177737209095263938227467925863427642728090073998601242530117694797485932645402098817028940520037947686417801516999569184893587 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) = (-1301960238480075634066044324893226177737209095263938227467925863427642728090073998601242530117694797485932645402098817028940520037947686417801516999569184893587 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G007082P04AtanDown * q11EdgeS003G007082P04AtanH0) + (((-q11EdgeS003G007082P04AtanDown) * q11EdgeS003G007082P04AtanP6) / (13 : Rat))) + (q11EdgeS003G007082P04AtanUp - q11EdgeS003G007082P04AtanDown)) = q11EdgeS003G007082P04AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_f780c79b6c0e5d19 : q11EdgeS003G007082P04AtanShifted.lo = N3.frac (153697507219348384302922854442626536632729995120021691190831717035886457244142149270042478527520030042961936448448658841342180083656809575786788053123094649376199734791538723) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G007082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d4bdae7962f8806a : q11EdgeS003G007082P04AtanShifted.hi = N3.frac (153697507220439562409989532675260059000937575085778701894702624183025259418979372855121183251938596485053315366265145932652319260640095081028525514239867430933337129508632541) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G007082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G007082P04AtanShifted_exact : atanS q11EdgeS003G007082P04AtanReduced = q11EdgeS003G007082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G007082P04AtanReduced q11EdgeS003G007082P04AtanRatio q11EdgeS003G007082P04AtanIndex q11EdgeS003G007082P04AtanSeries q11EdgeS003G007082P04AtanShifted
    q11EdgeS003G007082P04AtanIndex_exact q11EdgeS003G007082P04AtanRatio_exact q11EdgeS003G007082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G007082P04AtanSeries.lo = N3.frac (-1301960238491517465790213292945492898582453122696857432528308673439828341139343348294639501838341146521152073648490284678520393295420461064146490311429978084717) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_55184c6fc991bc9e
  have hBridge9 : q11EdgeS003G007082P04AtanSeries.hi = N3.frac (-1301960238480075634066044324893226177737209095263938227467925863427642728090073998601242530117694797485932645402098817028940520037947686417801516999569184893587) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_961cde919cfbf818
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt12 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt13 : ((244978663126864154172 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) + (-1301960238491517465790213292945492898582453122696857432528308673439828341139343348294639501838341146521152073648490284678520393295420461064146490311429978084717 : Int) * 1000000000000000000000) * (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) = (153697507219348384302922854442626536632729995120021691190831717035886457244142149270042478527520030042961936448448658841342180083656809575786788053123094649376199734791538723 : Int) * 1000000000000000000000 * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G007082P04AtanSeries.lo) = N3.frac (153697507219348384302922854442626536632729995120021691190831717035886457244142149270042478527520030042961936448448658841342180083656809575786788053123094649376199734791538723) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt17 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt18 : ((244978663126864154174 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) + (-1301960238480075634066044324893226177737209095263938227467925863427642728090073998601242530117694797485932645402098817028940520037947686417801516999569184893587 : Int) * 1000000000000000000000) * (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) = (153697507220439562409989532675260059000937575085778701894702624183025259418979372855121183251938596485053315366265145932652319260640095081028525514239867430933337129508632541 : Int) * 1000000000000000000000 * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G007082P04AtanSeries.hi) = N3.frac (153697507220439562409989532675260059000937575085778701894702624183025259418979372855121183251938596485053315366265145932652319260640095081028525514239867430933337129508632541) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G007082P04AtanShifted.lo = N3.frac (153697507219348384302922854442626536632729995120021691190831717035886457244142149270042478527520030042961936448448658841342180083656809575786788053123094649376199734791538723) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f780c79b6c0e5d19
  have hBridge21 : q11EdgeS003G007082P04AtanShifted.hi = N3.frac (153697507220439562409989532675260059000937575085778701894702624183025259418979372855121183251938596485053315366265145932652319260640095081028525514239867430933337129508632541) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d4bdae7962f8806a
  have hInt22 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt23 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt24 : (153697507219348384302922854442626536632729995120021691190831717035886457244142149270042478527520030042961936448448658841342180083656809575786788053123094649376199734791538723 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) = (153697507219348384302922854442626536632729995120021691190831717035886457244142149270042478527520030042961936448448658841342180083656809575786788053123094649376199734791538723 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G007082P04AtanSeries.lo) = q11EdgeS003G007082P04AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt27 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt28 : (153697507220439562409989532675260059000937575085778701894702624183025259418979372855121183251938596485053315366265145932652319260640095081028525514239867430933337129508632541 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) = (153697507220439562409989532675260059000937575085778701894702624183025259418979372855121183251938596485053315366265145932652319260640095081028525514239867430933337129508632541 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G007082P04AtanSeries.hi) = q11EdgeS003G007082P04AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G007082P04AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_f2d7a32387bab72e : q11EdgeS003G007082P04AtanPositive.lo = N3.frac (1627946568045752509126392669468232129993634179832061802558203708637945290902920754268617735801898892090844902018185092098903774236262373796440995407192051349334733619117983779) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G007082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_df92d9ff09ddf2ab : q11EdgeS003G007082P04AtanPositive.hi = N3.frac (1627946568046843687239130496929045718151639610947572628793289948129853702825537780148922992328588557199271546370956208142477824593496657124706201765274570574356762687883671517) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G007082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G007082P04AtanPositive_exact : atanP q11EdgeS003G007082P04AtanMagnitude = q11EdgeS003G007082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G007082P04AtanMagnitude q11EdgeS003G007082P04AtanReduced q11EdgeS003G007082P04AtanShifted q11EdgeS003G007082P04AtanPositive
    q11EdgeS003G007082P04AtanReduced_exact q11EdgeS003G007082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G007082P04AtanMagnitude = N3.frac (8238680419657160294291) (1123293124350000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1123293124350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1123293124349999999999 rfl
  have hInt7 : (1 : Int) * 1123293124350000000000 < (8238680419657160294291 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7115387295307160294290 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G007082P04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G007082P04AtanShifted.lo = N3.frac (153697507219348384302922854442626536632729995120021691190831717035886457244142149270042478527520030042961936448448658841342180083656809575786788053123094649376199734791538723) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f780c79b6c0e5d19
  have hBridge24 : q11EdgeS003G007082P04AtanShifted.hi = N3.frac (153697507220439562409989532675260059000937575085778701894702624183025259418979372855121183251938596485053315366265145932652319260640095081028525514239867430933337129508632541) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d4bdae7962f8806a
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt32 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt33 : ((157079632679489661923 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) - (153697507220439562409989532675260059000937575085778701894702624183025259418979372855121183251938596485053315366265145932652319260640095081028525514239867430933337129508632541 : Int) * 100000000000000000000) * (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) = (1627946568045752509126392669468232129993634179832061802558203708637945290902920754268617735801898892090844902018185092098903774236262373796440995407192051349334733619117983779 : Int) * 100000000000000000000 * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G007082P04AtanShifted.hi) = N3.frac (1627946568045752509126392669468232129993634179832061802558203708637945290902920754268617735801898892090844902018185092098903774236262373796440995407192051349334733619117983779) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt42 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt43 : ((314159265358979323847 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) - (153697507219348384302922854442626536632729995120021691190831717035886457244142149270042478527520030042961936448448658841342180083656809575786788053123094649376199734791538723 : Int) * 200000000000000000000) * (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) = (1627946568046843687239130496929045718151639610947572628793289948129853702825537780148922992328588557199271546370956208142477824593496657124706201765274570574356762687883671517 : Int) * 200000000000000000000 * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G007082P04AtanShifted.lo) = N3.frac (1627946568046843687239130496929045718151639610947572628793289948129853702825537780148922992328588557199271546370956208142477824593496657124706201765274570574356762687883671517) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G007082P04AtanPositive.lo = N3.frac (1627946568045752509126392669468232129993634179832061802558203708637945290902920754268617735801898892090844902018185092098903774236262373796440995407192051349334733619117983779) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f2d7a32387bab72e
  have hBridge46 : q11EdgeS003G007082P04AtanPositive.hi = N3.frac (1627946568046843687239130496929045718151639610947572628793289948129853702825537780148922992328588557199271546370956208142477824593496657124706201765274570574356762687883671517) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_df92d9ff09ddf2ab
  have hInt47 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt48 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt49 : (1627946568045752509126392669468232129993634179832061802558203708637945290902920754268617735801898892090844902018185092098903774236262373796440995407192051349334733619117983779 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) = (1627946568045752509126392669468232129993634179832061802558203708637945290902920754268617735801898892090844902018185092098903774236262373796440995407192051349334733619117983779 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G007082P04AtanShifted.hi) = q11EdgeS003G007082P04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt52 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt53 : (1627946568046843687239130496929045718151639610947572628793289948129853702825537780148922992328588557199271546370956208142477824593496657124706201765274570574356762687883671517 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) = (1627946568046843687239130496929045718151639610947572628793289948129853702825537780148922992328588557199271546370956208142477824593496657124706201765274570574356762687883671517 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G007082P04AtanShifted.lo) = q11EdgeS003G007082P04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G007082P04AtanValue_exact : atanI q11EdgeS003G007082P04AtanArgument = q11EdgeS003G007082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G007082P04AtanArgument q11EdgeS003G007082P04AtanMagnitude q11EdgeS003G007082P04AtanPositive q11EdgeS003G007082P04AtanValue
    q11EdgeS003G007082P04AtanMagnitude_exact q11EdgeS003G007082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G007082P04AtanArgument = N3.frac (8238680419657160294291) (1123293124350000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1123293124350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1123293124349999999999 rfl
  have hInt7 : (0 : Int) * 1123293124350000000000 ≤ (8238680419657160294291 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8238680419657160294291 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G007082P04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G007082P04AtanPositive.lo = N3.frac (1627946568045752509126392669468232129993634179832061802558203708637945290902920754268617735801898892090844902018185092098903774236262373796440995407192051349334733619117983779) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f2d7a32387bab72e
  have hBridge10 : q11EdgeS003G007082P04AtanPositive.hi = N3.frac (1627946568046843687239130496929045718151639610947572628793289948129853702825537780148922992328588557199271546370956208142477824593496657124706201765274570574356762687883671517) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_df92d9ff09ddf2ab
  have hInt11 : 0 < ((330448150634765625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt12 : (1578115924079 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) ≤ (1627946568045752509126392669468232129993634179832061802558203708637945290902920754268617735801898892090844902018185092098903774236262373796440995407192051349334733619117983779 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 479658297626132169522803490327054945182880950257517118432265021140690778969206983214936226469896024249325238422381187860096251425556778733460874271410240251765938243453845504 rfl
  have hInt13 : (1627946568045752509126392669468232129993634179832061802558203708637945290902920754268617735801898892090844902018185092098903774236262373796440995407192051349334733619117983779 : Int) * 1099511627776 < ((1578115924079 : Int)+1) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 654571548009880988436766739623708161060185518696404831123695437904619581485012750052116860521029766203456997627818376744597527967592509959517460538308543748234061756546154495 rfl
  have hBridge14 : (rdn q11EdgeS003G007082P04AtanPositive.lo) = N3.frac (1578115924079) 1099511627776 := root129_rdn_cert (1578115924079 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((330448150634765625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt16 : ((1578115924081 : Int)-1) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) < (1627946568046843687239130496929045718151639610947572628793289948129853702825537780148922992328588557199271546370956208142477824593496657124706201765274570574356762687883671517 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 545191474920031322932214429284120890203762516793951996363097735839152294021339193377684811641461500401350779798474676331463631686063483040337986696476667108716702187957256191 rfl
  have hInt17 : (1627946568046843687239130496929045718151639610947572628793289948129853702825537780148922992328588557199271546370956208142477824593496657124706201765274570574356762687883671517 : Int) * 1099511627776 ≤ (1578115924081 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 589038370715981835027355800666642216039303952159969953192862723206158066432880539889368275349464290051431456251724888273230147707085805652640348113242116891283297812042743808 rfl
  have hBridge18 : (rup q11EdgeS003G007082P04AtanPositive.hi) = N3.frac (1578115924081) 1099511627776 := root129_rup_cert (1578115924081 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G007082P04AtanValue.lo = N3.frac (1578115924079) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G007082P04AtanValue.hi = N3.frac (1578115924081) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1578115924079 : Int) * 1099511627776 = (1578115924079 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G007082P04AtanPositive.lo) = q11EdgeS003G007082P04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1578115924081 : Int) * 1099511627776 = (1578115924081 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G007082P04AtanPositive.hi) = q11EdgeS003G007082P04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G007082P04 : EV := ⟨⟨((-547794230543 : Rat) / 1099511627776), ((-547794228779 : Rat) / 1099511627776)⟩, ⟨((548692960543 : Rat) / 1099511627776), ((548692961623 : Rat) / 1099511627776)⟩, ⟨((1578115924079 : Rat) / 1099511627776), ((1578115924081 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G007082P04AtU_exact : edge q11EdgeS003G007082P04U q11EdgeS003G007082Y = q11EdgeS003G007082P04 := by
  refine q11Edge082_exact q11EdgeS003G007082P04U q11EdgeS003G007082Y q11EdgeS003G007082P04LogArgument q11EdgeS003G007082P04AtanArgument q11EdgeS003G007082P04LogValue q11EdgeS003G007082P04AtanValue q11EdgeS003G007082P04
    q11EdgeS003G007082P04LogArgument_exact q11EdgeS003G007082P04AtanArgument_exact q11EdgeS003G007082P04LogValue_exact q11EdgeS003G007082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G007082P04U = N3.frac (8238680419657160294291) (5048122173231326045000) := rfl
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
  have hInt18 : (0 : Int) * 5048122173231326045000 ≤ (8238680419657160294291 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8238680419657160294291 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G007082P04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1009624434646265209 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1009624434646265208 rfl
  have hInt22 : (0 : Int) * 1009624434646265209 ≤ (224658624870000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 224658624870000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G007082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G007082P04LogValue.lo = N3.frac (548692960543) (549755813888) := rfl
  have hBridge25 : q11EdgeS003G007082P04LogValue.hi = N3.frac (548692961623) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (548692960543 : Int) * (1099511627776 : Int) = (548692960543 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G007082P04LogValue.lo) = N3.frac (548692960543) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (548692961623 : Int) * (1099511627776 : Int) = (548692961623 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G007082P04LogValue.hi) = N3.frac (548692961623) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G007082P04AtanValue.lo = N3.frac (1578115924079) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G007082P04AtanValue.hi = N3.frac (1578115924081) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((548692960543 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-550818667233 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G007082P04LogValue.lo) - (1 : Rat)) = N3.frac (-550818667233) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5048122173231326045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5550469027901693953532934225920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (8238680419657160294291 : Int) * (-550818667233 : Int) * (5550469027901693953532934225920000 : Int) = (-4538018968514170168086814678666803 : Int) * 5048122173231326045000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS003G007082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G007082P04LogValue.lo) - (1 : Rat))) = N3.frac (-4538018968514170168086814678666803) (5550469027901693953532934225920000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1009624434646265209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8672607856096396802395209728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (224658624870000000 : Int) * (1578115924079 : Int) * (8672607856096396802395209728 : Int) = (2769823073351855165974453125 : Int) * 1009624434646265209 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G007082Y * q11EdgeS003G007082P04AtanValue.lo) = N3.frac (2769823073351855165974453125) (8672607856096396802395209728) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5550469027901693953532934225920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8672607856096396802395209728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5550469027901693953532934225920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-4538018968514170168086814678666803 : Int) * 8672607856096396802395209728 + (2769823073351855165974453125 : Int) * 5550469027901693953532934225920000) * (5550469027901693953532934225920000 : Int) = (-2765332201568982861863164678666803 : Int) * 5550469027901693953532934225920000 * 8672607856096396802395209728 := rfl
  have hBridge57 : ((q11EdgeS003G007082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G007082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G007082Y * q11EdgeS003G007082P04AtanValue.lo)) = N3.frac (-2765332201568982861863164678666803) (5550469027901693953532934225920000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((548692961623 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-550818666153 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G007082P04LogValue.hi) - (1 : Rat)) = N3.frac (-550818666153) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5048122173231326045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5550469027901693953532934225920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (8238680419657160294291 : Int) * (-550818666153 : Int) * (5550469027901693953532934225920000 : Int) = (-4538018959616395314857081560832523 : Int) * 5048122173231326045000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS003G007082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G007082P04LogValue.hi) - (1 : Rat))) = N3.frac (-4538018959616395314857081560832523) (5550469027901693953532934225920000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1009624434646265209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8672607856096396802395209728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (224658624870000000 : Int) * (1578115924081 : Int) * (8672607856096396802395209728 : Int) = (2769823073355365456988046875 : Int) * 1009624434646265209 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G007082Y * q11EdgeS003G007082P04AtanValue.hi) = N3.frac (2769823073355365456988046875) (8672607856096396802395209728) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5550469027901693953532934225920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8672607856096396802395209728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5550469027901693953532934225920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-4538018959616395314857081560832523 : Int) * 8672607856096396802395209728 + (2769823073355365456988046875 : Int) * 5550469027901693953532934225920000) * (5550469027901693953532934225920000 : Int) = (-2765332192668961422384731560832523 : Int) * 5550469027901693953532934225920000 * 8672607856096396802395209728 := rfl
  have hBridge77 : ((q11EdgeS003G007082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G007082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G007082Y * q11EdgeS003G007082P04AtanValue.hi)) = N3.frac (-2765332192668961422384731560832523) (5550469027901693953532934225920000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5550469027901693953532934225920000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-547794230543 : Int) * 5550469027901693953532934225920000 ≤ (-2765332201568982861863164678666803 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3659549522034152681191178210639872 rfl
  have hInt80 : (-2765332201568982861863164678666803 : Int) * 1099511627776 < ((-547794230543 : Int)+1) * 5550469027901693953532934225920000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1890919505867541272341756015280127 rfl
  have hBridge81 : (rdn ((q11EdgeS003G007082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G007082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G007082Y * q11EdgeS003G007082P04AtanValue.lo))) = N3.frac (-547794230543) 1099511627776 := root129_rdn_cert (-547794230543 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5550469027901693953532934225920000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-547794228779 : Int)-1) * 5550469027901693953532934225920000 < (-2765332192668961422384731560832523 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3859713493578378438544156526641151 rfl
  have hInt84 : (-2765332192668961422384731560832523 : Int) * 1099511627776 ≤ (-547794228779 : Int) * 5550469027901693953532934225920000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1690755534323315514988777699278848 rfl
  have hBridge85 : (rup ((q11EdgeS003G007082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G007082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G007082Y * q11EdgeS003G007082P04AtanValue.hi))) = N3.frac (-547794228779) 1099511627776 := root129_rup_cert (-547794228779 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G007082P04.g.lo = N3.frac (-547794230543) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-547794230543 : Int) * 1099511627776 = (-547794230543 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G007082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G007082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G007082Y * q11EdgeS003G007082P04AtanValue.lo))) = q11EdgeS003G007082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G007082P04.g.hi = N3.frac (-547794228779) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-547794228779 : Int) * 1099511627776 = (-547794228779 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G007082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G007082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G007082Y * q11EdgeS003G007082P04AtanValue.hi))) = q11EdgeS003G007082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G007082P04.l.lo = N3.frac (548692960543) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (548692960543 : Int) * 1099511627776 = (548692960543 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G007082P04LogValue.lo) = q11EdgeS003G007082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G007082P04.l.hi = N3.frac (548692961623) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (548692961623 : Int) * 1099511627776 = (548692961623 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G007082P04LogValue.hi) = q11EdgeS003G007082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G007082P04.a.lo = N3.frac (1578115924079) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1578115924079 : Int) * 1099511627776 = (1578115924079 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G007082P04AtanValue.lo = q11EdgeS003G007082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G007082P04.a.hi = N3.frac (1578115924081) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1578115924081 : Int) * 1099511627776 = (1578115924081 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G007082P04AtanValue.hi = q11EdgeS003G007082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G007082P04_exact : edge (q11EdgeS003G007082X - pinnedEdge 4) q11EdgeS003G007082Y = q11EdgeS003G007082P04 := by
  rw [q11EdgeS003G007082P04U_exact]
  exact q11EdgeS003G007082P04AtU_exact

end Li2Lean.P0.Q11Data
end
