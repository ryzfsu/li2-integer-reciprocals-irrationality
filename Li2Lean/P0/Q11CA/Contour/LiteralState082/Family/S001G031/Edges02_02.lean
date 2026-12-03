/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G031.Coordinates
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
def q11EdgeS001G031082P02U : Rat := ((380888131598484547909 : Rat) / 200602689021094205000)
def q11EdgeS001G031082P02LogArgument : Rat := ((145707881091688507217161690243840116272281 : Rat) / 40241438842493829491079455484582025000000)
def q11EdgeS001G031082P02AtanArgument : Rat := ((380888131598484547909 : Rat) / 25141843590000000000)
theorem q11EdgeS001G031082P02U_exact : q11EdgeS001G031082X - pinnedEdge 2 = q11EdgeS001G031082P02U := by
  have hBridge1 : q11EdgeS001G031082X = N3.frac (481189476109031650409) (200602689021094205000) := rfl
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200602689021094205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (200602689021094205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((481189476109031650409 : Int) * 32 - (16 : Int) * 200602689021094205000) * (200602689021094205000 : Int) = (380888131598484547909 : Int) * 200602689021094205000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G031082X - pinnedEdge 2) = N3.frac (380888131598484547909) (200602689021094205000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G031082P02U = N3.frac (380888131598484547909) (200602689021094205000) := rfl
  have hInt9 : (200602689021094205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (200602689021094205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (380888131598484547909 : Int) * 200602689021094205000 = (380888131598484547909 : Int) * 200602689021094205000 := rfl
  have hBridge12 : (q11EdgeS001G031082X - pinnedEdge 2) = q11EdgeS001G031082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G031082P02LogArgument_exact : q11EdgeS001G031082P02U ^ 2 + q11EdgeS001G031082Y ^ 2 = q11EdgeS001G031082P02LogArgument := by
  have hBridge1 : q11EdgeS001G031082P02U = N3.frac (380888131598484547909) (200602689021094205000) := rfl
  have hInt2 : (200602689021094205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (200602689021094205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40241438842493829491079455484582025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (380888131598484547909 : Int) * (380888131598484547909 : Int) * (40241438842493829491079455484582025000000 : Int) = (145075768792584483129061690243840116272281 : Int) * 200602689021094205000 * 200602689021094205000 := rfl
  have hBridge6 : (q11EdgeS001G031082P02U * q11EdgeS001G031082P02U) = N3.frac (145075768792584483129061690243840116272281) (40241438842493829491079455484582025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082P02U ^ 2) = (q11EdgeS001G031082P02U * q11EdgeS001G031082P02U) := pow_two q11EdgeS001G031082P02U
  have hBridge8 : (q11EdgeS001G031082P02U ^ 2) = N3.frac (145075768792584483129061690243840116272281) (40241438842493829491079455484582025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G031082Y = N3.frac (5028368718000000) (40120537804218841) := rfl
  have hInt10 : (40120537804218841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (40120537804218841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1609657553699753179643178219383281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5028368718000000 : Int) * (5028368718000000 : Int) * (1609657553699753179643178219383281 : Int) = (25284491964160963524000000000000 : Int) * 40120537804218841 * 40120537804218841 := rfl
  have hBridge14 : (q11EdgeS001G031082Y * q11EdgeS001G031082Y) = N3.frac (25284491964160963524000000000000) (1609657553699753179643178219383281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G031082Y ^ 2) = (q11EdgeS001G031082Y * q11EdgeS001G031082Y) := pow_two q11EdgeS001G031082Y
  have hBridge16 : (q11EdgeS001G031082Y ^ 2) = N3.frac (25284491964160963524000000000000) (1609657553699753179643178219383281) := hBridge15.trans hBridge14
  have hInt17 : (40241438842493829491079455484582025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1609657553699753179643178219383281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (40241438842493829491079455484582025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((145075768792584483129061690243840116272281 : Int) * 1609657553699753179643178219383281 + (25284491964160963524000000000000 : Int) * 40241438842493829491079455484582025000000) * (40241438842493829491079455484582025000000 : Int) = (145707881091688507217161690243840116272281 : Int) * 40241438842493829491079455484582025000000 * 1609657553699753179643178219383281 := rfl
  have hBridge21 : ((q11EdgeS001G031082P02U ^ 2) + (q11EdgeS001G031082Y ^ 2)) = N3.frac (145707881091688507217161690243840116272281) (40241438842493829491079455484582025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G031082P02LogArgument = N3.frac (145707881091688507217161690243840116272281) (40241438842493829491079455484582025000000) := rfl
  have hInt23 : (40241438842493829491079455484582025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (40241438842493829491079455484582025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (145707881091688507217161690243840116272281 : Int) * 40241438842493829491079455484582025000000 = (145707881091688507217161690243840116272281 : Int) * 40241438842493829491079455484582025000000 := rfl
  have hBridge26 : ((q11EdgeS001G031082P02U ^ 2) + (q11EdgeS001G031082Y ^ 2)) = q11EdgeS001G031082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G031082P02AtanArgument_exact : q11EdgeS001G031082P02U / q11EdgeS001G031082Y = q11EdgeS001G031082P02AtanArgument := by
  have hBridge1 : q11EdgeS001G031082P02U = N3.frac (380888131598484547909) (200602689021094205000) := rfl
  have hBridge2 : q11EdgeS001G031082Y = N3.frac (5028368718000000) (40120537804218841) := rfl
  have hInt3 : (200602689021094205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40120537804218841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (25141843590000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5028368718000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (380888131598484547909 : Int) * 40120537804218841 * (25141843590000000000 : Int) = (380888131598484547909 : Int) * 200602689021094205000 * (5028368718000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G031082P02U / q11EdgeS001G031082Y) = N3.frac (380888131598484547909) (25141843590000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G031082P02AtanArgument = N3.frac (380888131598484547909) (25141843590000000000) := rfl
  have hInt10 : (25141843590000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (25141843590000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (380888131598484547909 : Int) * 25141843590000000000 = (380888131598484547909 : Int) * 25141843590000000000 := rfl
  have hBridge13 : (q11EdgeS001G031082P02U / q11EdgeS001G031082Y) = q11EdgeS001G031082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G031082P02LogK : Int := 2
def q11EdgeS001G031082P02LogDown : Rat := ((995289396497 : Rat) / 1099511627776)
def q11EdgeS001G031082P02LogUp : Rat := ((497644698249 : Rat) / 549755813888)
def q11EdgeS001G031082P02LogY : Rat := ((-104222231279 : Rat) / 2094801024273)
theorem q11EdgeS001G031082P02LogK_exact : logRed q11EdgeS001G031082P02LogArgument = q11EdgeS001G031082P02LogK := by
  have hBridge1 : q11EdgeS001G031082P02LogArgument = N3.frac (145707881091688507217161690243840116272281) (40241438842493829491079455484582025000000) := rfl
  have hInt2 : (40241438842493829491079455484582025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-19375393545314549104113596364743856465879 : Int) * 145707881091688507217161690243840116272281 + (70155233510790792317081717227296619982254 : Int) * 40241438842493829491079455484582025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G031082P02LogArgument.num = (145707881091688507217161690243840116272281 : Int) ∧ q11EdgeS001G031082P02LogArgument.den = (40241438842493829491079455484582025000000 : Nat) := N3.canonical hInt2 (-19375393545314549104113596364743856465879) (70155233510790792317081717227296619982254) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 136 ≤ 145707881091688507217161690243840116272281 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (145707881091688507217161690243840116272281 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 145707881091688507217161690243840116272281 = 136 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 134 ≤ 40241438842493829491079455484582025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (40241438842493829491079455484582025000000 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 40241438842493829491079455484582025000000 = 134 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (40241438842493829491079455484582025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (160965755369975317964317821938328100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (145707881091688507217161690243840116272281 : Int) * 1 * (160965755369975317964317821938328100000000 : Int) = (145707881091688507217161690243840116272281 : Int) * 40241438842493829491079455484582025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS001G031082P02LogArgument / pow2z (2 : Int)) = N3.frac (145707881091688507217161690243840116272281) (160965755369975317964317821938328100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (160965755369975317964317821938328100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 160965755369975317964317821938328099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (145707881091688507217161690243840116272281 : Int) * 3 ≤ (4 : Int) * 160965755369975317964317821938328100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 206739378204835750205786217021792051183157 rfl
  have hBridge42 : (q11EdgeS001G031082P02LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (160965755369975317964317821938328100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 160965755369975317964317821938328099999999 rfl
  have hInt45 : (2 : Int) * 160965755369975317964317821938328100000000 ≤ (145707881091688507217161690243840116272281 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 115192132535114885722849426854864148816843 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G031082P02LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (136 : Int) - 134 = 2 := rfl
  have he : (Nat.log2 q11EdgeS001G031082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G031082P02LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 145707881091688507217161690243840116272281 : Int) - (Nat.log2 40241438842493829491079455484582025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G031082P02LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS001G031082P02LogDown_exact : rdn (q11EdgeS001G031082P02LogArgument / pow2z q11EdgeS001G031082P02LogK) = q11EdgeS001G031082P02LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G031082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G031082P02LogK]
  have hBridge8 : pow2z q11EdgeS001G031082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G031082P02LogArgument = N3.frac (145707881091688507217161690243840116272281) (40241438842493829491079455484582025000000) := rfl
  have hInt10 : (40241438842493829491079455484582025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (160965755369975317964317821938328100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (145707881091688507217161690243840116272281 : Int) * 1 * (160965755369975317964317821938328100000000 : Int) = (145707881091688507217161690243840116272281 : Int) * 40241438842493829491079455484582025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G031082P02LogArgument / pow2z q11EdgeS001G031082P02LogK) = N3.frac (145707881091688507217161690243840116272281) (160965755369975317964317821938328100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (160965755369975317964317821938328100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (995289396497 : Int) * 160965755369975317964317821938328100000000 ≤ (145707881091688507217161690243840116272281 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 47811304201406385292063197448121838477056 rfl
  have hInt18 : (145707881091688507217161690243840116272281 : Int) * 1099511627776 < ((995289396497 : Int)+1) * 160965755369975317964317821938328100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 113154451168568932672254624490206261522943 rfl
  have hBridge19 : (rdn (q11EdgeS001G031082P02LogArgument / pow2z q11EdgeS001G031082P02LogK)) = N3.frac (995289396497) 1099511627776 := root129_rdn_cert (995289396497 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G031082P02LogDown = N3.frac (995289396497) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (995289396497 : Int) * 1099511627776 = (995289396497 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G031082P02LogArgument / pow2z q11EdgeS001G031082P02LogK)) = q11EdgeS001G031082P02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G031082P02LogUp_exact : rup (q11EdgeS001G031082P02LogArgument / pow2z q11EdgeS001G031082P02LogK) = q11EdgeS001G031082P02LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G031082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G031082P02LogK]
  have hBridge8 : pow2z q11EdgeS001G031082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G031082P02LogArgument = N3.frac (145707881091688507217161690243840116272281) (40241438842493829491079455484582025000000) := rfl
  have hInt10 : (40241438842493829491079455484582025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (160965755369975317964317821938328100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (145707881091688507217161690243840116272281 : Int) * 1 * (160965755369975317964317821938328100000000 : Int) = (145707881091688507217161690243840116272281 : Int) * 40241438842493829491079455484582025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G031082P02LogArgument / pow2z q11EdgeS001G031082P02LogK) = N3.frac (145707881091688507217161690243840116272281) (160965755369975317964317821938328100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (160965755369975317964317821938328100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((995289396498 : Int)-1) * 160965755369975317964317821938328100000000 < (145707881091688507217161690243840116272281 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 47811304201406385292063197448121838477055 rfl
  have hInt18 : (145707881091688507217161690243840116272281 : Int) * 1099511627776 ≤ (995289396498 : Int) * 160965755369975317964317821938328100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 113154451168568932672254624490206261522944 rfl
  have hBridge19 : (rup (q11EdgeS001G031082P02LogArgument / pow2z q11EdgeS001G031082P02LogK)) = N3.frac (995289396498) 1099511627776 := root129_rup_cert (995289396498 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G031082P02LogUp = N3.frac (497644698249) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (995289396498 : Int) * 549755813888 = (497644698249 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G031082P02LogArgument / pow2z q11EdgeS001G031082P02LogK)) = q11EdgeS001G031082P02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G031082P02LogY_exact : logCoordinate q11EdgeS001G031082P02LogDown = q11EdgeS001G031082P02LogY := by
  have hBridge1 : q11EdgeS001G031082P02LogDown = N3.frac (995289396497) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((995289396497 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-104222231279 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G031082P02LogDown - (1 : Rat)) = N3.frac (-104222231279) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((995289396497 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2094801024273 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G031082P02LogDown + (1 : Rat)) = N3.frac (2094801024273) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2094801024273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2094801024273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-104222231279 : Int) * 1099511627776 * (2094801024273 : Int) = (-104222231279 : Int) * 1099511627776 * (2094801024273 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G031082P02LogDown - (1 : Rat)) / (q11EdgeS001G031082P02LogDown + (1 : Rat))) = N3.frac (-104222231279) (2094801024273) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G031082P02LogDown = ((q11EdgeS001G031082P02LogDown - (1 : Rat)) / (q11EdgeS001G031082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G031082P02LogDown = N3.frac (-104222231279) (2094801024273) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G031082P02LogY = N3.frac (-104222231279) (2094801024273) := rfl
  have hInt23 : (2094801024273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2094801024273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-104222231279 : Int) * 2094801024273 = (-104222231279 : Int) * 2094801024273 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G031082P02LogDown = q11EdgeS001G031082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G031082P02LogH0 : Rat := ((69663409048814571411175748597395845291818308943099574759913673968516435485107475117746820624322045989876213288167437996462892 : Rat) / 69605890807546635679399138551742171249616045138621562454675167714539230366186808926653787187210280783182968201788746758544985)
def q11EdgeS001G031082P02LogH1 : Rat := ((5295230441969853203780211024761135619638336962580260409626776039219084033581500185063881818796922227 : Rat) / 15862091133342150250040973606700491643137907757548538267456756989616988405563302165858173195818001465)
def q11EdgeS001G031082P02LogH2 : Rat := ((724225076917537568467712431421957284981125380765178660859224073177092029792 : Rat) / 3614721860512022520084324849324239969280838008033458932350261135784667778585)
def q11EdgeS001G031082P02LogH3 : Rat := ((23580787502452650584721510169973178855560647529215 : Rat) / 164747687036021208074837374622123090626470988943973)
def q11EdgeS001G031082P02LogH4 : Rat := ((597134137107188513342548 : Rat) / 5363344960471923254107091)
def q11EdgeS001G031082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G031082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G031082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G031082P02LogP1 : Rat := ((10862273492773365975841 : Rat) / 4388191331295209935178529)
def q11EdgeS001G031082P02LogP2 : Rat := ((117988985431806899542582908346132502195657281 : Rat) / 19256223160054426917838134696092309294003102603841)
def q11EdgeS001G031082P02LogP3 : Rat := ((1281628628895138925421064126165086926766274506881926820232961748321 : Rat) / 84499991544436890079893308166021194087084524863119819197798312265096129889)
def q11EdgeS001G031082P02LogP4 : Rat := ((13921400683227140772509841760794692720237349247882116859843172068932988452375895608312961 : Rat) / 370802130389816499351607175221569934514912129397238556901586527030007521169012258422658594187953281)
def q11EdgeS001G031082P02LogP5 : Rat := ((151218061623695197852643578311983147949433011914856151517744247949411010583896030820045159972399111395493175201 : Rat) / 1627150694202388886011927914196570237004011444798945615823575349171046943625146182700997622558162407918562893028827846303649)
def q11EdgeS001G031082P02LogP6 : Rat := ((1642571942403633730514859172437935922584649312510322475006521419760024610820846207061996296485921155961364036663030914620776946319041 : Rat) / 7140248571009905920049474921843863278159096989774006490497911755202009846353666348157945841120451677160299503886151301708818271829852818125559152321)
theorem q11EdgeS001G031082P02LogH6_exact : hsum (q11EdgeS001G031082P02LogY ^ 2) 6 0 = q11EdgeS001G031082P02LogH6 := by
  have hBridge1 : q11EdgeS001G031082P02LogY = N3.frac (-104222231279) (2094801024273) := rfl
  have hInt2 : (2094801024273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2094801024273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4388191331295209935178529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-104222231279 : Int) * (-104222231279 : Int) * (4388191331295209935178529 : Int) = (10862273492773365975841 : Int) * 2094801024273 * 2094801024273 := rfl
  have hBridge6 : (q11EdgeS001G031082P02LogY * q11EdgeS001G031082P02LogY) = N3.frac (10862273492773365975841) (4388191331295209935178529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082P02LogY ^ 2) = (q11EdgeS001G031082P02LogY * q11EdgeS001G031082P02LogY) := pow_two q11EdgeS001G031082P02LogY
  have hBridge8 : (q11EdgeS001G031082P02LogY ^ 2) = N3.frac (10862273492773365975841) (4388191331295209935178529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G031082P02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G031082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G031082P02LogH5_exact : hsum (q11EdgeS001G031082P02LogY ^ 2) 5 1 = q11EdgeS001G031082P02LogH5 := by
  have hBridge1 : q11EdgeS001G031082P02LogY = N3.frac (-104222231279) (2094801024273) := rfl
  have hInt2 : (2094801024273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2094801024273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4388191331295209935178529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-104222231279 : Int) * (-104222231279 : Int) * (4388191331295209935178529 : Int) = (10862273492773365975841 : Int) * 2094801024273 * 2094801024273 := rfl
  have hBridge6 : (q11EdgeS001G031082P02LogY * q11EdgeS001G031082P02LogY) = N3.frac (10862273492773365975841) (4388191331295209935178529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082P02LogY ^ 2) = (q11EdgeS001G031082P02LogY * q11EdgeS001G031082P02LogY) := pow_two q11EdgeS001G031082P02LogY
  have hBridge8 : (q11EdgeS001G031082P02LogY ^ 2) = N3.frac (10862273492773365975841) (4388191331295209935178529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G031082P02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G031082P02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4388191331295209935178529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10862273492773365975841 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4388191331295209935178529 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G031082P02LogY ^ 2) * q11EdgeS001G031082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G031082P02LogY ^ 2) * q11EdgeS001G031082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G031082P02LogY ^ 2) * q11EdgeS001G031082P02LogH6)) = q11EdgeS001G031082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G031082P02LogY ^ 2) 5 0 q11EdgeS001G031082P02LogH6 q11EdgeS001G031082P02LogH5 q11EdgeS001G031082P02LogH6_exact hBridge32
theorem q11EdgeS001G031082P02LogH4_exact : hsum (q11EdgeS001G031082P02LogY ^ 2) 4 2 = q11EdgeS001G031082P02LogH4 := by
  have hBridge1 : q11EdgeS001G031082P02LogY = N3.frac (-104222231279) (2094801024273) := rfl
  have hInt2 : (2094801024273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2094801024273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4388191331295209935178529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-104222231279 : Int) * (-104222231279 : Int) * (4388191331295209935178529 : Int) = (10862273492773365975841 : Int) * 2094801024273 * 2094801024273 := rfl
  have hBridge6 : (q11EdgeS001G031082P02LogY * q11EdgeS001G031082P02LogY) = N3.frac (10862273492773365975841) (4388191331295209935178529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082P02LogY ^ 2) = (q11EdgeS001G031082P02LogY * q11EdgeS001G031082P02LogY) := pow_two q11EdgeS001G031082P02LogY
  have hBridge8 : (q11EdgeS001G031082P02LogY ^ 2) = N3.frac (10862273492773365975841) (4388191331295209935178529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G031082P02LogH4 = N3.frac (597134137107188513342548) (5363344960471923254107091) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G031082P02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4388191331295209935178529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (48270104644247309286963819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10862273492773365975841 : Int) * (1 : Int) * (48270104644247309286963819 : Int) = (10862273492773365975841 : Int) * 4388191331295209935178529 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G031082P02LogY ^ 2) * q11EdgeS001G031082P02LogH5) = N3.frac (10862273492773365975841) (48270104644247309286963819) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (48270104644247309286963819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5363344960471923254107091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 48270104644247309286963819 + (10862273492773365975841 : Int) * 9) * (5363344960471923254107091 : Int) = (597134137107188513342548 : Int) * 9 * 48270104644247309286963819 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G031082P02LogY ^ 2) * q11EdgeS001G031082P02LogH5)) = N3.frac (597134137107188513342548) (5363344960471923254107091) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5363344960471923254107091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5363344960471923254107091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (597134137107188513342548 : Int) * 5363344960471923254107091 = (597134137107188513342548 : Int) * 5363344960471923254107091 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G031082P02LogY ^ 2) * q11EdgeS001G031082P02LogH5)) = q11EdgeS001G031082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G031082P02LogY ^ 2) 4 1 q11EdgeS001G031082P02LogH5 q11EdgeS001G031082P02LogH4 q11EdgeS001G031082P02LogH5_exact hBridge32
theorem q11EdgeS001G031082P02LogH3_exact : hsum (q11EdgeS001G031082P02LogY ^ 2) 3 3 = q11EdgeS001G031082P02LogH3 := by
  have hBridge1 : q11EdgeS001G031082P02LogY = N3.frac (-104222231279) (2094801024273) := rfl
  have hInt2 : (2094801024273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2094801024273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4388191331295209935178529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-104222231279 : Int) * (-104222231279 : Int) * (4388191331295209935178529 : Int) = (10862273492773365975841 : Int) * 2094801024273 * 2094801024273 := rfl
  have hBridge6 : (q11EdgeS001G031082P02LogY * q11EdgeS001G031082P02LogY) = N3.frac (10862273492773365975841) (4388191331295209935178529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082P02LogY ^ 2) = (q11EdgeS001G031082P02LogY * q11EdgeS001G031082P02LogY) := pow_two q11EdgeS001G031082P02LogY
  have hBridge8 : (q11EdgeS001G031082P02LogY ^ 2) = N3.frac (10862273492773365975841) (4388191331295209935178529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G031082P02LogH3 = N3.frac (23580787502452650584721510169973178855560647529215) (164747687036021208074837374622123090626470988943973) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G031082P02LogH4 = N3.frac (597134137107188513342548) (5363344960471923254107091) := rfl
  have hInt19 : (4388191331295209935178529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5363344960471923254107091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (23535383862288744010691053517446155803781569849139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10862273492773365975841 : Int) * (597134137107188513342548 : Int) * (23535383862288744010691053517446155803781569849139 : Int) = (6486234309129510575779521789574721682725382868 : Int) * 4388191331295209935178529 * 5363344960471923254107091 := rfl
  have hBridge23 : ((q11EdgeS001G031082P02LogY ^ 2) * q11EdgeS001G031082P02LogH4) = N3.frac (6486234309129510575779521789574721682725382868) (23535383862288744010691053517446155803781569849139) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (23535383862288744010691053517446155803781569849139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (164747687036021208074837374622123090626470988943973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 23535383862288744010691053517446155803781569849139 + (6486234309129510575779521789574721682725382868 : Int) * 7) * (164747687036021208074837374622123090626470988943973 : Int) = (23580787502452650584721510169973178855560647529215 : Int) * 7 * 23535383862288744010691053517446155803781569849139 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G031082P02LogY ^ 2) * q11EdgeS001G031082P02LogH4)) = N3.frac (23580787502452650584721510169973178855560647529215) (164747687036021208074837374622123090626470988943973) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (164747687036021208074837374622123090626470988943973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (164747687036021208074837374622123090626470988943973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (23580787502452650584721510169973178855560647529215 : Int) * 164747687036021208074837374622123090626470988943973 = (23580787502452650584721510169973178855560647529215 : Int) * 164747687036021208074837374622123090626470988943973 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G031082P02LogY ^ 2) * q11EdgeS001G031082P02LogH4)) = q11EdgeS001G031082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G031082P02LogY ^ 2) 3 2 q11EdgeS001G031082P02LogH4 q11EdgeS001G031082P02LogH3 q11EdgeS001G031082P02LogH4_exact hBridge32
theorem q11EdgeS001G031082P02LogH2_exact : hsum (q11EdgeS001G031082P02LogY ^ 2) 2 4 = q11EdgeS001G031082P02LogH2 := by
  have hBridge1 : q11EdgeS001G031082P02LogY = N3.frac (-104222231279) (2094801024273) := rfl
  have hInt2 : (2094801024273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2094801024273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4388191331295209935178529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-104222231279 : Int) * (-104222231279 : Int) * (4388191331295209935178529 : Int) = (10862273492773365975841 : Int) * 2094801024273 * 2094801024273 := rfl
  have hBridge6 : (q11EdgeS001G031082P02LogY * q11EdgeS001G031082P02LogY) = N3.frac (10862273492773365975841) (4388191331295209935178529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082P02LogY ^ 2) = (q11EdgeS001G031082P02LogY * q11EdgeS001G031082P02LogY) := pow_two q11EdgeS001G031082P02LogY
  have hBridge8 : (q11EdgeS001G031082P02LogY ^ 2) = N3.frac (10862273492773365975841) (4388191331295209935178529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G031082P02LogH2 = N3.frac (724225076917537568467712431421957284981125380765178660859224073177092029792) (3614721860512022520084324849324239969280838008033458932350261135784667778585) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G031082P02LogH3 = N3.frac (23580787502452650584721510169973178855560647529215) (164747687036021208074837374622123090626470988943973) := rfl
  have hInt19 : (4388191331295209935178529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (164747687036021208074837374622123090626470988943973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (722944372102404504016864969864847993856167601606691786470052227156933555717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10862273492773365975841 : Int) * (23580787502452650584721510169973178855560647529215 : Int) * (722944372102404504016864969864847993856167601606691786470052227156933555717 : Int) = (256140963026612890169492311421858224991555831697374877834369204031694815 : Int) * 4388191331295209935178529 * 164747687036021208074837374622123090626470988943973 := rfl
  have hBridge23 : ((q11EdgeS001G031082P02LogY ^ 2) * q11EdgeS001G031082P02LogH3) = N3.frac (256140963026612890169492311421858224991555831697374877834369204031694815) (722944372102404504016864969864847993856167601606691786470052227156933555717) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (722944372102404504016864969864847993856167601606691786470052227156933555717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3614721860512022520084324849324239969280838008033458932350261135784667778585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 722944372102404504016864969864847993856167601606691786470052227156933555717 + (256140963026612890169492311421858224991555831697374877834369204031694815 : Int) * 5) * (3614721860512022520084324849324239969280838008033458932350261135784667778585 : Int) = (724225076917537568467712431421957284981125380765178660859224073177092029792 : Int) * 5 * 722944372102404504016864969864847993856167601606691786470052227156933555717 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G031082P02LogY ^ 2) * q11EdgeS001G031082P02LogH3)) = N3.frac (724225076917537568467712431421957284981125380765178660859224073177092029792) (3614721860512022520084324849324239969280838008033458932350261135784667778585) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3614721860512022520084324849324239969280838008033458932350261135784667778585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3614721860512022520084324849324239969280838008033458932350261135784667778585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (724225076917537568467712431421957284981125380765178660859224073177092029792 : Int) * 3614721860512022520084324849324239969280838008033458932350261135784667778585 = (724225076917537568467712431421957284981125380765178660859224073177092029792 : Int) * 3614721860512022520084324849324239969280838008033458932350261135784667778585 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G031082P02LogY ^ 2) * q11EdgeS001G031082P02LogH3)) = q11EdgeS001G031082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G031082P02LogY ^ 2) 2 3 q11EdgeS001G031082P02LogH3 q11EdgeS001G031082P02LogH2 q11EdgeS001G031082P02LogH3_exact hBridge32
theorem q11EdgeS001G031082P02LogH1_exact : hsum (q11EdgeS001G031082P02LogY ^ 2) 1 5 = q11EdgeS001G031082P02LogH1 := by
  have hBridge1 : q11EdgeS001G031082P02LogY = N3.frac (-104222231279) (2094801024273) := rfl
  have hInt2 : (2094801024273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2094801024273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4388191331295209935178529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-104222231279 : Int) * (-104222231279 : Int) * (4388191331295209935178529 : Int) = (10862273492773365975841 : Int) * 2094801024273 * 2094801024273 := rfl
  have hBridge6 : (q11EdgeS001G031082P02LogY * q11EdgeS001G031082P02LogY) = N3.frac (10862273492773365975841) (4388191331295209935178529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082P02LogY ^ 2) = (q11EdgeS001G031082P02LogY * q11EdgeS001G031082P02LogY) := pow_two q11EdgeS001G031082P02LogY
  have hBridge8 : (q11EdgeS001G031082P02LogY ^ 2) = N3.frac (10862273492773365975841) (4388191331295209935178529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G031082P02LogH1 = N3.frac (5295230441969853203780211024761135619638336962580260409626776039219084033581500185063881818796922227) (15862091133342150250040973606700491643137907757548538267456756989616988405563302165858173195818001465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G031082P02LogH2 = N3.frac (724225076917537568467712431421957284981125380765178660859224073177092029792) (3614721860512022520084324849324239969280838008033458932350261135784667778585) := rfl
  have hInt19 : (4388191331295209935178529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3614721860512022520084324849324239969280838008033458932350261135784667778585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (15862091133342150250040973606700491643137907757548538267456756989616988405563302165858173195818001465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10862273492773365975841 : Int) * (724225076917537568467712431421957284981125380765178660859224073177092029792 : Int) * (15862091133342150250040973606700491643137907757548538267456756989616988405563302165858173195818001465 : Int) = (7866730855803120433219822527638405259034376730747653807857042680087898393732796444490753524255072 : Int) * 4388191331295209935178529 * 3614721860512022520084324849324239969280838008033458932350261135784667778585 := rfl
  have hBridge23 : ((q11EdgeS001G031082P02LogY ^ 2) * q11EdgeS001G031082P02LogH2) = N3.frac (7866730855803120433219822527638405259034376730747653807857042680087898393732796444490753524255072) (15862091133342150250040973606700491643137907757548538267456756989616988405563302165858173195818001465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (15862091133342150250040973606700491643137907757548538267456756989616988405563302165858173195818001465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (15862091133342150250040973606700491643137907757548538267456756989616988405563302165858173195818001465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 15862091133342150250040973606700491643137907757548538267456756989616988405563302165858173195818001465 + (7866730855803120433219822527638405259034376730747653807857042680087898393732796444490753524255072 : Int) * 3) * (15862091133342150250040973606700491643137907757548538267456756989616988405563302165858173195818001465 : Int) = (5295230441969853203780211024761135619638336962580260409626776039219084033581500185063881818796922227 : Int) * 3 * 15862091133342150250040973606700491643137907757548538267456756989616988405563302165858173195818001465 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G031082P02LogY ^ 2) * q11EdgeS001G031082P02LogH2)) = N3.frac (5295230441969853203780211024761135619638336962580260409626776039219084033581500185063881818796922227) (15862091133342150250040973606700491643137907757548538267456756989616988405563302165858173195818001465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (15862091133342150250040973606700491643137907757548538267456756989616988405563302165858173195818001465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (15862091133342150250040973606700491643137907757548538267456756989616988405563302165858173195818001465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5295230441969853203780211024761135619638336962580260409626776039219084033581500185063881818796922227 : Int) * 15862091133342150250040973606700491643137907757548538267456756989616988405563302165858173195818001465 = (5295230441969853203780211024761135619638336962580260409626776039219084033581500185063881818796922227 : Int) * 15862091133342150250040973606700491643137907757548538267456756989616988405563302165858173195818001465 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G031082P02LogY ^ 2) * q11EdgeS001G031082P02LogH2)) = q11EdgeS001G031082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G031082P02LogY ^ 2) 1 4 q11EdgeS001G031082P02LogH2 q11EdgeS001G031082P02LogH1 q11EdgeS001G031082P02LogH2_exact hBridge32
theorem q11EdgeS001G031082P02LogH0_exact : hsum (q11EdgeS001G031082P02LogY ^ 2) 0 6 = q11EdgeS001G031082P02LogH0 := by
  have hBridge1 : q11EdgeS001G031082P02LogY = N3.frac (-104222231279) (2094801024273) := rfl
  have hInt2 : (2094801024273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2094801024273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4388191331295209935178529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-104222231279 : Int) * (-104222231279 : Int) * (4388191331295209935178529 : Int) = (10862273492773365975841 : Int) * 2094801024273 * 2094801024273 := rfl
  have hBridge6 : (q11EdgeS001G031082P02LogY * q11EdgeS001G031082P02LogY) = N3.frac (10862273492773365975841) (4388191331295209935178529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082P02LogY ^ 2) = (q11EdgeS001G031082P02LogY * q11EdgeS001G031082P02LogY) := pow_two q11EdgeS001G031082P02LogY
  have hBridge8 : (q11EdgeS001G031082P02LogY ^ 2) = N3.frac (10862273492773365975841) (4388191331295209935178529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G031082P02LogH0 = N3.frac (69663409048814571411175748597395845291818308943099574759913673968516435485107475117746820624322045989876213288167437996462892) (69605890807546635679399138551742171249616045138621562454675167714539230366186808926653787187210280783182968201788746758544985) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G031082P02LogH1 = N3.frac (5295230441969853203780211024761135619638336962580260409626776039219084033581500185063881818796922227) (15862091133342150250040973606700491643137907757548538267456756989616988405563302165858173195818001465) := rfl
  have hInt19 : (4388191331295209935178529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (15862091133342150250040973606700491643137907757548538267456756989616988405563302165858173195818001465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (69605890807546635679399138551742171249616045138621562454675167714539230366186808926653787187210280783182968201788746758544985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10862273492773365975841 : Int) * (5295230441969853203780211024761135619638336962580260409626776039219084033581500185063881818796922227 : Int) * (69605890807546635679399138551742171249616045138621562454675167714539230366186808926653787187210280783182968201788746758544985 : Int) = (57518241267935731776610045653674042202263804478012305238506253977205118920666191093033437111765206693245086378691237917907 : Int) * 4388191331295209935178529 * 15862091133342150250040973606700491643137907757548538267456756989616988405563302165858173195818001465 := rfl
  have hBridge23 : ((q11EdgeS001G031082P02LogY ^ 2) * q11EdgeS001G031082P02LogH1) = N3.frac (57518241267935731776610045653674042202263804478012305238506253977205118920666191093033437111765206693245086378691237917907) (69605890807546635679399138551742171249616045138621562454675167714539230366186808926653787187210280783182968201788746758544985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (69605890807546635679399138551742171249616045138621562454675167714539230366186808926653787187210280783182968201788746758544985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (69605890807546635679399138551742171249616045138621562454675167714539230366186808926653787187210280783182968201788746758544985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 69605890807546635679399138551742171249616045138621562454675167714539230366186808926653787187210280783182968201788746758544985 + (57518241267935731776610045653674042202263804478012305238506253977205118920666191093033437111765206693245086378691237917907 : Int) * 1) * (69605890807546635679399138551742171249616045138621562454675167714539230366186808926653787187210280783182968201788746758544985 : Int) = (69663409048814571411175748597395845291818308943099574759913673968516435485107475117746820624322045989876213288167437996462892 : Int) * 1 * 69605890807546635679399138551742171249616045138621562454675167714539230366186808926653787187210280783182968201788746758544985 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G031082P02LogY ^ 2) * q11EdgeS001G031082P02LogH1)) = N3.frac (69663409048814571411175748597395845291818308943099574759913673968516435485107475117746820624322045989876213288167437996462892) (69605890807546635679399138551742171249616045138621562454675167714539230366186808926653787187210280783182968201788746758544985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (69605890807546635679399138551742171249616045138621562454675167714539230366186808926653787187210280783182968201788746758544985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (69605890807546635679399138551742171249616045138621562454675167714539230366186808926653787187210280783182968201788746758544985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (69663409048814571411175748597395845291818308943099574759913673968516435485107475117746820624322045989876213288167437996462892 : Int) * 69605890807546635679399138551742171249616045138621562454675167714539230366186808926653787187210280783182968201788746758544985 = (69663409048814571411175748597395845291818308943099574759913673968516435485107475117746820624322045989876213288167437996462892 : Int) * 69605890807546635679399138551742171249616045138621562454675167714539230366186808926653787187210280783182968201788746758544985 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G031082P02LogY ^ 2) * q11EdgeS001G031082P02LogH1)) = q11EdgeS001G031082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G031082P02LogY ^ 2) 0 5 q11EdgeS001G031082P02LogH1 q11EdgeS001G031082P02LogH0 q11EdgeS001G031082P02LogH1_exact hBridge32
theorem q11EdgeS001G031082P02LogP0_exact : (q11EdgeS001G031082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G031082P02LogP0 := by
  have hBridge1 : q11EdgeS001G031082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G031082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G031082P02LogP1_exact : (q11EdgeS001G031082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G031082P02LogP1 := by
  have hBridge1 : q11EdgeS001G031082P02LogP1 = N3.frac (10862273492773365975841) (4388191331295209935178529) := rfl
  have hBridge2 : q11EdgeS001G031082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G031082P02LogY = N3.frac (-104222231279) (2094801024273) := rfl
  have hInt4 : (2094801024273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2094801024273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4388191331295209935178529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-104222231279 : Int) * (-104222231279 : Int) * (4388191331295209935178529 : Int) = (10862273492773365975841 : Int) * 2094801024273 * 2094801024273 := rfl
  have hBridge8 : (q11EdgeS001G031082P02LogY * q11EdgeS001G031082P02LogY) = N3.frac (10862273492773365975841) (4388191331295209935178529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G031082P02LogY ^ 2) = (q11EdgeS001G031082P02LogY * q11EdgeS001G031082P02LogY) := pow_two q11EdgeS001G031082P02LogY
  have hBridge10 : (q11EdgeS001G031082P02LogY ^ 2) = N3.frac (10862273492773365975841) (4388191331295209935178529) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4388191331295209935178529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4388191331295209935178529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (10862273492773365975841 : Int) * (4388191331295209935178529 : Int) = (10862273492773365975841 : Int) * 1 * 4388191331295209935178529 := rfl
  have hBridge15 : (q11EdgeS001G031082P02LogP0 * (q11EdgeS001G031082P02LogY ^ 2)) = N3.frac (10862273492773365975841) (4388191331295209935178529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4388191331295209935178529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4388191331295209935178529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10862273492773365975841 : Int) * 4388191331295209935178529 = (10862273492773365975841 : Int) * 4388191331295209935178529 := rfl
  have hBridge19 : (q11EdgeS001G031082P02LogP0 * (q11EdgeS001G031082P02LogY ^ 2)) = q11EdgeS001G031082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G031082P02LogY ^ 2) 0 q11EdgeS001G031082P02LogP0 q11EdgeS001G031082P02LogP1 q11EdgeS001G031082P02LogP0_exact hBridge19
theorem q11EdgeS001G031082P02LogP2_exact : (q11EdgeS001G031082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G031082P02LogP2 := by
  have hBridge1 : q11EdgeS001G031082P02LogP2 = N3.frac (117988985431806899542582908346132502195657281) (19256223160054426917838134696092309294003102603841) := rfl
  have hBridge2 : q11EdgeS001G031082P02LogP1 = N3.frac (10862273492773365975841) (4388191331295209935178529) := rfl
  have hBridge3 : q11EdgeS001G031082P02LogY = N3.frac (-104222231279) (2094801024273) := rfl
  have hInt4 : (2094801024273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2094801024273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4388191331295209935178529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-104222231279 : Int) * (-104222231279 : Int) * (4388191331295209935178529 : Int) = (10862273492773365975841 : Int) * 2094801024273 * 2094801024273 := rfl
  have hBridge8 : (q11EdgeS001G031082P02LogY * q11EdgeS001G031082P02LogY) = N3.frac (10862273492773365975841) (4388191331295209935178529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G031082P02LogY ^ 2) = (q11EdgeS001G031082P02LogY * q11EdgeS001G031082P02LogY) := pow_two q11EdgeS001G031082P02LogY
  have hBridge10 : (q11EdgeS001G031082P02LogY ^ 2) = N3.frac (10862273492773365975841) (4388191331295209935178529) := hBridge9.trans hBridge8
  have hInt11 : (4388191331295209935178529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4388191331295209935178529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (19256223160054426917838134696092309294003102603841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10862273492773365975841 : Int) * (10862273492773365975841 : Int) * (19256223160054426917838134696092309294003102603841 : Int) = (117988985431806899542582908346132502195657281 : Int) * 4388191331295209935178529 * 4388191331295209935178529 := rfl
  have hBridge15 : (q11EdgeS001G031082P02LogP1 * (q11EdgeS001G031082P02LogY ^ 2)) = N3.frac (117988985431806899542582908346132502195657281) (19256223160054426917838134696092309294003102603841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (19256223160054426917838134696092309294003102603841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (19256223160054426917838134696092309294003102603841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (117988985431806899542582908346132502195657281 : Int) * 19256223160054426917838134696092309294003102603841 = (117988985431806899542582908346132502195657281 : Int) * 19256223160054426917838134696092309294003102603841 := rfl
  have hBridge19 : (q11EdgeS001G031082P02LogP1 * (q11EdgeS001G031082P02LogY ^ 2)) = q11EdgeS001G031082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G031082P02LogY ^ 2) 1 q11EdgeS001G031082P02LogP1 q11EdgeS001G031082P02LogP2 q11EdgeS001G031082P02LogP1_exact hBridge19
theorem q11EdgeS001G031082P02LogP3_exact : (q11EdgeS001G031082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G031082P02LogP3 := by
  have hBridge1 : q11EdgeS001G031082P02LogP3 = N3.frac (1281628628895138925421064126165086926766274506881926820232961748321) (84499991544436890079893308166021194087084524863119819197798312265096129889) := rfl
  have hBridge2 : q11EdgeS001G031082P02LogP2 = N3.frac (117988985431806899542582908346132502195657281) (19256223160054426917838134696092309294003102603841) := rfl
  have hBridge3 : q11EdgeS001G031082P02LogY = N3.frac (-104222231279) (2094801024273) := rfl
  have hInt4 : (2094801024273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2094801024273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4388191331295209935178529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-104222231279 : Int) * (-104222231279 : Int) * (4388191331295209935178529 : Int) = (10862273492773365975841 : Int) * 2094801024273 * 2094801024273 := rfl
  have hBridge8 : (q11EdgeS001G031082P02LogY * q11EdgeS001G031082P02LogY) = N3.frac (10862273492773365975841) (4388191331295209935178529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G031082P02LogY ^ 2) = (q11EdgeS001G031082P02LogY * q11EdgeS001G031082P02LogY) := pow_two q11EdgeS001G031082P02LogY
  have hBridge10 : (q11EdgeS001G031082P02LogY ^ 2) = N3.frac (10862273492773365975841) (4388191331295209935178529) := hBridge9.trans hBridge8
  have hInt11 : (19256223160054426917838134696092309294003102603841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4388191331295209935178529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (84499991544436890079893308166021194087084524863119819197798312265096129889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (117988985431806899542582908346132502195657281 : Int) * (10862273492773365975841 : Int) * (84499991544436890079893308166021194087084524863119819197798312265096129889 : Int) = (1281628628895138925421064126165086926766274506881926820232961748321 : Int) * 19256223160054426917838134696092309294003102603841 * 4388191331295209935178529 := rfl
  have hBridge15 : (q11EdgeS001G031082P02LogP2 * (q11EdgeS001G031082P02LogY ^ 2)) = N3.frac (1281628628895138925421064126165086926766274506881926820232961748321) (84499991544436890079893308166021194087084524863119819197798312265096129889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (84499991544436890079893308166021194087084524863119819197798312265096129889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (84499991544436890079893308166021194087084524863119819197798312265096129889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1281628628895138925421064126165086926766274506881926820232961748321 : Int) * 84499991544436890079893308166021194087084524863119819197798312265096129889 = (1281628628895138925421064126165086926766274506881926820232961748321 : Int) * 84499991544436890079893308166021194087084524863119819197798312265096129889 := rfl
  have hBridge19 : (q11EdgeS001G031082P02LogP2 * (q11EdgeS001G031082P02LogY ^ 2)) = q11EdgeS001G031082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G031082P02LogY ^ 2) 2 q11EdgeS001G031082P02LogP2 q11EdgeS001G031082P02LogP3 q11EdgeS001G031082P02LogP2_exact hBridge19
theorem q11EdgeS001G031082P02LogP4_exact : (q11EdgeS001G031082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G031082P02LogP4 := by
  have hBridge1 : q11EdgeS001G031082P02LogP4 = N3.frac (13921400683227140772509841760794692720237349247882116859843172068932988452375895608312961) (370802130389816499351607175221569934514912129397238556901586527030007521169012258422658594187953281) := rfl
  have hBridge2 : q11EdgeS001G031082P02LogP3 = N3.frac (1281628628895138925421064126165086926766274506881926820232961748321) (84499991544436890079893308166021194087084524863119819197798312265096129889) := rfl
  have hBridge3 : q11EdgeS001G031082P02LogY = N3.frac (-104222231279) (2094801024273) := rfl
  have hInt4 : (2094801024273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2094801024273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4388191331295209935178529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-104222231279 : Int) * (-104222231279 : Int) * (4388191331295209935178529 : Int) = (10862273492773365975841 : Int) * 2094801024273 * 2094801024273 := rfl
  have hBridge8 : (q11EdgeS001G031082P02LogY * q11EdgeS001G031082P02LogY) = N3.frac (10862273492773365975841) (4388191331295209935178529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G031082P02LogY ^ 2) = (q11EdgeS001G031082P02LogY * q11EdgeS001G031082P02LogY) := pow_two q11EdgeS001G031082P02LogY
  have hBridge10 : (q11EdgeS001G031082P02LogY ^ 2) = N3.frac (10862273492773365975841) (4388191331295209935178529) := hBridge9.trans hBridge8
  have hInt11 : (84499991544436890079893308166021194087084524863119819197798312265096129889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4388191331295209935178529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (370802130389816499351607175221569934514912129397238556901586527030007521169012258422658594187953281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1281628628895138925421064126165086926766274506881926820232961748321 : Int) * (10862273492773365975841 : Int) * (370802130389816499351607175221569934514912129397238556901586527030007521169012258422658594187953281 : Int) = (13921400683227140772509841760794692720237349247882116859843172068932988452375895608312961 : Int) * 84499991544436890079893308166021194087084524863119819197798312265096129889 * 4388191331295209935178529 := rfl
  have hBridge15 : (q11EdgeS001G031082P02LogP3 * (q11EdgeS001G031082P02LogY ^ 2)) = N3.frac (13921400683227140772509841760794692720237349247882116859843172068932988452375895608312961) (370802130389816499351607175221569934514912129397238556901586527030007521169012258422658594187953281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (370802130389816499351607175221569934514912129397238556901586527030007521169012258422658594187953281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (370802130389816499351607175221569934514912129397238556901586527030007521169012258422658594187953281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (13921400683227140772509841760794692720237349247882116859843172068932988452375895608312961 : Int) * 370802130389816499351607175221569934514912129397238556901586527030007521169012258422658594187953281 = (13921400683227140772509841760794692720237349247882116859843172068932988452375895608312961 : Int) * 370802130389816499351607175221569934514912129397238556901586527030007521169012258422658594187953281 := rfl
  have hBridge19 : (q11EdgeS001G031082P02LogP3 * (q11EdgeS001G031082P02LogY ^ 2)) = q11EdgeS001G031082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G031082P02LogY ^ 2) 3 q11EdgeS001G031082P02LogP3 q11EdgeS001G031082P02LogP4 q11EdgeS001G031082P02LogP3_exact hBridge19
theorem q11EdgeS001G031082P02LogP5_exact : (q11EdgeS001G031082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G031082P02LogP5 := by
  have hBridge1 : q11EdgeS001G031082P02LogP5 = N3.frac (151218061623695197852643578311983147949433011914856151517744247949411010583896030820045159972399111395493175201) (1627150694202388886011927914196570237004011444798945615823575349171046943625146182700997622558162407918562893028827846303649) := rfl
  have hBridge2 : q11EdgeS001G031082P02LogP4 = N3.frac (13921400683227140772509841760794692720237349247882116859843172068932988452375895608312961) (370802130389816499351607175221569934514912129397238556901586527030007521169012258422658594187953281) := rfl
  have hBridge3 : q11EdgeS001G031082P02LogY = N3.frac (-104222231279) (2094801024273) := rfl
  have hInt4 : (2094801024273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2094801024273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4388191331295209935178529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-104222231279 : Int) * (-104222231279 : Int) * (4388191331295209935178529 : Int) = (10862273492773365975841 : Int) * 2094801024273 * 2094801024273 := rfl
  have hBridge8 : (q11EdgeS001G031082P02LogY * q11EdgeS001G031082P02LogY) = N3.frac (10862273492773365975841) (4388191331295209935178529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G031082P02LogY ^ 2) = (q11EdgeS001G031082P02LogY * q11EdgeS001G031082P02LogY) := pow_two q11EdgeS001G031082P02LogY
  have hBridge10 : (q11EdgeS001G031082P02LogY ^ 2) = N3.frac (10862273492773365975841) (4388191331295209935178529) := hBridge9.trans hBridge8
  have hInt11 : (370802130389816499351607175221569934514912129397238556901586527030007521169012258422658594187953281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4388191331295209935178529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1627150694202388886011927914196570237004011444798945615823575349171046943625146182700997622558162407918562893028827846303649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13921400683227140772509841760794692720237349247882116859843172068932988452375895608312961 : Int) * (10862273492773365975841 : Int) * (1627150694202388886011927914196570237004011444798945615823575349171046943625146182700997622558162407918562893028827846303649 : Int) = (151218061623695197852643578311983147949433011914856151517744247949411010583896030820045159972399111395493175201 : Int) * 370802130389816499351607175221569934514912129397238556901586527030007521169012258422658594187953281 * 4388191331295209935178529 := rfl
  have hBridge15 : (q11EdgeS001G031082P02LogP4 * (q11EdgeS001G031082P02LogY ^ 2)) = N3.frac (151218061623695197852643578311983147949433011914856151517744247949411010583896030820045159972399111395493175201) (1627150694202388886011927914196570237004011444798945615823575349171046943625146182700997622558162407918562893028827846303649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1627150694202388886011927914196570237004011444798945615823575349171046943625146182700997622558162407918562893028827846303649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1627150694202388886011927914196570237004011444798945615823575349171046943625146182700997622558162407918562893028827846303649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (151218061623695197852643578311983147949433011914856151517744247949411010583896030820045159972399111395493175201 : Int) * 1627150694202388886011927914196570237004011444798945615823575349171046943625146182700997622558162407918562893028827846303649 = (151218061623695197852643578311983147949433011914856151517744247949411010583896030820045159972399111395493175201 : Int) * 1627150694202388886011927914196570237004011444798945615823575349171046943625146182700997622558162407918562893028827846303649 := rfl
  have hBridge19 : (q11EdgeS001G031082P02LogP4 * (q11EdgeS001G031082P02LogY ^ 2)) = q11EdgeS001G031082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G031082P02LogY ^ 2) 4 q11EdgeS001G031082P02LogP4 q11EdgeS001G031082P02LogP5 q11EdgeS001G031082P02LogP4_exact hBridge19
theorem q11EdgeS001G031082P02LogP6_exact : (q11EdgeS001G031082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G031082P02LogP6 := by
  have hBridge1 : q11EdgeS001G031082P02LogP6 = N3.frac (1642571942403633730514859172437935922584649312510322475006521419760024610820846207061996296485921155961364036663030914620776946319041) (7140248571009905920049474921843863278159096989774006490497911755202009846353666348157945841120451677160299503886151301708818271829852818125559152321) := rfl
  have hBridge2 : q11EdgeS001G031082P02LogP5 = N3.frac (151218061623695197852643578311983147949433011914856151517744247949411010583896030820045159972399111395493175201) (1627150694202388886011927914196570237004011444798945615823575349171046943625146182700997622558162407918562893028827846303649) := rfl
  have hBridge3 : q11EdgeS001G031082P02LogY = N3.frac (-104222231279) (2094801024273) := rfl
  have hInt4 : (2094801024273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2094801024273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4388191331295209935178529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-104222231279 : Int) * (-104222231279 : Int) * (4388191331295209935178529 : Int) = (10862273492773365975841 : Int) * 2094801024273 * 2094801024273 := rfl
  have hBridge8 : (q11EdgeS001G031082P02LogY * q11EdgeS001G031082P02LogY) = N3.frac (10862273492773365975841) (4388191331295209935178529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G031082P02LogY ^ 2) = (q11EdgeS001G031082P02LogY * q11EdgeS001G031082P02LogY) := pow_two q11EdgeS001G031082P02LogY
  have hBridge10 : (q11EdgeS001G031082P02LogY ^ 2) = N3.frac (10862273492773365975841) (4388191331295209935178529) := hBridge9.trans hBridge8
  have hInt11 : (1627150694202388886011927914196570237004011444798945615823575349171046943625146182700997622558162407918562893028827846303649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4388191331295209935178529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7140248571009905920049474921843863278159096989774006490497911755202009846353666348157945841120451677160299503886151301708818271829852818125559152321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (151218061623695197852643578311983147949433011914856151517744247949411010583896030820045159972399111395493175201 : Int) * (10862273492773365975841 : Int) * (7140248571009905920049474921843863278159096989774006490497911755202009846353666348157945841120451677160299503886151301708818271829852818125559152321 : Int) = (1642571942403633730514859172437935922584649312510322475006521419760024610820846207061996296485921155961364036663030914620776946319041 : Int) * 1627150694202388886011927914196570237004011444798945615823575349171046943625146182700997622558162407918562893028827846303649 * 4388191331295209935178529 := rfl
  have hBridge15 : (q11EdgeS001G031082P02LogP5 * (q11EdgeS001G031082P02LogY ^ 2)) = N3.frac (1642571942403633730514859172437935922584649312510322475006521419760024610820846207061996296485921155961364036663030914620776946319041) (7140248571009905920049474921843863278159096989774006490497911755202009846353666348157945841120451677160299503886151301708818271829852818125559152321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7140248571009905920049474921843863278159096989774006490497911755202009846353666348157945841120451677160299503886151301708818271829852818125559152321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (7140248571009905920049474921843863278159096989774006490497911755202009846353666348157945841120451677160299503886151301708818271829852818125559152321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1642571942403633730514859172437935922584649312510322475006521419760024610820846207061996296485921155961364036663030914620776946319041 : Int) * 7140248571009905920049474921843863278159096989774006490497911755202009846353666348157945841120451677160299503886151301708818271829852818125559152321 = (1642571942403633730514859172437935922584649312510322475006521419760024610820846207061996296485921155961364036663030914620776946319041 : Int) * 7140248571009905920049474921843863278159096989774006490497911755202009846353666348157945841120451677160299503886151301708818271829852818125559152321 := rfl
  have hBridge19 : (q11EdgeS001G031082P02LogP5 * (q11EdgeS001G031082P02LogY ^ 2)) = q11EdgeS001G031082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G031082P02LogY ^ 2) 5 q11EdgeS001G031082P02LogP5 q11EdgeS001G031082P02LogP6 q11EdgeS001G031082P02LogP5_exact hBridge19
def q11EdgeS001G031082P02LogPositive : QI := ⟨((353687195423 : Rat) / 274877906944), ((707374390847 : Rat) / 549755813888)⟩
theorem q11EdgeS001G031082P02LogPositive_exact : logPos q11EdgeS001G031082P02LogArgument q11EdgeS001G031082P02LogK = q11EdgeS001G031082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G031082P02LogArgument q11EdgeS001G031082P02LogK q11EdgeS001G031082P02LogDown q11EdgeS001G031082P02LogUp q11EdgeS001G031082P02LogY q11EdgeS001G031082P02LogH0 q11EdgeS001G031082P02LogP6 q11EdgeS001G031082P02LogPositive
    q11EdgeS001G031082P02LogDown_exact q11EdgeS001G031082P02LogUp_exact q11EdgeS001G031082P02LogY_exact q11EdgeS001G031082P02LogH0_exact q11EdgeS001G031082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G031082P02LogDown = N3.frac (995289396497) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G031082P02LogUp = N3.frac (497644698249) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G031082P02LogY = N3.frac (-104222231279) (2094801024273) := rfl
  have hBridge7 : q11EdgeS001G031082P02LogH0 = N3.frac (69663409048814571411175748597395845291818308943099574759913673968516435485107475117746820624322045989876213288167437996462892) (69605890807546635679399138551742171249616045138621562454675167714539230366186808926653787187210280783182968201788746758544985) := rfl
  have hBridge8 : q11EdgeS001G031082P02LogP6 = N3.frac (1642571942403633730514859172437935922584649312510322475006521419760024610820846207061996296485921155961364036663030914620776946319041) (7140248571009905920049474921843863278159096989774006490497911755202009846353666348157945841120451677160299503886151301708818271829852818125559152321) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (995289396497 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 995289396496 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G031082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2094801024273 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2094801024272 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-104222231279 : Int) * 1 < (0 : Int) * 2094801024273 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 104222231278 rfl
  have hBridge16 : q11EdgeS001G031082P02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G031082P02LogY) = N3.frac (104222231279) (2094801024273) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-104222231279) (2094801024273))
  have hInt18 : (2094801024273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (69605890807546635679399138551742171249616045138621562454675167714539230366186808926653787187210280783182968201788746758544985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (145810491359083287539420482683383342142304663714359851301377181465914840245329232204815693130222659790047610422275455660565043193147420905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-104222231279 : Int) * (69663409048814571411175748597395845291818308943099574759913673968516435485107475117746820624322045989876213288167437996462892 : Int) * (145810491359083287539420482683383342142304663714359851301377181465914840245329232204815693130222659790047610422275455660565043193147420905 : Int) = (-7260475929569133662400820275633749645117591041114397931754273826421321703641553831893546896475019449735353193900119796944247913965198868 : Int) * 2094801024273 * 69605890807546635679399138551742171249616045138621562454675167714539230366186808926653787187210280783182968201788746758544985 := rfl
  have hBridge22 : (q11EdgeS001G031082P02LogY * q11EdgeS001G031082P02LogH0) = N3.frac (-7260475929569133662400820275633749645117591041114397931754273826421321703641553831893546896475019449735353193900119796944247913965198868) (145810491359083287539420482683383342142304663714359851301377181465914840245329232204815693130222659790047610422275455660565043193147420905) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (145810491359083287539420482683383342142304663714359851301377181465914840245329232204815693130222659790047610422275455660565043193147420905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (145810491359083287539420482683383342142304663714359851301377181465914840245329232204815693130222659790047610422275455660565043193147420905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-7260475929569133662400820275633749645117591041114397931754273826421321703641553831893546896475019449735353193900119796944247913965198868 : Int) * (145810491359083287539420482683383342142304663714359851301377181465914840245329232204815693130222659790047610422275455660565043193147420905 : Int) = (-14520951859138267324801640551267499290235182082228795863508547652842643407283107663787093792950038899470706387800239593888495827930397736 : Int) * 1 * 145810491359083287539420482683383342142304663714359851301377181465914840245329232204815693130222659790047610422275455660565043193147420905 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G031082P02LogY * q11EdgeS001G031082P02LogH0)) = N3.frac (-14520951859138267324801640551267499290235182082228795863508547652842643407283107663787093792950038899470706387800239593888495827930397736) (145810491359083287539420482683383342142304663714359851301377181465914840245329232204815693130222659790047610422275455660565043193147420905) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2094801024273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (7140248571009905920049474921843863278159096989774006490497911755202009846353666348157945841120451677160299503886151301708818271829852818125559152321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14957400020115375495349006513114351416867047884031339803085975586564737462169891620330156374762782695283796120752163490799484771025593425388256892202880425287633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (104222231279 : Int) * (1642571942403633730514859172437935922584649312510322475006521419760024610820846207061996296485921155961364036663030914620776946319041 : Int) * (14957400020115375495349006513114351416867047884031339803085975586564737462169891620330156374762782695283796120752163490799484771025593425388256892202880425287633 : Int) = (171192512873587781831725212415941099996999560103559177065001372443496725667702199426905301103797129683964312217407443372733517477934458823483439 : Int) * 2094801024273 * 7140248571009905920049474921843863278159096989774006490497911755202009846353666348157945841120451677160299503886151301708818271829852818125559152321 := rfl
  have hBridge32 : ((-q11EdgeS001G031082P02LogY) * q11EdgeS001G031082P02LogP6) = N3.frac (171192512873587781831725212415941099996999560103559177065001372443496725667702199426905301103797129683964312217407443372733517477934458823483439) (14957400020115375495349006513114351416867047884031339803085975586564737462169891620330156374762782695283796120752163490799484771025593425388256892202880425287633) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2094801024273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2094801024273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4388191331295209935178529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-104222231279 : Int) * (-104222231279 : Int) * (4388191331295209935178529 : Int) = (10862273492773365975841 : Int) * 2094801024273 * 2094801024273 := rfl
  have hBridge37 : (q11EdgeS001G031082P02LogY * q11EdgeS001G031082P02LogY) = N3.frac (10862273492773365975841) (4388191331295209935178529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G031082P02LogY ^ 2) = (q11EdgeS001G031082P02LogY * q11EdgeS001G031082P02LogY) := pow_two q11EdgeS001G031082P02LogY
  have hBridge39 : (q11EdgeS001G031082P02LogY ^ 2) = N3.frac (10862273492773365975841) (4388191331295209935178529) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4388191331295209935178529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4388191331295209935178529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4388191331295209935178529 - (10862273492773365975841 : Int) * 1) * (4388191331295209935178529 : Int) = (4377329057802436569202688 : Int) * 1 * 4388191331295209935178529 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G031082P02LogY ^ 2)) = N3.frac (4377329057802436569202688) (4388191331295209935178529) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (14957400020115375495349006513114351416867047884031339803085975586564737462169891620330156374762782695283796120752163490799484771025593425388256892202880425287633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4388191331295209935178529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (14920375342408044916425949610693816081770541328265743714035223039025114565556591187120091611340279261346312055761062979171374504780334815771852683681708193611776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4377329057802436569202688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (171192512873587781831725212415941099996999560103559177065001372443496725667702199426905301103797129683964312217407443372733517477934458823483439 : Int) * 4388191331295209935178529 * (14920375342408044916425949610693816081770541328265743714035223039025114565556591187120091611340279261346312055761062979171374504780334815771852683681708193611776 : Int) = (171192512873587781831725212415941099996999560103559177065001372443496725667702199426905301103797129683964312217407443372733517477934458823483439 : Int) * 14957400020115375495349006513114351416867047884031339803085975586564737462169891620330156374762782695283796120752163490799484771025593425388256892202880425287633 * (4377329057802436569202688 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G031082P02LogY) * q11EdgeS001G031082P02LogP6) / ((1 : Rat) - (q11EdgeS001G031082P02LogY ^ 2))) = N3.frac (171192512873587781831725212415941099996999560103559177065001372443496725667702199426905301103797129683964312217407443372733517477934458823483439) (14920375342408044916425949610693816081770541328265743714035223039025114565556591187120091611340279261346312055761062979171374504780334815771852683681708193611776) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (14920375342408044916425949610693816081770541328265743714035223039025114565556591187120091611340279261346312055761062979171374504780334815771852683681708193611776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (7460187671204022458212974805346908040885270664132871857017611519512557282778295593560045805670139630673156027880531489585687252390167407885926341840854096805888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (171192512873587781831725212415941099996999560103559177065001372443496725667702199426905301103797129683964312217407443372733517477934458823483439 : Int) * (7460187671204022458212974805346908040885270664132871857017611519512557282778295593560045805670139630673156027880531489585687252390167407885926341840854096805888 : Int) = (171192512873587781831725212415941099996999560103559177065001372443496725667702199426905301103797129683964312217407443372733517477934458823483439 : Int) * 1 * 14920375342408044916425949610693816081770541328265743714035223039025114565556591187120091611340279261346312055761062979171374504780334815771852683681708193611776 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G031082P02LogY) * q11EdgeS001G031082P02LogP6) / ((1 : Rat) - (q11EdgeS001G031082P02LogY ^ 2)))) = N3.frac (171192512873587781831725212415941099996999560103559177065001372443496725667702199426905301103797129683964312217407443372733517477934458823483439) (7460187671204022458212974805346908040885270664132871857017611519512557282778295593560045805670139630673156027880531489585687252390167407885926341840854096805888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS001G031082P02LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS001G031082P02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G031082P02LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G031082P02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((497644698249 : Int) * 1099511627776 - (995289396497 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS001G031082P02LogUp - q11EdgeS001G031082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (995289396497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (995289396497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (995289396497 : Int) = (1 : Int) * 1099511627776 * (995289396497 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G031082P02LogUp - q11EdgeS001G031082P02LogDown) / q11EdgeS001G031082P02LogDown) = N3.frac (1) (995289396497) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (145810491359083287539420482683383342142304663714359851301377181465914840245329232204815693130222659790047610422275455660565043193147420905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (7460187671204022458212974805346908040885270664132871857017611519512557282778295593560045805670139630673156027880531489585687252390167407885926341840854096805888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (261106568492140786037454118187141781430984473244650514995616403182939504897240345774601603198454887073560460975818602135499053833655859276007421964429893388206080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-14520951859138267324801640551267499290235182082228795863508547652842643407283107663787093792950038899470706387800239593888495827930397736 : Int) * 7460187671204022458212974805346908040885270664132871857017611519512557282778295593560045805670139630673156027880531489585687252390167407885926341840854096805888 - (171192512873587781831725212415941099996999560103559177065001372443496725667702199426905301103797129683964312217407443372733517477934458823483439 : Int) * 145810491359083287539420482683383342142304663714359851301377181465914840245329232204815693130222659790047610422275455660565043193147420905) * (261106568492140786037454118187141781430984473244650514995616403182939504897240345774601603198454887073560460975818602135499053833655859276007421964429893388206080 : Int) = (-26003039121800290627921116415994518337627791416826086148746176314675610812722324741985514596126152657962091430682306897005857969781502407587226369527644192958061 : Int) * 145810491359083287539420482683383342142304663714359851301377181465914840245329232204815693130222659790047610422275455660565043193147420905 * 7460187671204022458212974805346908040885270664132871857017611519512557282778295593560045805670139630673156027880531489585687252390167407885926341840854096805888 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G031082P02LogY * q11EdgeS001G031082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G031082P02LogY) * q11EdgeS001G031082P02LogP6) / ((1 : Rat) - (q11EdgeS001G031082P02LogY ^ 2))))) = N3.frac (-26003039121800290627921116415994518337627791416826086148746176314675610812722324741985514596126152657962091430682306897005857969781502407587226369527644192958061) (261106568492140786037454118187141781430984473244650514995616403182939504897240345774601603198454887073560460975818602135499053833655859276007421964429893388206080) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G031082P02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (261106568492140786037454118187141781430984473244650514995616403182939504897240345774601603198454887073560460975818602135499053833655859276007421964429893388206080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (24901062821592405894990360087122133391474196743454982280313148802083921899532351090870056457372177798610731217939243520307450660100541999436132618372907008000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-26003039121800290627921116415994518337627791416826086148746176314675610812722324741985514596126152657962091430682306897005857969781502407587226369527644192958061 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 261106568492140786037454118187141781430984473244650514995616403182939504897240345774601603198454887073560460975818602135499053833655859276007421964429893388206080) * (24901062821592405894990360087122133391474196743454982280313148802083921899532351090870056457372177798610731217939243520307450660100541999436132618372907008000000000000000000000 : Int) = (32040359919568918414311793091444896402261609737228984333474106718045914040120860635790880544014028977611335557607300715298103141823278694619167934331856595901076837943606560547 : Int) * 261106568492140786037454118187141781430984473244650514995616403182939504897240345774601603198454887073560460975818602135499053833655859276007421964429893388206080 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G031082P02LogY * q11EdgeS001G031082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G031082P02LogY) * q11EdgeS001G031082P02LogP6) / ((1 : Rat) - (q11EdgeS001G031082P02LogY ^ 2))))) + ((q11EdgeS001G031082P02LogK : Rat) * L2.lo)) = N3.frac (32040359919568918414311793091444896402261609737228984333474106718045914040120860635790880544014028977611335557607300715298103141823278694619167934331856595901076837943606560547) (24901062821592405894990360087122133391474196743454982280313148802083921899532351090870056457372177798610731217939243520307450660100541999436132618372907008000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (145810491359083287539420482683383342142304663714359851301377181465914840245329232204815693130222659790047610422275455660565043193147420905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7460187671204022458212974805346908040885270664132871857017611519512557282778295593560045805670139630673156027880531489585687252390167407885926341840854096805888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (261106568492140786037454118187141781430984473244650514995616403182939504897240345774601603198454887073560460975818602135499053833655859276007421964429893388206080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-14520951859138267324801640551267499290235182082228795863508547652842643407283107663787093792950038899470706387800239593888495827930397736 : Int) * 7460187671204022458212974805346908040885270664132871857017611519512557282778295593560045805670139630673156027880531489585687252390167407885926341840854096805888 + (171192512873587781831725212415941099996999560103559177065001372443496725667702199426905301103797129683964312217407443372733517477934458823483439 : Int) * 145810491359083287539420482683383342142304663714359851301377181465914840245329232204815693130222659790047610422275455660565043193147420905) * (261106568492140786037454118187141781430984473244650514995616403182939504897240345774601603198454887073560460975818602135499053833655859276007421964429893388206080 : Int) = (-26003039121800278644445215264849790116862922300949086358776969065533216262626253697214717856972192774591014164883229019504002751260466316241002914115526549117331 : Int) * 145810491359083287539420482683383342142304663714359851301377181465914840245329232204815693130222659790047610422275455660565043193147420905 * 7460187671204022458212974805346908040885270664132871857017611519512557282778295593560045805670139630673156027880531489585687252390167407885926341840854096805888 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G031082P02LogY * q11EdgeS001G031082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G031082P02LogY) * q11EdgeS001G031082P02LogP6) / ((1 : Rat) - (q11EdgeS001G031082P02LogY ^ 2))))) = N3.frac (-26003039121800278644445215264849790116862922300949086358776969065533216262626253697214717856972192774591014164883229019504002751260466316241002914115526549117331) (261106568492140786037454118187141781430984473244650514995616403182939504897240345774601603198454887073560460975818602135499053833655859276007421964429893388206080) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (261106568492140786037454118187141781430984473244650514995616403182939504897240345774601603198454887073560460975818602135499053833655859276007421964429893388206080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (995289396497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (261106568492140786037454118187141781430984473244650514995616403182939504897240345774601603198454887073560460975818602135499053833655859276007421964429893388206080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-26003039121800278644445215264849790116862922300949086358776969065533216262626253697214717856972192774591014164883229019504002751260466316241002914115526549117331 : Int) * 995289396497 + (1 : Int) * 261106568492140786037454118187141781430984473244650514995616403182939504897240345774601603198454887073560460975818602135499053833655859276007421964429893388206080) * (261106568492140786037454118187141781430984473244650514995616403182939504897240345774601603198454887073560460975818602135499053833655859276007421964429893388206080 : Int) = (-26003039121537936285116234095386039016109049219037632384505291112498345929772221210899766501782560291387900100035287274984108805651593615193913563978811121932691 : Int) * 261106568492140786037454118187141781430984473244650514995616403182939504897240345774601603198454887073560460975818602135499053833655859276007421964429893388206080 * 995289396497 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G031082P02LogY * q11EdgeS001G031082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G031082P02LogY) * q11EdgeS001G031082P02LogP6) / ((1 : Rat) - (q11EdgeS001G031082P02LogY ^ 2))))) + ((q11EdgeS001G031082P02LogUp - q11EdgeS001G031082P02LogDown) / q11EdgeS001G031082P02LogDown)) = N3.frac (-26003039121537936285116234095386039016109049219037632384505291112498345929772221210899766501782560291387900100035287274984108805651593615193913563978811121932691) (261106568492140786037454118187141781430984473244650514995616403182939504897240345774601603198454887073560460975818602135499053833655859276007421964429893388206080) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G031082P02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (261106568492140786037454118187141781430984473244650514995616403182939504897240345774601603198454887073560460975818602135499053833655859276007421964429893388206080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (24901062821592405894990360087122133391474196743454982280313148802083921899532351090870056457372177798610731217939243520307450660100541999436132618372907008000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-26003039121537936285116234095386039016109049219037632384505291112498345929772221210899766501782560291387900100035287274984108805651593615193913563978811121932691 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 261106568492140786037454118187141781430984473244650514995616403182939504897240345774601603198454887073560460975818602135499053833655859276007421964429893388206080) * (24901062821592405894990360087122133391474196743454982280313148802083921899532351090870056457372177798610731217939243520307450660100541999436132618372907008000000000000000000000 : Int) = (32040359919593938474214660929121207980401262984505551537673216191147202445819764323978634898885595088043330428464914221249876793526306991725368239623618450986200362030450030813 : Int) * 261106568492140786037454118187141781430984473244650514995616403182939504897240345774601603198454887073560460975818602135499053833655859276007421964429893388206080 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G031082P02LogY * q11EdgeS001G031082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G031082P02LogY) * q11EdgeS001G031082P02LogP6) / ((1 : Rat) - (q11EdgeS001G031082P02LogY ^ 2))))) + ((q11EdgeS001G031082P02LogUp - q11EdgeS001G031082P02LogDown) / q11EdgeS001G031082P02LogDown)) + ((q11EdgeS001G031082P02LogK : Rat) * L2.hi)) = N3.frac (32040359919593938474214660929121207980401262984505551537673216191147202445819764323978634898885595088043330428464914221249876793526306991725368239623618450986200362030450030813) (24901062821592405894990360087122133391474196743454982280313148802083921899532351090870056457372177798610731217939243520307450660100541999436132618372907008000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (24901062821592405894990360087122133391474196743454982280313148802083921899532351090870056457372177798610731217939243520307450660100541999436132618372907008000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1414748781692 : Int) * 24901062821592405894990360087122133391474196743454982280313148802083921899532351090870056457372177798610731217939243520307450660100541999436132618372907008000000000000000000000 ≤ (32040359919568918414311793091444896402261609737228984333474106718045914040120860635790880544014028977611335557607300715298103141823278694619167934331856595901076837943606560547 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10317730598929577427468069062316667317442136224842178709662282054387919083653794734687341752130098477335724027875447903609954118875375080710955822986346022625809879144670953472 rfl
  have hInt115 : (32040359919568918414311793091444896402261609737228984333474106718045914040120860635790880544014028977611335557607300715298103141823278694619167934331856595901076837943606560547 : Int) * 1099511627776 < ((1414748781692 : Int)+1) * 24901062821592405894990360087122133391474196743454982280313148802083921899532351090870056457372177798610731217939243520307450660100541999436132618372907008000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14583332222662828467522291024805466074032060518612803570650866747696002815878556356182714705242079321275007190063795616697496541225166918725176795386560985374190120855329046527 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G031082P02LogY * q11EdgeS001G031082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G031082P02LogY) * q11EdgeS001G031082P02LogP6) / ((1 : Rat) - (q11EdgeS001G031082P02LogY ^ 2))))) + ((q11EdgeS001G031082P02LogK : Rat) * L2.lo))) = N3.frac (1414748781692) 1099511627776 := root129_rdn_cert (1414748781692 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (24901062821592405894990360087122133391474196743454982280313148802083921899532351090870056457372177798610731217939243520307450660100541999436132618372907008000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1414748781694 : Int)-1) * 24901062821592405894990360087122133391474196743454982280313148802083921899532351090870056457372177798610731217939243520307450660100541999436132618372907008000000000000000000000 < (32040359919593938474214660929121207980401262984505551537673216191147202445819764323978634898885595088043330428464914221249876793526306991725368239623618450986200362030450030813 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12926514568192416186556393651280093691230585031807435608568435125141466322089177878685694794237575686262523861653116321606820958602481094928047092203028025380617857030986661887 rfl
  have hInt119 : (32040359919593938474214660929121207980401262984505551537673216191147202445819764323978634898885595088043330428464914221249876793526306991725368239623618450986200362030450030813 : Int) * 1099511627776 ≤ (1414748781694 : Int) * 24901062821592405894990360087122133391474196743454982280313148802083921899532351090870056457372177798610731217939243520307450660100541999436132618372907008000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11974548253399989708433966435842039700243611711647546671744713676942455577443173212184361663134602112348207356286127198700629701498060904508085526169878982619382142969013338112 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G031082P02LogY * q11EdgeS001G031082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G031082P02LogY) * q11EdgeS001G031082P02LogP6) / ((1 : Rat) - (q11EdgeS001G031082P02LogY ^ 2))))) + ((q11EdgeS001G031082P02LogUp - q11EdgeS001G031082P02LogDown) / q11EdgeS001G031082P02LogDown)) + ((q11EdgeS001G031082P02LogK : Rat) * L2.hi))) = N3.frac (1414748781694) 1099511627776 := root129_rup_cert (1414748781694 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G031082P02LogPositive.lo = N3.frac (353687195423) (274877906944) := rfl
  have hBridge122 : q11EdgeS001G031082P02LogPositive.hi = N3.frac (707374390847) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1414748781692 : Int) * 274877906944 = (353687195423 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G031082P02LogY * q11EdgeS001G031082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G031082P02LogY) * q11EdgeS001G031082P02LogP6) / ((1 : Rat) - (q11EdgeS001G031082P02LogY ^ 2))))) + ((q11EdgeS001G031082P02LogK : Rat) * L2.lo))) = q11EdgeS001G031082P02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1414748781694 : Int) * 549755813888 = (707374390847 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G031082P02LogY * q11EdgeS001G031082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G031082P02LogY) * q11EdgeS001G031082P02LogP6) / ((1 : Rat) - (q11EdgeS001G031082P02LogY ^ 2))))) + ((q11EdgeS001G031082P02LogUp - q11EdgeS001G031082P02LogDown) / q11EdgeS001G031082P02LogDown)) + ((q11EdgeS001G031082P02LogK : Rat) * L2.hi))) = q11EdgeS001G031082P02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G031082P02LogValue : QI := ⟨((353687195423 : Rat) / 274877906944), ((707374390847 : Rat) / 549755813888)⟩
theorem q11EdgeS001G031082P02LogValue_exact : logI q11EdgeS001G031082P02LogArgument = q11EdgeS001G031082P02LogValue := by
  refine q11LogI082_exact q11EdgeS001G031082P02LogArgument q11EdgeS001G031082P02LogK q11EdgeS001G031082P02LogPositive q11EdgeS001G031082P02LogValue q11EdgeS001G031082P02LogK_exact q11EdgeS001G031082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G031082P02LogArgument = N3.frac (145707881091688507217161690243840116272281) (40241438842493829491079455484582025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (40241438842493829491079455484582025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40241438842493829491079455484582024999999 rfl
  have hInt7 : (0 : Int) * 40241438842493829491079455484582025000000 < (145707881091688507217161690243840116272281 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 145707881091688507217161690243840116272280 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G031082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G031082P02LogPositive.lo = N3.frac (353687195423) (274877906944) := rfl
  have hBridge10 : q11EdgeS001G031082P02LogPositive.hi = N3.frac (707374390847) (549755813888) := rfl
  have hBridge11 : q11EdgeS001G031082P02LogValue.lo = N3.frac (353687195423) (274877906944) := rfl
  have hBridge12 : q11EdgeS001G031082P02LogValue.hi = N3.frac (707374390847) (549755813888) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (353687195423 : Int) * 274877906944 = (353687195423 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS001G031082P02LogPositive.lo = q11EdgeS001G031082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (707374390847 : Int) * 549755813888 = (707374390847 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS001G031082P02LogPositive.hi = q11EdgeS001G031082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G031082P02AtanMagnitude : Rat := ((380888131598484547909 : Rat) / 25141843590000000000)
def q11EdgeS001G031082P02AtanReduced : Rat := ((25141843590000000000 : Rat) / 380888131598484547909)
def q11EdgeS001G031082P02AtanRatio : Rat := ((25141843590000000000 : Rat) / 380888131598484547909)
def q11EdgeS001G031082P02AtanDown : Rat := ((36288541277 : Rat) / 549755813888)
def q11EdgeS001G031082P02AtanUp : Rat := ((72577082555 : Rat) / 1099511627776)
def q11EdgeS001G031082P02AtanIndex : Nat := 0
theorem q11EdgeS001G031082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G031082P02AtanArgument = q11EdgeS001G031082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS001G031082P02AtanArgument = N3.frac (380888131598484547909) (25141843590000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (25141843590000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25141843589999999999 rfl
  have hInt5 : (0 : Int) * 25141843590000000000 ≤ (380888131598484547909 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 380888131598484547909 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G031082P02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G031082P02AtanMagnitude = N3.frac (380888131598484547909) (25141843590000000000) := rfl
  have hInt8 : (25141843590000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (25141843590000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (380888131598484547909 : Int) * 25141843590000000000 = (380888131598484547909 : Int) * 25141843590000000000 := rfl
  have hBridge11 : q11EdgeS001G031082P02AtanArgument = q11EdgeS001G031082P02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G031082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS001G031082P02AtanMagnitude = q11EdgeS001G031082P02AtanReduced := by
  have hBridge1 : q11EdgeS001G031082P02AtanMagnitude = N3.frac (380888131598484547909) (25141843590000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (25141843590000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25141843589999999999 rfl
  have hInt5 : (1 : Int) * 25141843590000000000 < (380888131598484547909 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 355746288008484547908 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G031082P02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (25141843590000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (380888131598484547909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (380888131598484547909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 25141843590000000000 * (380888131598484547909 : Int) = (25141843590000000000 : Int) * 1 * (380888131598484547909 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G031082P02AtanMagnitude) = N3.frac (25141843590000000000) (380888131598484547909) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G031082P02AtanReduced = N3.frac (25141843590000000000) (380888131598484547909) := rfl
  have hInt14 : (380888131598484547909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (380888131598484547909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (25141843590000000000 : Int) * 380888131598484547909 = (25141843590000000000 : Int) * 380888131598484547909 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G031082P02AtanMagnitude) = q11EdgeS001G031082P02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G031082P02AtanIndex_exact : atIdx q11EdgeS001G031082P02AtanReduced = q11EdgeS001G031082P02AtanIndex := by
  have hBridge1 : q11EdgeS001G031082P02AtanReduced = N3.frac (25141843590000000000) (380888131598484547909) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (380888131598484547909 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 380888131598484547908 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (25141843590000000000 : Int) * 8 < (1 : Int) * 380888131598484547909 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 179753382878484547908 rfl
  have hBridge13 : q11EdgeS001G031082P02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G031082P02AtanIndex]
theorem q11EdgeS001G031082P02AtanRatio_exact : (q11EdgeS001G031082P02AtanReduced - (q11EdgeS001G031082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS001G031082P02AtanReduced * ((q11EdgeS001G031082P02AtanIndex : Rat) / 4)) = q11EdgeS001G031082P02AtanRatio := by
  have hBridge1 : q11EdgeS001G031082P02AtanReduced = N3.frac (25141843590000000000) (380888131598484547909) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G031082P02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G031082P02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G031082P02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G031082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (380888131598484547909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (380888131598484547909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((25141843590000000000 : Int) * 1 - (0 : Int) * 380888131598484547909) * (380888131598484547909 : Int) = (25141843590000000000 : Int) * 380888131598484547909 * 1 := rfl
  have hBridge16 : (q11EdgeS001G031082P02AtanReduced - ((q11EdgeS001G031082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (25141843590000000000) (380888131598484547909) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (380888131598484547909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (25141843590000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 380888131598484547909 * 1 := rfl
  have hBridge22 : (q11EdgeS001G031082P02AtanReduced * ((q11EdgeS001G031082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G031082P02AtanReduced * ((q11EdgeS001G031082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (380888131598484547909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (380888131598484547909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (25141843590000000000 : Int) * 1 * (380888131598484547909 : Int) = (25141843590000000000 : Int) * 380888131598484547909 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G031082P02AtanReduced - ((q11EdgeS001G031082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G031082P02AtanReduced * ((q11EdgeS001G031082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (25141843590000000000) (380888131598484547909) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G031082P02AtanRatio = N3.frac (25141843590000000000) (380888131598484547909) := rfl
  have hInt35 : (380888131598484547909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (380888131598484547909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (25141843590000000000 : Int) * 380888131598484547909 = (25141843590000000000 : Int) * 380888131598484547909 := rfl
  have hBridge38 : ((q11EdgeS001G031082P02AtanReduced - ((q11EdgeS001G031082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G031082P02AtanReduced * ((q11EdgeS001G031082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G031082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G031082P02AtanDown_exact : rdn q11EdgeS001G031082P02AtanRatio = q11EdgeS001G031082P02AtanDown := by
  have hBridge1 : q11EdgeS001G031082P02AtanRatio = N3.frac (25141843590000000000) (380888131598484547909) := rfl
  have hInt2 : 0 < (380888131598484547909 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (72577082554 : Int) * 380888131598484547909 ≤ (25141843590000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 68462540955138920414 rfl
  have hInt4 : (25141843590000000000 : Int) * 1099511627776 < ((72577082554 : Int)+1) * 380888131598484547909 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 312425590643345627494 rfl
  have hBridge5 : (rdn q11EdgeS001G031082P02AtanRatio) = N3.frac (72577082554) 1099511627776 := root129_rdn_cert (72577082554 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G031082P02AtanDown = N3.frac (36288541277) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (72577082554 : Int) * 549755813888 = (36288541277 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G031082P02AtanRatio) = q11EdgeS001G031082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G031082P02AtanUp_exact : rup q11EdgeS001G031082P02AtanRatio = q11EdgeS001G031082P02AtanUp := by
  have hBridge1 : q11EdgeS001G031082P02AtanRatio = N3.frac (25141843590000000000) (380888131598484547909) := rfl
  have hInt2 : 0 < (380888131598484547909 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((72577082555 : Int)-1) * 380888131598484547909 < (25141843590000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68462540955138920413 rfl
  have hInt4 : (25141843590000000000 : Int) * 1099511627776 ≤ (72577082555 : Int) * 380888131598484547909 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 312425590643345627495 rfl
  have hBridge5 : (rup q11EdgeS001G031082P02AtanRatio) = N3.frac (72577082555) 1099511627776 := root129_rup_cert (72577082555 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G031082P02AtanUp = N3.frac (72577082555) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (72577082555 : Int) * 1099511627776 = (72577082555 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G031082P02AtanRatio) = q11EdgeS001G031082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G031082P02AtanH0 : Rat := ((8725131440813342288581853476720104020640039612778465167897409445587909640873522950380081239135796121670933463046791198157 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS001G031082P02AtanH1 : Rat := ((9611857244648630572084827377216650601881360318663395407090433314277757628281836412698334842990107 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS001G031082P02AtanH2 : Rat := ((19072299916877562751013171765999960824442421828019399471899951557856082237 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS001G031082P02AtanH3 : Rat := ((9012504939949436768707217162580633108091775786095 : Rat) / (693 * 2 ^ 156))
def q11EdgeS001G031082P02AtanH4 : Rat := ((3312694279888117435325423 : Rat) / (99 * 2 ^ 78))
def q11EdgeS001G031082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G031082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G031082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G031082P02AtanP1 : Rat := ((1316858228012532790729 : Rat) / (1 * 2 ^ 78))
def q11EdgeS001G031082P02AtanP2 : Rat := ((1734115592684307801182728607267456908351441 : Rat) / (1 * 2 ^ 156))
def q11EdgeS001G031082P02AtanP3 : Rat := ((2283584386551160642295072531005576502722121662470941942438590489 : Rat) / (1 * 2 ^ 234))
def q11EdgeS001G031082P02AtanP4 : Rat := ((3007156888790848119984688604693423901792059563082514757445186158570285110532366776481 : Rat) / (1 * 2 ^ 312))
def q11EdgeS001G031082P02AtanP5 : Rat := ((3959999291928797385876654848446565867533591269674941131851133983519107376924245443051008522258708692044649 : Rat) / (1 * 2 ^ 390))
def q11EdgeS001G031082P02AtanP6 : Rat := ((5214757650500240670149295726698787656427711750616925949654456098388437603114975052101097688058491862855978113457140893041259121 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS001G031082P02AtanH6_exact : hsum (-q11EdgeS001G031082P02AtanDown ^ 2) 6 0 = q11EdgeS001G031082P02AtanH6 := by
  have hBridge1 : q11EdgeS001G031082P02AtanDown = N3.frac (36288541277) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (36288541277 : Int) * (36288541277 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1316858228012532790729 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G031082P02AtanDown * q11EdgeS001G031082P02AtanDown) = N3.frac (1316858228012532790729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082P02AtanDown ^ 2) = (q11EdgeS001G031082P02AtanDown * q11EdgeS001G031082P02AtanDown) := pow_two q11EdgeS001G031082P02AtanDown
  have hBridge8 : (q11EdgeS001G031082P02AtanDown ^ 2) = N3.frac (1316858228012532790729) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G031082P02AtanDown ^ 2)) = N3.frac (-1316858228012532790729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1316858228012532790729) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G031082P02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G031082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G031082P02AtanH5_exact : hsum (-q11EdgeS001G031082P02AtanDown ^ 2) 5 1 = q11EdgeS001G031082P02AtanH5 := by
  have hBridge1 : q11EdgeS001G031082P02AtanDown = N3.frac (36288541277) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (36288541277 : Int) * (36288541277 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1316858228012532790729 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G031082P02AtanDown * q11EdgeS001G031082P02AtanDown) = N3.frac (1316858228012532790729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082P02AtanDown ^ 2) = (q11EdgeS001G031082P02AtanDown * q11EdgeS001G031082P02AtanDown) := pow_two q11EdgeS001G031082P02AtanDown
  have hBridge8 : (q11EdgeS001G031082P02AtanDown ^ 2) = N3.frac (1316858228012532790729) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G031082P02AtanDown ^ 2)) = N3.frac (-1316858228012532790729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1316858228012532790729) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G031082P02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G031082P02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1316858228012532790729 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G031082P02AtanDown ^ 2)) * q11EdgeS001G031082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G031082P02AtanDown ^ 2)) * q11EdgeS001G031082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G031082P02AtanDown ^ 2)) * q11EdgeS001G031082P02AtanH6)) = q11EdgeS001G031082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G031082P02AtanDown ^ 2) 5 0 q11EdgeS001G031082P02AtanH6 q11EdgeS001G031082P02AtanH5 q11EdgeS001G031082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_dfaf1115fbda4c4d : q11EdgeS001G031082P02AtanH4 = N3.frac (3312694279888117435325423) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G031082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G031082P02AtanH4_exact : hsum (-q11EdgeS001G031082P02AtanDown ^ 2) 4 2 = q11EdgeS001G031082P02AtanH4 := by
  have hBridge1 : q11EdgeS001G031082P02AtanDown = N3.frac (36288541277) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (36288541277 : Int) * (36288541277 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1316858228012532790729 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G031082P02AtanDown * q11EdgeS001G031082P02AtanDown) = N3.frac (1316858228012532790729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082P02AtanDown ^ 2) = (q11EdgeS001G031082P02AtanDown * q11EdgeS001G031082P02AtanDown) := pow_two q11EdgeS001G031082P02AtanDown
  have hBridge8 : (q11EdgeS001G031082P02AtanDown ^ 2) = N3.frac (1316858228012532790729) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G031082P02AtanDown ^ 2)) = N3.frac (-1316858228012532790729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1316858228012532790729) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G031082P02AtanH4 = N3.frac (3312694279888117435325423) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_dfaf1115fbda4c4d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G031082P02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1316858228012532790729 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-1316858228012532790729 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G031082P02AtanDown ^ 2)) * q11EdgeS001G031082P02AtanH5) = N3.frac (-1316858228012532790729) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-1316858228012532790729 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3312694279888117435325423 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G031082P02AtanDown ^ 2)) * q11EdgeS001G031082P02AtanH5)) = N3.frac (3312694279888117435325423) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3312694279888117435325423 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3312694279888117435325423 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G031082P02AtanDown ^ 2)) * q11EdgeS001G031082P02AtanH5)) = q11EdgeS001G031082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G031082P02AtanDown ^ 2) 4 1 q11EdgeS001G031082P02AtanH5 q11EdgeS001G031082P02AtanH4 q11EdgeS001G031082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_570b8f5bac489e42 : q11EdgeS001G031082P02AtanH3 = N3.frac (9012504939949436768707217162580633108091775786095) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G031082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G031082P02AtanH3_exact : hsum (-q11EdgeS001G031082P02AtanDown ^ 2) 3 3 = q11EdgeS001G031082P02AtanH3 := by
  have hBridge1 : q11EdgeS001G031082P02AtanDown = N3.frac (36288541277) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (36288541277 : Int) * (36288541277 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1316858228012532790729 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G031082P02AtanDown * q11EdgeS001G031082P02AtanDown) = N3.frac (1316858228012532790729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082P02AtanDown ^ 2) = (q11EdgeS001G031082P02AtanDown * q11EdgeS001G031082P02AtanDown) := pow_two q11EdgeS001G031082P02AtanDown
  have hBridge8 : (q11EdgeS001G031082P02AtanDown ^ 2) = N3.frac (1316858228012532790729) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G031082P02AtanDown ^ 2)) = N3.frac (-1316858228012532790729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1316858228012532790729) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G031082P02AtanH3 = N3.frac (9012504939949436768707217162580633108091775786095) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_570b8f5bac489e42
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G031082P02AtanH4 = N3.frac (3312694279888117435325423) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_dfaf1115fbda4c4d
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1316858228012532790729 : Int) * (3312694279888117435325423 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-4362348719360719668297534264481153718472403367 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G031082P02AtanDown ^ 2)) * q11EdgeS001G031082P02AtanH4) = N3.frac (-4362348719360719668297534264481153718472403367) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-4362348719360719668297534264481153718472403367 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9012504939949436768707217162580633108091775786095 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G031082P02AtanDown ^ 2)) * q11EdgeS001G031082P02AtanH4)) = N3.frac (9012504939949436768707217162580633108091775786095) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9012504939949436768707217162580633108091775786095 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9012504939949436768707217162580633108091775786095 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G031082P02AtanDown ^ 2)) * q11EdgeS001G031082P02AtanH4)) = q11EdgeS001G031082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G031082P02AtanDown ^ 2) 3 2 q11EdgeS001G031082P02AtanH4 q11EdgeS001G031082P02AtanH3 q11EdgeS001G031082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_c9fbb2b428d5b741 : q11EdgeS001G031082P02AtanH2 = N3.frac (19072299916877562751013171765999960824442421828019399471899951557856082237) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G031082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G031082P02AtanH2_exact : hsum (-q11EdgeS001G031082P02AtanDown ^ 2) 2 4 = q11EdgeS001G031082P02AtanH2 := by
  have hBridge1 : q11EdgeS001G031082P02AtanDown = N3.frac (36288541277) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (36288541277 : Int) * (36288541277 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1316858228012532790729 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G031082P02AtanDown * q11EdgeS001G031082P02AtanDown) = N3.frac (1316858228012532790729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082P02AtanDown ^ 2) = (q11EdgeS001G031082P02AtanDown * q11EdgeS001G031082P02AtanDown) := pow_two q11EdgeS001G031082P02AtanDown
  have hBridge8 : (q11EdgeS001G031082P02AtanDown ^ 2) = N3.frac (1316858228012532790729) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G031082P02AtanDown ^ 2)) = N3.frac (-1316858228012532790729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1316858228012532790729) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G031082P02AtanH2 = N3.frac (19072299916877562751013171765999960824442421828019399471899951557856082237) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_c9fbb2b428d5b741
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G031082P02AtanH3 = N3.frac (9012504939949436768707217162580633108091775786095) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_570b8f5bac489e42
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1316858228012532790729 : Int) * (9012504939949436768707217162580633108091775786095 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-11868191285176013551194296846390745950410448567382411802113118103113255 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G031082P02AtanDown ^ 2)) * q11EdgeS001G031082P02AtanH3) = N3.frac (-11868191285176013551194296846390745950410448567382411802113118103113255) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-11868191285176013551194296846390745950410448567382411802113118103113255 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19072299916877562751013171765999960824442421828019399471899951557856082237 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G031082P02AtanDown ^ 2)) * q11EdgeS001G031082P02AtanH3)) = N3.frac (19072299916877562751013171765999960824442421828019399471899951557856082237) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19072299916877562751013171765999960824442421828019399471899951557856082237 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19072299916877562751013171765999960824442421828019399471899951557856082237 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G031082P02AtanDown ^ 2)) * q11EdgeS001G031082P02AtanH3)) = q11EdgeS001G031082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G031082P02AtanDown ^ 2) 2 3 q11EdgeS001G031082P02AtanH3 q11EdgeS001G031082P02AtanH2 q11EdgeS001G031082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_cbda9ac1f4dce69a : q11EdgeS001G031082P02AtanH1 = N3.frac (9611857244648630572084827377216650601881360318663395407090433314277757628281836412698334842990107) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G031082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G031082P02AtanH1_exact : hsum (-q11EdgeS001G031082P02AtanDown ^ 2) 1 5 = q11EdgeS001G031082P02AtanH1 := by
  have hBridge1 : q11EdgeS001G031082P02AtanDown = N3.frac (36288541277) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (36288541277 : Int) * (36288541277 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1316858228012532790729 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G031082P02AtanDown * q11EdgeS001G031082P02AtanDown) = N3.frac (1316858228012532790729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082P02AtanDown ^ 2) = (q11EdgeS001G031082P02AtanDown * q11EdgeS001G031082P02AtanDown) := pow_two q11EdgeS001G031082P02AtanDown
  have hBridge8 : (q11EdgeS001G031082P02AtanDown ^ 2) = N3.frac (1316858228012532790729) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G031082P02AtanDown ^ 2)) = N3.frac (-1316858228012532790729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1316858228012532790729) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G031082P02AtanH1 = N3.frac (9611857244648630572084827377216650601881360318663395407090433314277757628281836412698334842990107) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_cbda9ac1f4dce69a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G031082P02AtanH2 = N3.frac (19072299916877562751013171765999960824442421828019399471899951557856082237) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_c9fbb2b428d5b741
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1316858228012532790729 : Int) * (19072299916877562751013171765999960824442421828019399471899951557856082237 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-25115515072662963720836961165508352673810475562909082319070814763897775142537943850576135180773 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G031082P02AtanDown ^ 2)) * q11EdgeS001G031082P02AtanH2) = N3.frac (-25115515072662963720836961165508352673810475562909082319070814763897775142537943850576135180773) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-25115515072662963720836961165508352673810475562909082319070814763897775142537943850576135180773 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9611857244648630572084827377216650601881360318663395407090433314277757628281836412698334842990107 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G031082P02AtanDown ^ 2)) * q11EdgeS001G031082P02AtanH2)) = N3.frac (9611857244648630572084827377216650601881360318663395407090433314277757628281836412698334842990107) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9611857244648630572084827377216650601881360318663395407090433314277757628281836412698334842990107 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9611857244648630572084827377216650601881360318663395407090433314277757628281836412698334842990107 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G031082P02AtanDown ^ 2)) * q11EdgeS001G031082P02AtanH2)) = q11EdgeS001G031082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G031082P02AtanDown ^ 2) 1 4 q11EdgeS001G031082P02AtanH2 q11EdgeS001G031082P02AtanH1 q11EdgeS001G031082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_7a0d18caded7ff27 : q11EdgeS001G031082P02AtanH0 = N3.frac (8725131440813342288581853476720104020640039612778465167897409445587909640873522950380081239135796121670933463046791198157) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G031082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G031082P02AtanH0_exact : hsum (-q11EdgeS001G031082P02AtanDown ^ 2) 0 6 = q11EdgeS001G031082P02AtanH0 := by
  have hBridge1 : q11EdgeS001G031082P02AtanDown = N3.frac (36288541277) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (36288541277 : Int) * (36288541277 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1316858228012532790729 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G031082P02AtanDown * q11EdgeS001G031082P02AtanDown) = N3.frac (1316858228012532790729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082P02AtanDown ^ 2) = (q11EdgeS001G031082P02AtanDown * q11EdgeS001G031082P02AtanDown) := pow_two q11EdgeS001G031082P02AtanDown
  have hBridge8 : (q11EdgeS001G031082P02AtanDown ^ 2) = N3.frac (1316858228012532790729) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G031082P02AtanDown ^ 2)) = N3.frac (-1316858228012532790729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1316858228012532790729) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G031082P02AtanH0 = N3.frac (8725131440813342288581853476720104020640039612778465167897409445587909640873522950380081239135796121670933463046791198157) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_7a0d18caded7ff27
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G031082P02AtanH1 = N3.frac (9611857244648630572084827377216650601881360318663395407090433314277757628281836412698334842990107) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_cbda9ac1f4dce69a
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1316858228012532790729 : Int) * (9611857244648630572084827377216650601881360318663395407090433314277757628281836412698334842990107 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-12657453299097421533146455887743776774443367839952285186804099737621619173698474807146445547482770834344360083648318003 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G031082P02AtanDown ^ 2)) * q11EdgeS001G031082P02AtanH1) = N3.frac (-12657453299097421533146455887743776774443367839952285186804099737621619173698474807146445547482770834344360083648318003) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-12657453299097421533146455887743776774443367839952285186804099737621619173698474807146445547482770834344360083648318003 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8725131440813342288581853476720104020640039612778465167897409445587909640873522950380081239135796121670933463046791198157 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G031082P02AtanDown ^ 2)) * q11EdgeS001G031082P02AtanH1)) = N3.frac (8725131440813342288581853476720104020640039612778465167897409445587909640873522950380081239135796121670933463046791198157) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8725131440813342288581853476720104020640039612778465167897409445587909640873522950380081239135796121670933463046791198157 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8725131440813342288581853476720104020640039612778465167897409445587909640873522950380081239135796121670933463046791198157 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G031082P02AtanDown ^ 2)) * q11EdgeS001G031082P02AtanH1)) = q11EdgeS001G031082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G031082P02AtanDown ^ 2) 0 5 q11EdgeS001G031082P02AtanH1 q11EdgeS001G031082P02AtanH0 q11EdgeS001G031082P02AtanH1_exact hBridge33
theorem q11EdgeS001G031082P02AtanP0_exact : (q11EdgeS001G031082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G031082P02AtanP0 := by
  have hBridge1 : q11EdgeS001G031082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G031082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_6aad7f6131548320 : q11EdgeS001G031082P02AtanP1 = N3.frac (1316858228012532790729) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G031082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G031082P02AtanP1_exact : (q11EdgeS001G031082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G031082P02AtanP1 := by
  have hBridge1 : q11EdgeS001G031082P02AtanP1 = N3.frac (1316858228012532790729) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_6aad7f6131548320
  have hBridge2 : q11EdgeS001G031082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G031082P02AtanDown = N3.frac (36288541277) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (36288541277 : Int) * (36288541277 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1316858228012532790729 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G031082P02AtanDown * q11EdgeS001G031082P02AtanDown) = N3.frac (1316858228012532790729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G031082P02AtanDown ^ 2) = (q11EdgeS001G031082P02AtanDown * q11EdgeS001G031082P02AtanDown) := pow_two q11EdgeS001G031082P02AtanDown
  have hBridge10 : (q11EdgeS001G031082P02AtanDown ^ 2) = N3.frac (1316858228012532790729) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1316858228012532790729 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1316858228012532790729 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G031082P02AtanP0 * (q11EdgeS001G031082P02AtanDown ^ 2)) = N3.frac (1316858228012532790729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1316858228012532790729 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (1316858228012532790729 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G031082P02AtanP0 * (q11EdgeS001G031082P02AtanDown ^ 2)) = q11EdgeS001G031082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G031082P02AtanDown ^ 2) 0 q11EdgeS001G031082P02AtanP0 q11EdgeS001G031082P02AtanP1 q11EdgeS001G031082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_753b9fef6c8bcf20 : q11EdgeS001G031082P02AtanP2 = N3.frac (1734115592684307801182728607267456908351441) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G031082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G031082P02AtanP2_exact : (q11EdgeS001G031082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G031082P02AtanP2 := by
  have hBridge1 : q11EdgeS001G031082P02AtanP2 = N3.frac (1734115592684307801182728607267456908351441) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_753b9fef6c8bcf20
  have hBridge2 : q11EdgeS001G031082P02AtanP1 = N3.frac (1316858228012532790729) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_6aad7f6131548320
  have hBridge3 : q11EdgeS001G031082P02AtanDown = N3.frac (36288541277) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (36288541277 : Int) * (36288541277 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1316858228012532790729 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G031082P02AtanDown * q11EdgeS001G031082P02AtanDown) = N3.frac (1316858228012532790729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G031082P02AtanDown ^ 2) = (q11EdgeS001G031082P02AtanDown * q11EdgeS001G031082P02AtanDown) := pow_two q11EdgeS001G031082P02AtanDown
  have hBridge10 : (q11EdgeS001G031082P02AtanDown ^ 2) = N3.frac (1316858228012532790729) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1316858228012532790729 : Int) * (1316858228012532790729 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (1734115592684307801182728607267456908351441 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G031082P02AtanP1 * (q11EdgeS001G031082P02AtanDown ^ 2)) = N3.frac (1734115592684307801182728607267456908351441) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1734115592684307801182728607267456908351441 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (1734115592684307801182728607267456908351441 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G031082P02AtanP1 * (q11EdgeS001G031082P02AtanDown ^ 2)) = q11EdgeS001G031082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G031082P02AtanDown ^ 2) 1 q11EdgeS001G031082P02AtanP1 q11EdgeS001G031082P02AtanP2 q11EdgeS001G031082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_067eb9417ad8fa41 : q11EdgeS001G031082P02AtanP3 = N3.frac (2283584386551160642295072531005576502722121662470941942438590489) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G031082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G031082P02AtanP3_exact : (q11EdgeS001G031082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G031082P02AtanP3 := by
  have hBridge1 : q11EdgeS001G031082P02AtanP3 = N3.frac (2283584386551160642295072531005576502722121662470941942438590489) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_067eb9417ad8fa41
  have hBridge2 : q11EdgeS001G031082P02AtanP2 = N3.frac (1734115592684307801182728607267456908351441) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_753b9fef6c8bcf20
  have hBridge3 : q11EdgeS001G031082P02AtanDown = N3.frac (36288541277) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (36288541277 : Int) * (36288541277 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1316858228012532790729 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G031082P02AtanDown * q11EdgeS001G031082P02AtanDown) = N3.frac (1316858228012532790729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G031082P02AtanDown ^ 2) = (q11EdgeS001G031082P02AtanDown * q11EdgeS001G031082P02AtanDown) := pow_two q11EdgeS001G031082P02AtanDown
  have hBridge10 : (q11EdgeS001G031082P02AtanDown ^ 2) = N3.frac (1316858228012532790729) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1734115592684307801182728607267456908351441 : Int) * (1316858228012532790729 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (2283584386551160642295072531005576502722121662470941942438590489 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G031082P02AtanP2 * (q11EdgeS001G031082P02AtanDown ^ 2)) = N3.frac (2283584386551160642295072531005576502722121662470941942438590489) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2283584386551160642295072531005576502722121662470941942438590489 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (2283584386551160642295072531005576502722121662470941942438590489 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G031082P02AtanP2 * (q11EdgeS001G031082P02AtanDown ^ 2)) = q11EdgeS001G031082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G031082P02AtanDown ^ 2) 2 q11EdgeS001G031082P02AtanP2 q11EdgeS001G031082P02AtanP3 q11EdgeS001G031082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_c0bae87f502ac879 : q11EdgeS001G031082P02AtanP4 = N3.frac (3007156888790848119984688604693423901792059563082514757445186158570285110532366776481) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G031082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G031082P02AtanP4_exact : (q11EdgeS001G031082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G031082P02AtanP4 := by
  have hBridge1 : q11EdgeS001G031082P02AtanP4 = N3.frac (3007156888790848119984688604693423901792059563082514757445186158570285110532366776481) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_c0bae87f502ac879
  have hBridge2 : q11EdgeS001G031082P02AtanP3 = N3.frac (2283584386551160642295072531005576502722121662470941942438590489) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_067eb9417ad8fa41
  have hBridge3 : q11EdgeS001G031082P02AtanDown = N3.frac (36288541277) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (36288541277 : Int) * (36288541277 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1316858228012532790729 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G031082P02AtanDown * q11EdgeS001G031082P02AtanDown) = N3.frac (1316858228012532790729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G031082P02AtanDown ^ 2) = (q11EdgeS001G031082P02AtanDown * q11EdgeS001G031082P02AtanDown) := pow_two q11EdgeS001G031082P02AtanDown
  have hBridge10 : (q11EdgeS001G031082P02AtanDown ^ 2) = N3.frac (1316858228012532790729) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2283584386551160642295072531005576502722121662470941942438590489 : Int) * (1316858228012532790729 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (3007156888790848119984688604693423901792059563082514757445186158570285110532366776481 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G031082P02AtanP3 * (q11EdgeS001G031082P02AtanDown ^ 2)) = N3.frac (3007156888790848119984688604693423901792059563082514757445186158570285110532366776481) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3007156888790848119984688604693423901792059563082514757445186158570285110532366776481 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (3007156888790848119984688604693423901792059563082514757445186158570285110532366776481 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G031082P02AtanP3 * (q11EdgeS001G031082P02AtanDown ^ 2)) = q11EdgeS001G031082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G031082P02AtanDown ^ 2) 3 q11EdgeS001G031082P02AtanP3 q11EdgeS001G031082P02AtanP4 q11EdgeS001G031082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_2d98224d59313f82 : q11EdgeS001G031082P02AtanP5 = N3.frac (3959999291928797385876654848446565867533591269674941131851133983519107376924245443051008522258708692044649) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G031082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G031082P02AtanP5_exact : (q11EdgeS001G031082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G031082P02AtanP5 := by
  have hBridge1 : q11EdgeS001G031082P02AtanP5 = N3.frac (3959999291928797385876654848446565867533591269674941131851133983519107376924245443051008522258708692044649) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_2d98224d59313f82
  have hBridge2 : q11EdgeS001G031082P02AtanP4 = N3.frac (3007156888790848119984688604693423901792059563082514757445186158570285110532366776481) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_c0bae87f502ac879
  have hBridge3 : q11EdgeS001G031082P02AtanDown = N3.frac (36288541277) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (36288541277 : Int) * (36288541277 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1316858228012532790729 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G031082P02AtanDown * q11EdgeS001G031082P02AtanDown) = N3.frac (1316858228012532790729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G031082P02AtanDown ^ 2) = (q11EdgeS001G031082P02AtanDown * q11EdgeS001G031082P02AtanDown) := pow_two q11EdgeS001G031082P02AtanDown
  have hBridge10 : (q11EdgeS001G031082P02AtanDown ^ 2) = N3.frac (1316858228012532790729) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3007156888790848119984688604693423901792059563082514757445186158570285110532366776481 : Int) * (1316858228012532790729 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (3959999291928797385876654848446565867533591269674941131851133983519107376924245443051008522258708692044649 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G031082P02AtanP4 * (q11EdgeS001G031082P02AtanDown ^ 2)) = N3.frac (3959999291928797385876654848446565867533591269674941131851133983519107376924245443051008522258708692044649) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3959999291928797385876654848446565867533591269674941131851133983519107376924245443051008522258708692044649 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (3959999291928797385876654848446565867533591269674941131851133983519107376924245443051008522258708692044649 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G031082P02AtanP4 * (q11EdgeS001G031082P02AtanDown ^ 2)) = q11EdgeS001G031082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G031082P02AtanDown ^ 2) 4 q11EdgeS001G031082P02AtanP4 q11EdgeS001G031082P02AtanP5 q11EdgeS001G031082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_1aa8a35647f74e41 : q11EdgeS001G031082P02AtanP6 = N3.frac (5214757650500240670149295726698787656427711750616925949654456098388437603114975052101097688058491862855978113457140893041259121) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G031082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G031082P02AtanP6_exact : (q11EdgeS001G031082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G031082P02AtanP6 := by
  have hBridge1 : q11EdgeS001G031082P02AtanP6 = N3.frac (5214757650500240670149295726698787656427711750616925949654456098388437603114975052101097688058491862855978113457140893041259121) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_1aa8a35647f74e41
  have hBridge2 : q11EdgeS001G031082P02AtanP5 = N3.frac (3959999291928797385876654848446565867533591269674941131851133983519107376924245443051008522258708692044649) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_2d98224d59313f82
  have hBridge3 : q11EdgeS001G031082P02AtanDown = N3.frac (36288541277) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (36288541277 : Int) * (36288541277 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1316858228012532790729 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G031082P02AtanDown * q11EdgeS001G031082P02AtanDown) = N3.frac (1316858228012532790729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G031082P02AtanDown ^ 2) = (q11EdgeS001G031082P02AtanDown * q11EdgeS001G031082P02AtanDown) := pow_two q11EdgeS001G031082P02AtanDown
  have hBridge10 : (q11EdgeS001G031082P02AtanDown ^ 2) = N3.frac (1316858228012532790729) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3959999291928797385876654848446565867533591269674941131851133983519107376924245443051008522258708692044649 : Int) * (1316858228012532790729 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (5214757650500240670149295726698787656427711750616925949654456098388437603114975052101097688058491862855978113457140893041259121 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G031082P02AtanP5 * (q11EdgeS001G031082P02AtanDown ^ 2)) = N3.frac (5214757650500240670149295726698787656427711750616925949654456098388437603114975052101097688058491862855978113457140893041259121) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5214757650500240670149295726698787656427711750616925949654456098388437603114975052101097688058491862855978113457140893041259121 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (5214757650500240670149295726698787656427711750616925949654456098388437603114975052101097688058491862855978113457140893041259121 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G031082P02AtanP5 * (q11EdgeS001G031082P02AtanDown ^ 2)) = q11EdgeS001G031082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G031082P02AtanDown ^ 2) 5 q11EdgeS001G031082P02AtanP5 q11EdgeS001G031082P02AtanP6 q11EdgeS001G031082P02AtanP5_exact hBridge19
def q11EdgeS001G031082P02AtanSeries : QI := ⟨((1244011809276961420145110540975900786962853799811657635013199509933337292962464677665445554477728782595248702419781125352309453904897141999980024958203265803 : Rat) / (45045 * 2 ^ 507)), ((1244011809294128156775937950427495988191767659011401581393045765321655023254042506557446916444157361021157924197339357973056176802383265278684283109435440373 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS001G031082P02AtanShifted : QI := ⟨((1244011809276961420145110540975900786962853799811657635013199509933337292962464677665445554477728782595248702419781125352309453904897141999980024958203265803 : Rat) / (45045 * 2 ^ 507)), ((1244011809294128156775937950427495988191767659011401581393045765321655023254042506557446916444157361021157924197339357973056176802383265278684283109435440373 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS001G031082P02AtanPositive : QI := ⟨((541735565245348127624310720314792900785024763924054420713487922912965677911803733993178724224313706376682060491178752953949684505197025620315714741195520174611295647757471 : Rat) / (859165191650390625 * 2 ^ 507)), ((541735565245675557142537254826521406796437386420309292784167957275859431659641444165537641154631006414709404977705304360550983885248881223606554520033528967283563513056097 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS001G031082P02AtanValue : QI := ⟨((1654636877891 : Rat) / 1099511627776), ((1654636877893 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_6920181a3e1b7433 : q11EdgeS001G031082P02AtanSeries.lo = N3.frac (1244011809276961420145110540975900786962853799811657635013199509933337292962464677665445554477728782595248702419781125352309453904897141999980024958203265803) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G031082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b2d2a29688314714 : q11EdgeS001G031082P02AtanSeries.hi = N3.frac (1244011809294128156775937950427495988191767659011401581393045765321655023254042506557446916444157361021157924197339357973056176802383265278684283109435440373) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G031082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G031082P02AtanSeries_exact : atser q11EdgeS001G031082P02AtanRatio = q11EdgeS001G031082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G031082P02AtanRatio q11EdgeS001G031082P02AtanDown q11EdgeS001G031082P02AtanUp q11EdgeS001G031082P02AtanH0 q11EdgeS001G031082P02AtanP6 q11EdgeS001G031082P02AtanSeries
    q11EdgeS001G031082P02AtanDown_exact q11EdgeS001G031082P02AtanUp_exact q11EdgeS001G031082P02AtanH0_exact q11EdgeS001G031082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G031082P02AtanDown = N3.frac (36288541277) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G031082P02AtanUp = N3.frac (72577082555) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G031082P02AtanH0 = N3.frac (8725131440813342288581853476720104020640039612778465167897409445587909640873522950380081239135796121670933463046791198157) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_7a0d18caded7ff27
  have hBridge7 : q11EdgeS001G031082P02AtanP6 = N3.frac (5214757650500240670149295726698787656427711750616925949654456098388437603114975052101097688058491862855978113457140893041259121) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_1aa8a35647f74e41
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (36288541277 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 36288541277 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G031082P02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (36288541277 : Int) * (8725131440813342288581853476720104020640039612778465167897409445587909640873522950380081239135796121670933463046791198157 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (316622292437205454091532235683123453328729737447226429901951877967586544534985083921274400884992645369512183184894036576720580826489 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G031082P02AtanDown * q11EdgeS001G031082P02AtanH0) = N3.frac (316622292437205454091532235683123453328729737447226429901951877967586544534985083921274400884992645369512183184894036576720580826489) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (36288541277 : Int) * (5214757650500240670149295726698787656427711750616925949654456098388437603114975052101097688058491862855978113457140893041259121 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (189235948249729523257146859730788666816135112228920247538888154013353191140176715954995909030119851955617784876398046467532373676461237517 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G031082P02AtanDown * q11EdgeS001G031082P02AtanP6) = N3.frac (189235948249729523257146859730788666816135112228920247538888154013353191140176715954995909030119851955617784876398046467532373676461237517) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (189235948249729523257146859730788666816135112228920247538888154013353191140176715954995909030119851955617784876398046467532373676461237517 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (189235948249729523257146859730788666816135112228920247538888154013353191140176715954995909030119851955617784876398046467532373676461237517 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G031082P02AtanDown * q11EdgeS001G031082P02AtanP6) / (13 : Rat)) = N3.frac (189235948249729523257146859730788666816135112228920247538888154013353191140176715954995909030119851955617784876398046467532373676461237517) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((316622292437205454091532235683123453328729737447226429901951877967586544534985083921274400884992645369512183184894036576720580826489 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (189235948249729523257146859730788666816135112228920247538888154013353191140176715954995909030119851955617784876398046467532373676461237517 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1244011809276961420145110540975900786962853799811657635013199509933337292962464677665445554477728782595248702419781125352309453904897141999980024958203265803 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G031082P02AtanDown * q11EdgeS001G031082P02AtanH0) - ((q11EdgeS001G031082P02AtanDown * q11EdgeS001G031082P02AtanP6) / (13 : Rat))) = N3.frac (1244011809276961420145110540975900786962853799811657635013199509933337292962464677665445554477728782595248702419781125352309453904897141999980024958203265803) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((316622292437205454091532235683123453328729737447226429901951877967586544534985083921274400884992645369512183184894036576720580826489 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (189235948249729523257146859730788666816135112228920247538888154013353191140176715954995909030119851955617784876398046467532373676461237517 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1244011809276962731550231911601496958990591734177118670829527256350652737457371990203060155902370350716898281150355177783558647343359161999329602834579258613 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G031082P02AtanDown * q11EdgeS001G031082P02AtanH0) + ((q11EdgeS001G031082P02AtanDown * q11EdgeS001G031082P02AtanP6) / (13 : Rat))) = N3.frac (1244011809276962731550231911601496958990591734177118670829527256350652737457371990203060155902370350716898281150355177783558647343359161999329602834579258613) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((72577082555 : Int) * 549755813888 - (36288541277 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS001G031082P02AtanUp - q11EdgeS001G031082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((1244011809276962731550231911601496958990591734177118670829527256350652737457371990203060155902370350716898281150355177783558647343359161999329602834579258613 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1244011809294128156775937950427495988191767659011401581393045765321655023254042506557446916444157361021157924197339357973056176802383265278684283109435440373 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G031082P02AtanDown * q11EdgeS001G031082P02AtanH0) + ((q11EdgeS001G031082P02AtanDown * q11EdgeS001G031082P02AtanP6) / (13 : Rat))) + (q11EdgeS001G031082P02AtanUp - q11EdgeS001G031082P02AtanDown)) = N3.frac (1244011809294128156775937950427495988191767659011401581393045765321655023254042506557446916444157361021157924197339357973056176802383265278684283109435440373) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G031082P02AtanSeries.lo = N3.frac (1244011809276961420145110540975900786962853799811657635013199509933337292962464677665445554477728782595248702419781125352309453904897141999980024958203265803) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6920181a3e1b7433
  have hBridge52 : q11EdgeS001G031082P02AtanSeries.hi = N3.frac (1244011809294128156775937950427495988191767659011401581393045765321655023254042506557446916444157361021157924197339357973056176802383265278684283109435440373) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b2d2a29688314714
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (1244011809276961420145110540975900786962853799811657635013199509933337292962464677665445554477728782595248702419781125352309453904897141999980024958203265803 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1244011809276961420145110540975900786962853799811657635013199509933337292962464677665445554477728782595248702419781125352309453904897141999980024958203265803 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G031082P02AtanDown * q11EdgeS001G031082P02AtanH0) - ((q11EdgeS001G031082P02AtanDown * q11EdgeS001G031082P02AtanP6) / (13 : Rat))) = q11EdgeS001G031082P02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (1244011809294128156775937950427495988191767659011401581393045765321655023254042506557446916444157361021157924197339357973056176802383265278684283109435440373 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1244011809294128156775937950427495988191767659011401581393045765321655023254042506557446916444157361021157924197339357973056176802383265278684283109435440373 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G031082P02AtanDown * q11EdgeS001G031082P02AtanH0) + ((q11EdgeS001G031082P02AtanDown * q11EdgeS001G031082P02AtanP6) / (13 : Rat))) + (q11EdgeS001G031082P02AtanUp - q11EdgeS001G031082P02AtanDown)) = q11EdgeS001G031082P02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_ef0180883c5469fa : q11EdgeS001G031082P02AtanShifted.lo = N3.frac (1244011809276961420145110540975900786962853799811657635013199509933337292962464677665445554477728782595248702419781125352309453904897141999980024958203265803) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G031082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_27cb2a5e9151bd2a : q11EdgeS001G031082P02AtanShifted.hi = N3.frac (1244011809294128156775937950427495988191767659011401581393045765321655023254042506557446916444157361021157924197339357973056176802383265278684283109435440373) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G031082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G031082P02AtanShifted_exact : atanS q11EdgeS001G031082P02AtanReduced = q11EdgeS001G031082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G031082P02AtanReduced q11EdgeS001G031082P02AtanRatio q11EdgeS001G031082P02AtanIndex q11EdgeS001G031082P02AtanSeries q11EdgeS001G031082P02AtanShifted
    q11EdgeS001G031082P02AtanIndex_exact q11EdgeS001G031082P02AtanRatio_exact q11EdgeS001G031082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G031082P02AtanSeries.lo = N3.frac (1244011809276961420145110540975900786962853799811657635013199509933337292962464677665445554477728782595248702419781125352309453904897141999980024958203265803) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6920181a3e1b7433
  have hBridge5 : q11EdgeS001G031082P02AtanSeries.hi = N3.frac (1244011809294128156775937950427495988191767659011401581393045765321655023254042506557446916444157361021157924197339357973056176802383265278684283109435440373) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b2d2a29688314714
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (1244011809276961420145110540975900786962853799811657635013199509933337292962464677665445554477728782595248702419781125352309453904897141999980024958203265803 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1244011809276961420145110540975900786962853799811657635013199509933337292962464677665445554477728782595248702419781125352309453904897141999980024958203265803 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G031082P02AtanSeries.lo) = N3.frac (1244011809276961420145110540975900786962853799811657635013199509933337292962464677665445554477728782595248702419781125352309453904897141999980024958203265803) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (1244011809294128156775937950427495988191767659011401581393045765321655023254042506557446916444157361021157924197339357973056176802383265278684283109435440373 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1244011809294128156775937950427495988191767659011401581393045765321655023254042506557446916444157361021157924197339357973056176802383265278684283109435440373 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G031082P02AtanSeries.hi) = N3.frac (1244011809294128156775937950427495988191767659011401581393045765321655023254042506557446916444157361021157924197339357973056176802383265278684283109435440373) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G031082P02AtanShifted.lo = N3.frac (1244011809276961420145110540975900786962853799811657635013199509933337292962464677665445554477728782595248702419781125352309453904897141999980024958203265803) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ef0180883c5469fa
  have hBridge17 : q11EdgeS001G031082P02AtanShifted.hi = N3.frac (1244011809294128156775937950427495988191767659011401581393045765321655023254042506557446916444157361021157924197339357973056176802383265278684283109435440373) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_27cb2a5e9151bd2a
  have hInt18 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (1244011809276961420145110540975900786962853799811657635013199509933337292962464677665445554477728782595248702419781125352309453904897141999980024958203265803 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1244011809276961420145110540975900786962853799811657635013199509933337292962464677665445554477728782595248702419781125352309453904897141999980024958203265803 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G031082P02AtanSeries.lo) = q11EdgeS001G031082P02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (1244011809294128156775937950427495988191767659011401581393045765321655023254042506557446916444157361021157924197339357973056176802383265278684283109435440373 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1244011809294128156775937950427495988191767659011401581393045765321655023254042506557446916444157361021157924197339357973056176802383265278684283109435440373 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G031082P02AtanSeries.hi) = q11EdgeS001G031082P02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G031082P02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_d68ffd8d6e825d68 : q11EdgeS001G031082P02AtanPositive.lo = N3.frac (541735565245348127624310720314792900785024763924054420713487922912965677911803733993178724224313706376682060491178752953949684505197025620315714741195520174611295647757471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G031082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a4e4424ae35990c1 : q11EdgeS001G031082P02AtanPositive.hi = N3.frac (541735565245675557142537254826521406796437386420309292784167957275859431659641444165537641154631006414709404977705304360550983885248881223606554520033528967283563513056097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G031082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G031082P02AtanPositive_exact : atanP q11EdgeS001G031082P02AtanMagnitude = q11EdgeS001G031082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G031082P02AtanMagnitude q11EdgeS001G031082P02AtanReduced q11EdgeS001G031082P02AtanShifted q11EdgeS001G031082P02AtanPositive
    q11EdgeS001G031082P02AtanReduced_exact q11EdgeS001G031082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G031082P02AtanMagnitude = N3.frac (380888131598484547909) (25141843590000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25141843590000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25141843589999999999 rfl
  have hInt7 : (1 : Int) * 25141843590000000000 < (380888131598484547909 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 355746288008484547908 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G031082P02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G031082P02AtanShifted.lo = N3.frac (1244011809276961420145110540975900786962853799811657635013199509933337292962464677665445554477728782595248702419781125352309453904897141999980024958203265803) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ef0180883c5469fa
  have hBridge24 : q11EdgeS001G031082P02AtanShifted.hi = N3.frac (1244011809294128156775937950427495988191767659011401581393045765321655023254042506557446916444157361021157924197339357973056176802383265278684283109435440373) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_27cb2a5e9151bd2a
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (1244011809294128156775937950427495988191767659011401581393045765321655023254042506557446916444157361021157924197339357973056176802383265278684283109435440373 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (541735565245348127624310720314792900785024763924054420713487922912965677911803733993178724224313706376682060491178752953949684505197025620315714741195520174611295647757471 : Int) * 100000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G031082P02AtanShifted.hi) = N3.frac (541735565245348127624310720314792900785024763924054420713487922912965677911803733993178724224313706376682060491178752953949684505197025620315714741195520174611295647757471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (1244011809276961420145110540975900786962853799811657635013199509933337292962464677665445554477728782595248702419781125352309453904897141999980024958203265803 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (541735565245675557142537254826521406796437386420309292784167957275859431659641444165537641154631006414709404977705304360550983885248881223606554520033528967283563513056097 : Int) * 200000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G031082P02AtanShifted.lo) = N3.frac (541735565245675557142537254826521406796437386420309292784167957275859431659641444165537641154631006414709404977705304360550983885248881223606554520033528967283563513056097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G031082P02AtanPositive.lo = N3.frac (541735565245348127624310720314792900785024763924054420713487922912965677911803733993178724224313706376682060491178752953949684505197025620315714741195520174611295647757471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d68ffd8d6e825d68
  have hBridge46 : q11EdgeS001G031082P02AtanPositive.hi = N3.frac (541735565245675557142537254826521406796437386420309292784167957275859431659641444165537641154631006414709404977705304360550983885248881223606554520033528967283563513056097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a4e4424ae35990c1
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (541735565245348127624310720314792900785024763924054420713487922912965677911803733993178724224313706376682060491178752953949684505197025620315714741195520174611295647757471 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (541735565245348127624310720314792900785024763924054420713487922912965677911803733993178724224313706376682060491178752953949684505197025620315714741195520174611295647757471 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G031082P02AtanShifted.hi) = q11EdgeS001G031082P02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (541735565245675557142537254826521406796437386420309292784167957275859431659641444165537641154631006414709404977705304360550983885248881223606554520033528967283563513056097 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (541735565245675557142537254826521406796437386420309292784167957275859431659641444165537641154631006414709404977705304360550983885248881223606554520033528967283563513056097 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G031082P02AtanShifted.lo) = q11EdgeS001G031082P02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G031082P02AtanValue_exact : atanI q11EdgeS001G031082P02AtanArgument = q11EdgeS001G031082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G031082P02AtanArgument q11EdgeS001G031082P02AtanMagnitude q11EdgeS001G031082P02AtanPositive q11EdgeS001G031082P02AtanValue
    q11EdgeS001G031082P02AtanMagnitude_exact q11EdgeS001G031082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G031082P02AtanArgument = N3.frac (380888131598484547909) (25141843590000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25141843590000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25141843589999999999 rfl
  have hInt7 : (0 : Int) * 25141843590000000000 ≤ (380888131598484547909 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 380888131598484547909 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G031082P02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G031082P02AtanPositive.lo = N3.frac (541735565245348127624310720314792900785024763924054420713487922912965677911803733993178724224313706376682060491178752953949684505197025620315714741195520174611295647757471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d68ffd8d6e825d68
  have hBridge10 : q11EdgeS001G031082P02AtanPositive.hi = N3.frac (541735565245675557142537254826521406796437386420309292784167957275859431659641444165537641154631006414709404977705304360550983885248881223606554520033528967283563513056097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a4e4424ae35990c1
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1654636877891 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (541735565245348127624310720314792900785024763924054420713487922912965677911803733993178724224313706376682060491178752953949684505197025620315714741195520174611295647757471 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 34683421062095790345646727139995600757777448464409201305675065857373876019335263629642550786723016847869046624810499964111151239878853065603179519110225742201263275114496 rfl
  have hInt13 : (541735565245348127624310720314792900785024763924054420713487922912965677911803733993178724224313706376682060491178752953949684505197025620315714741195520174611295647757471 : Int) * 1099511627776 < ((1654636877891 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 325301637367302917014568433733049330422883296076630479949878790773217791117013772807654571549264172504820627902840729036402011165173411412148733384364974257798736724885503 rfl
  have hBridge14 : (rdn q11EdgeS001G031082P02AtanPositive.lo) = N3.frac (1654636877891) 1099511627776 := root129_rdn_cert (1654636877891 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1654636877893 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (541735565245675557142537254826521406796437386420309292784167957275859431659641444165537641154631006414709404977705304360550983885248881223606554520033528967283563513056097 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 34710925199865504691482574255844463627307558127413825659047486254723560769852502953885157435568063874686809413096384161113406498444336168042152065320767210190240871350271 rfl
  have hInt17 : (541735565245675557142537254826521406796437386420309292784167957275859431659641444165537641154631006414709404977705304360550983885248881223606554520033528967283563513056097 : Int) * 1099511627776 ≤ (1654636877893 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 325274133229533202668732586617200467553353186413625855596506370375868106366496533483411964900419125478002865114554844839399755906607928309709760838154432789809759128649728 rfl
  have hBridge18 : (rup q11EdgeS001G031082P02AtanPositive.hi) = N3.frac (1654636877893) 1099511627776 := root129_rup_cert (1654636877893 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G031082P02AtanValue.lo = N3.frac (1654636877891) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G031082P02AtanValue.hi = N3.frac (1654636877893) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1654636877891 : Int) * 1099511627776 = (1654636877891 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G031082P02AtanPositive.lo) = q11EdgeS001G031082P02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1654636877893 : Int) * 1099511627776 = (1654636877893 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G031082P02AtanPositive.hi) = q11EdgeS001G031082P02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G031082P02 : EV := ⟨⟨((-67147528311 : Rat) / 137438953472), ((-134295056621 : Rat) / 274877906944)⟩, ⟨((353687195423 : Rat) / 549755813888), ((707374390847 : Rat) / 1099511627776)⟩, ⟨((1654636877891 : Rat) / 1099511627776), ((1654636877893 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G031082P02AtU_exact : edge q11EdgeS001G031082P02U q11EdgeS001G031082Y = q11EdgeS001G031082P02 := by
  refine q11Edge082_exact q11EdgeS001G031082P02U q11EdgeS001G031082Y q11EdgeS001G031082P02LogArgument q11EdgeS001G031082P02AtanArgument q11EdgeS001G031082P02LogValue q11EdgeS001G031082P02AtanValue q11EdgeS001G031082P02
    q11EdgeS001G031082P02LogArgument_exact q11EdgeS001G031082P02AtanArgument_exact q11EdgeS001G031082P02LogValue_exact q11EdgeS001G031082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G031082P02U = N3.frac (380888131598484547909) (200602689021094205000) := rfl
  have hBridge5 : q11EdgeS001G031082Y = N3.frac (5028368718000000) (40120537804218841) := rfl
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
  have hInt17 : 0 < (200602689021094205000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 200602689021094204999 rfl
  have hInt18 : (0 : Int) * 200602689021094205000 ≤ (380888131598484547909 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 380888131598484547909 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G031082P02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (40120537804218841 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40120537804218840 rfl
  have hInt22 : (0 : Int) * 40120537804218841 ≤ (5028368718000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5028368718000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G031082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G031082P02LogValue.lo = N3.frac (353687195423) (274877906944) := rfl
  have hBridge25 : q11EdgeS001G031082P02LogValue.hi = N3.frac (707374390847) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (353687195423 : Int) * (549755813888 : Int) = (353687195423 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G031082P02LogValue.lo) = N3.frac (353687195423) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (707374390847 : Int) * (1099511627776 : Int) = (707374390847 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G031082P02LogValue.hi) = N3.frac (707374390847) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G031082P02AtanValue.lo = N3.frac (1654636877891) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G031082P02AtanValue.hi = N3.frac (1654636877893) (1099511627776) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((353687195423 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-196068618465 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G031082P02LogValue.lo) - (1 : Rat)) = N3.frac (-196068618465) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (200602689021094205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (22056498914182601334019063808000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (380888131598484547909 : Int) * (-196068618465 : Int) * (22056498914182601334019063808000 : Int) = (-14936041950445995479233546907937 : Int) * 200602689021094205000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS001G031082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G031082P02LogValue.lo) - (1 : Rat))) = N3.frac (-14936041950445995479233546907937) (22056498914182601334019063808000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (40120537804218841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (344632795534103145844047872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (5028368718000000 : Int) * (1654636877891 : Int) * (344632795534103145844047872 : Int) = (65000971222158517294828125 : Int) * 40120537804218841 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G031082Y * q11EdgeS001G031082P02AtanValue.lo) = N3.frac (65000971222158517294828125) (344632795534103145844047872) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (22056498914182601334019063808000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (344632795534103145844047872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (22056498914182601334019063808000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-14936041950445995479233546907937 : Int) * 344632795534103145844047872 + (65000971222158517294828125 : Int) * 22056498914182601334019063808000) * (22056498914182601334019063808000 : Int) = (-10775979792227850372364546907937 : Int) * 22056498914182601334019063808000 * 344632795534103145844047872 := rfl
  have hBridge57 : ((q11EdgeS001G031082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G031082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS001G031082Y * q11EdgeS001G031082P02AtanValue.lo)) = N3.frac (-10775979792227850372364546907937) (22056498914182601334019063808000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((707374390847 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-392137236929 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G031082P02LogValue.hi) - (1 : Rat)) = N3.frac (-392137236929) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (200602689021094205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (220564989141826013340190638080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (380888131598484547909 : Int) * (-392137236929 : Int) * (220564989141826013340190638080000 : Int) = (-149360419504079066660736984531461 : Int) * 200602689021094205000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS001G031082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G031082P02LogValue.hi) - (1 : Rat))) = N3.frac (-149360419504079066660736984531461) (220564989141826013340190638080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (40120537804218841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (344632795534103145844047872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (5028368718000000 : Int) * (1654636877893 : Int) * (344632795534103145844047872 : Int) = (65000971222237085556046875 : Int) * 40120537804218841 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G031082Y * q11EdgeS001G031082P02AtanValue.hi) = N3.frac (65000971222237085556046875) (344632795534103145844047872) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (220564989141826013340190638080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (344632795534103145844047872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (220564989141826013340190638080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-149360419504079066660736984531461 : Int) * 344632795534103145844047872 + (65000971222237085556046875 : Int) * 220564989141826013340190638080000) * (220564989141826013340190638080000 : Int) = (-107759797921847331904866984531461 : Int) * 220564989141826013340190638080000 * 344632795534103145844047872 := rfl
  have hBridge77 : ((q11EdgeS001G031082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G031082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS001G031082Y * q11EdgeS001G031082P02AtanValue.hi)) = N3.frac (-107759797921847331904866984531461) (220564989141826013340190638080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (22056498914182601334019063808000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-537180226488 : Int) * 22056498914182601334019063808000 ≤ (-10775979792227850372364546907937 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19209823597460938872645262245888 rfl
  have hInt80 : (-10775979792227850372364546907937 : Int) * 1099511627776 < ((-537180226488 : Int)+1) * 22056498914182601334019063808000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2846675316721662461373801562111 rfl
  have hBridge81 : (rdn ((q11EdgeS001G031082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G031082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS001G031082Y * q11EdgeS001G031082P02AtanValue.lo))) = N3.frac (-537180226488) 1099511627776 := root129_rdn_cert (-537180226488 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (220564989141826013340190638080000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-537180226484 : Int)-1) * 220564989141826013340190638080000 < (-107759797921847331904866984531461 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4481696865401377943768755339263 rfl
  have hInt84 : (-107759797921847331904866984531461 : Int) * 1099511627776 ≤ (-537180226484 : Int) * 220564989141826013340190638080000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 216083292276424635396421882740736 rfl
  have hBridge85 : (rup ((q11EdgeS001G031082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G031082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS001G031082Y * q11EdgeS001G031082P02AtanValue.hi))) = N3.frac (-537180226484) 1099511627776 := root129_rup_cert (-537180226484 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G031082P02.g.lo = N3.frac (-67147528311) (137438953472) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-537180226488 : Int) * 137438953472 = (-67147528311 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G031082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G031082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS001G031082Y * q11EdgeS001G031082P02AtanValue.lo))) = q11EdgeS001G031082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G031082P02.g.hi = N3.frac (-134295056621) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-537180226484 : Int) * 274877906944 = (-134295056621 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G031082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G031082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS001G031082Y * q11EdgeS001G031082P02AtanValue.hi))) = q11EdgeS001G031082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G031082P02.l.lo = N3.frac (353687195423) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (353687195423 : Int) * 549755813888 = (353687195423 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G031082P02LogValue.lo) = q11EdgeS001G031082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G031082P02.l.hi = N3.frac (707374390847) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (707374390847 : Int) * 1099511627776 = (707374390847 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G031082P02LogValue.hi) = q11EdgeS001G031082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G031082P02.a.lo = N3.frac (1654636877891) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1654636877891 : Int) * 1099511627776 = (1654636877891 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G031082P02AtanValue.lo = q11EdgeS001G031082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G031082P02.a.hi = N3.frac (1654636877893) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1654636877893 : Int) * 1099511627776 = (1654636877893 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G031082P02AtanValue.hi = q11EdgeS001G031082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G031082P02_exact : edge (q11EdgeS001G031082X - pinnedEdge 2) q11EdgeS001G031082Y = q11EdgeS001G031082P02 := by
  rw [q11EdgeS001G031082P02U_exact]
  exact q11EdgeS001G031082P02AtU_exact

end Li2Lean.P0.Q11Data
end
