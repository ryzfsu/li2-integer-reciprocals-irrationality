/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G031.Coordinates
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
def q11EdgeS002G031082F02U : Rat := ((39389356584967103869 : Rat) / 8058795039989405000)
def q11EdgeS002G031082F02LogArgument : Rat := ((1553988028731358857440549336885434769161 : Rat) / 64944177496557835733102512254025000000)
def q11EdgeS002G031082F02AtanArgument : Rat := ((39389356584967103869 : Rat) / 1570546578000000000)
theorem q11EdgeS002G031082F02U_exact : q11EdgeS002G031082X + frequencyEdge 2 = q11EdgeS002G031082F02U := by
  have hBridge1 : q11EdgeS002G031082X = N3.frac (19242368984993591369) (8058795039989405000) := rfl
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (8058795039989405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8058795039989405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((19242368984993591369 : Int) * 2 + (5 : Int) * 8058795039989405000) * (8058795039989405000 : Int) = (39389356584967103869 : Int) * 8058795039989405000 * 2 := rfl
  have hBridge7 : (q11EdgeS002G031082X + frequencyEdge 2) = N3.frac (39389356584967103869) (8058795039989405000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G031082F02U = N3.frac (39389356584967103869) (8058795039989405000) := rfl
  have hInt9 : (8058795039989405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8058795039989405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (39389356584967103869 : Int) * 8058795039989405000 = (39389356584967103869 : Int) * 8058795039989405000 := rfl
  have hBridge12 : (q11EdgeS002G031082X + frequencyEdge 2) = q11EdgeS002G031082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G031082F02LogArgument_exact : q11EdgeS002G031082F02U ^ 2 + q11EdgeS002G031082Y ^ 2 = q11EdgeS002G031082F02LogArgument := by
  have hBridge1 : q11EdgeS002G031082F02U = N3.frac (39389356584967103869) (8058795039989405000) := rfl
  have hInt2 : (8058795039989405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (8058795039989405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (64944177496557835733102512254025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (39389356584967103869 : Int) * (39389356584967103869 : Int) * (64944177496557835733102512254025000000 : Int) = (1551521412177691347356549336885434769161 : Int) * 8058795039989405000 * 8058795039989405000 := rfl
  have hBridge6 : (q11EdgeS002G031082F02U * q11EdgeS002G031082F02U) = N3.frac (1551521412177691347356549336885434769161) (64944177496557835733102512254025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082F02U ^ 2) = (q11EdgeS002G031082F02U * q11EdgeS002G031082F02U) := pow_two q11EdgeS002G031082F02U
  have hBridge8 : (q11EdgeS002G031082F02U ^ 2) = N3.frac (1551521412177691347356549336885434769161) (64944177496557835733102512254025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G031082Y = N3.frac (314109315600000) (1611759007997881) := rfl
  have hInt10 : (1611759007997881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1611759007997881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2597767099862313429324100490161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (314109315600000 : Int) * (314109315600000 : Int) * (2597767099862313429324100490161 : Int) = (98664662146700403360000000000 : Int) * 1611759007997881 * 1611759007997881 := rfl
  have hBridge14 : (q11EdgeS002G031082Y * q11EdgeS002G031082Y) = N3.frac (98664662146700403360000000000) (2597767099862313429324100490161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G031082Y ^ 2) = (q11EdgeS002G031082Y * q11EdgeS002G031082Y) := pow_two q11EdgeS002G031082Y
  have hBridge16 : (q11EdgeS002G031082Y ^ 2) = N3.frac (98664662146700403360000000000) (2597767099862313429324100490161) := hBridge15.trans hBridge14
  have hInt17 : (64944177496557835733102512254025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2597767099862313429324100490161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (64944177496557835733102512254025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((1551521412177691347356549336885434769161 : Int) * 2597767099862313429324100490161 + (98664662146700403360000000000 : Int) * 64944177496557835733102512254025000000) * (64944177496557835733102512254025000000 : Int) = (1553988028731358857440549336885434769161 : Int) * 64944177496557835733102512254025000000 * 2597767099862313429324100490161 := rfl
  have hBridge21 : ((q11EdgeS002G031082F02U ^ 2) + (q11EdgeS002G031082Y ^ 2)) = N3.frac (1553988028731358857440549336885434769161) (64944177496557835733102512254025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G031082F02LogArgument = N3.frac (1553988028731358857440549336885434769161) (64944177496557835733102512254025000000) := rfl
  have hInt23 : (64944177496557835733102512254025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (64944177496557835733102512254025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1553988028731358857440549336885434769161 : Int) * 64944177496557835733102512254025000000 = (1553988028731358857440549336885434769161 : Int) * 64944177496557835733102512254025000000 := rfl
  have hBridge26 : ((q11EdgeS002G031082F02U ^ 2) + (q11EdgeS002G031082Y ^ 2)) = q11EdgeS002G031082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G031082F02AtanArgument_exact : q11EdgeS002G031082F02U / q11EdgeS002G031082Y = q11EdgeS002G031082F02AtanArgument := by
  have hBridge1 : q11EdgeS002G031082F02U = N3.frac (39389356584967103869) (8058795039989405000) := rfl
  have hBridge2 : q11EdgeS002G031082Y = N3.frac (314109315600000) (1611759007997881) := rfl
  have hInt3 : (8058795039989405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1611759007997881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1570546578000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (314109315600000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (39389356584967103869 : Int) * 1611759007997881 * (1570546578000000000 : Int) = (39389356584967103869 : Int) * 8058795039989405000 * (314109315600000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G031082F02U / q11EdgeS002G031082Y) = N3.frac (39389356584967103869) (1570546578000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G031082F02AtanArgument = N3.frac (39389356584967103869) (1570546578000000000) := rfl
  have hInt10 : (1570546578000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1570546578000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (39389356584967103869 : Int) * 1570546578000000000 = (39389356584967103869 : Int) * 1570546578000000000 := rfl
  have hBridge13 : (q11EdgeS002G031082F02U / q11EdgeS002G031082Y) = q11EdgeS002G031082F02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G031082F02LogK : Int := 5
def q11EdgeS002G031082F02LogDown : Rat := ((822161803451 : Rat) / 1099511627776)
def q11EdgeS002G031082F02LogUp : Rat := ((205540450863 : Rat) / 274877906944)
def q11EdgeS002G031082F02LogY : Rat := ((-277349824325 : Rat) / 1921673431227)
theorem q11EdgeS002G031082F02LogK_exact : logRed q11EdgeS002G031082F02LogArgument = q11EdgeS002G031082F02LogK := by
  have hBridge1 : q11EdgeS002G031082F02LogArgument = N3.frac (1553988028731358857440549336885434769161) (64944177496557835733102512254025000000) := rfl
  have hInt2 : (64944177496557835733102512254025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-4942418218046344079587208241566199559 : Int) * 1553988028731358857440549336885434769161 + (118262468475097285401620512322778264689 : Int) * 64944177496557835733102512254025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G031082F02LogArgument.num = (1553988028731358857440549336885434769161 : Int) ∧ q11EdgeS002G031082F02LogArgument.den = (64944177496557835733102512254025000000 : Nat) := N3.canonical hInt2 (-4942418218046344079587208241566199559) (118262468475097285401620512322778264689) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 130 ≤ 1553988028731358857440549336885434769161 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1553988028731358857440549336885434769161 : Nat) < 2 ^ (130 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1553988028731358857440549336885434769161 = 130 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 125 ≤ 64944177496557835733102512254025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (64944177496557835733102512254025000000 : Nat) < 2 ^ (125 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 64944177496557835733102512254025000000 = 125 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (64944177496557835733102512254025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2078213679889850743459280392128800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1553988028731358857440549336885434769161 : Int) * 1 * (2078213679889850743459280392128800000000 : Int) = (1553988028731358857440549336885434769161 : Int) * 64944177496557835733102512254025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS002G031082F02LogArgument / pow2z (5 : Int)) = N3.frac (1553988028731358857440549336885434769161) (2078213679889850743459280392128800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (2078213679889850743459280392128800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2078213679889850743459280392128799999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (1553988028731358857440549336885434769161 : Int) * 3 ≤ (4 : Int) * 2078213679889850743459280392128800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3650890633365326401515473557858895692517 rfl
  have hBridge42 : (q11EdgeS002G031082F02LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (2078213679889850743459280392128800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2078213679889850743459280392128799999999 rfl
  have hInt45 : (2 : Int) * 2078213679889850743459280392128800000000 ≤ (1553988028731358857440549336885434769161 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 505536726414375085403087226398704307483 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G031082F02LogArgument / pow2z (5 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (130 : Int) - 125 = 5 := rfl
  have he : (Nat.log2 q11EdgeS002G031082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G031082F02LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1553988028731358857440549336885434769161 : Int) - (Nat.log2 64944177496557835733102512254025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G031082F02LogArgument (5) he hBridge42 hBridge46
theorem q11EdgeS002G031082F02LogDown_exact : rdn (q11EdgeS002G031082F02LogArgument / pow2z q11EdgeS002G031082F02LogK) = q11EdgeS002G031082F02LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G031082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS002G031082F02LogK]
  have hBridge8 : pow2z q11EdgeS002G031082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G031082F02LogArgument = N3.frac (1553988028731358857440549336885434769161) (64944177496557835733102512254025000000) := rfl
  have hInt10 : (64944177496557835733102512254025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2078213679889850743459280392128800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1553988028731358857440549336885434769161 : Int) * 1 * (2078213679889850743459280392128800000000 : Int) = (1553988028731358857440549336885434769161 : Int) * 64944177496557835733102512254025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS002G031082F02LogArgument / pow2z q11EdgeS002G031082F02LogK) = N3.frac (1553988028731358857440549336885434769161) (2078213679889850743459280392128800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (2078213679889850743459280392128800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (822161803451 : Int) * 2078213679889850743459280392128800000000 ≤ (1553988028731358857440549336885434769161 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 54935287158820971245107989189115815936 rfl
  have hInt18 : (1553988028731358857440549336885434769161 : Int) * 1099511627776 < ((822161803451 : Int)+1) * 2078213679889850743459280392128800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2023278392731029772214172402939684184063 rfl
  have hBridge19 : (rdn (q11EdgeS002G031082F02LogArgument / pow2z q11EdgeS002G031082F02LogK)) = N3.frac (822161803451) 1099511627776 := root129_rdn_cert (822161803451 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G031082F02LogDown = N3.frac (822161803451) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (822161803451 : Int) * 1099511627776 = (822161803451 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G031082F02LogArgument / pow2z q11EdgeS002G031082F02LogK)) = q11EdgeS002G031082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G031082F02LogUp_exact : rup (q11EdgeS002G031082F02LogArgument / pow2z q11EdgeS002G031082F02LogK) = q11EdgeS002G031082F02LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G031082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS002G031082F02LogK]
  have hBridge8 : pow2z q11EdgeS002G031082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G031082F02LogArgument = N3.frac (1553988028731358857440549336885434769161) (64944177496557835733102512254025000000) := rfl
  have hInt10 : (64944177496557835733102512254025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2078213679889850743459280392128800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1553988028731358857440549336885434769161 : Int) * 1 * (2078213679889850743459280392128800000000 : Int) = (1553988028731358857440549336885434769161 : Int) * 64944177496557835733102512254025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS002G031082F02LogArgument / pow2z q11EdgeS002G031082F02LogK) = N3.frac (1553988028731358857440549336885434769161) (2078213679889850743459280392128800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (2078213679889850743459280392128800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((822161803452 : Int)-1) * 2078213679889850743459280392128800000000 < (1553988028731358857440549336885434769161 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54935287158820971245107989189115815935 rfl
  have hInt18 : (1553988028731358857440549336885434769161 : Int) * 1099511627776 ≤ (822161803452 : Int) * 2078213679889850743459280392128800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2023278392731029772214172402939684184064 rfl
  have hBridge19 : (rup (q11EdgeS002G031082F02LogArgument / pow2z q11EdgeS002G031082F02LogK)) = N3.frac (822161803452) 1099511627776 := root129_rup_cert (822161803452 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G031082F02LogUp = N3.frac (205540450863) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (822161803452 : Int) * 274877906944 = (205540450863 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G031082F02LogArgument / pow2z q11EdgeS002G031082F02LogK)) = q11EdgeS002G031082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G031082F02LogY_exact : logCoordinate q11EdgeS002G031082F02LogDown = q11EdgeS002G031082F02LogY := by
  have hBridge1 : q11EdgeS002G031082F02LogDown = N3.frac (822161803451) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((822161803451 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-277349824325 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G031082F02LogDown - (1 : Rat)) = N3.frac (-277349824325) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((822161803451 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1921673431227 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G031082F02LogDown + (1 : Rat)) = N3.frac (1921673431227) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1921673431227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1921673431227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-277349824325 : Int) * 1099511627776 * (1921673431227 : Int) = (-277349824325 : Int) * 1099511627776 * (1921673431227 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G031082F02LogDown - (1 : Rat)) / (q11EdgeS002G031082F02LogDown + (1 : Rat))) = N3.frac (-277349824325) (1921673431227) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G031082F02LogDown = ((q11EdgeS002G031082F02LogDown - (1 : Rat)) / (q11EdgeS002G031082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G031082F02LogDown = N3.frac (-277349824325) (1921673431227) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G031082F02LogY = N3.frac (-277349824325) (1921673431227) := rfl
  have hInt23 : (1921673431227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1921673431227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-277349824325 : Int) * 1921673431227 = (-277349824325 : Int) * 1921673431227 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G031082F02LogDown = q11EdgeS002G031082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G031082F02LogH0 : Rat := ((845257644353713283648206000433557655244728734202615393178185763226696770538363723400682293703933137867077430548309041616196 : Rat) / 839355677960988164364323022530978528405149996328128013384695862362997730551377107699002431069809582144102413681627782580571)
def q11EdgeS002G031082F02LogH1 : Rat := ((76725714585740756498025913594751493512686010983461307960418902307732756943826868433408141530951633 : Rat) / 227293418896520567002315256475809192637005748744081410997761624753404096859997448408620323699770899)
def q11EdgeS002G031082F02LogH2 : Rat := ((62480828671702872767429117708001599610977624079492126148259318355692138656 : Rat) / 307749739652504913526699254916427338087038357179925976773907759454135177655)
def q11EdgeS002G031082F02LogH3 : Rat := ((16942062938751755479062725891924756407428745010639 : Rat) / 116671977395899990812902312680521930577752030821973)
def q11EdgeS002G031082F02LogH4 : Rat := ((510042257587644959769524 : Rat) / 4513457393235696276220091)
def q11EdgeS002G031082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G031082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G031082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G031082F02LogP1 : Rat := ((76922925053108361705625 : Rat) / 3692828776283751498725529)
def q11EdgeS002G031082F02LogP2 : Rat := ((5917136398726126051529825989305495959156640625 : Rat) / 13636984370949349575534036547073991885711276329841)
def q11EdgeS002G031082F02LogP3 : Rat := ((455163439728229309927441353665670763771961212435450837039670166015625 : Rat) / 50359048306773531304368968986324473505151731174896978017548542456131210889)
def q11EdgeS002G031082F02LogP4 : Rat := ((35012503161129588182613572930562113270679210856967222513399512981177442086930005035400390625 : Rat) / 185967342733516827547348846207480248521186521699702972634532238434603351976361548697962083027085281)
def q11EdgeS002G031082F02LogP5 : Rat := ((2693264156585290909152679054575300863014784679439688806866495011444083847990849404340331254759424652957916259765625 : Rat) / 686745554695353952661718836616255159604213633359377465496569341933361779542035815390092898148026021754265611194059094838649)
def q11EdgeS002G031082F02LogP6 : Rat := ((207173756865233435704660021847961356256504493588985628671690591090542913750353588179964795685899505697625554867439444727957248687744140625 : Rat) / 2536033746363950070282438546738298787810296734620302349301910036550592491710124039899727174730211618043776569480841772268226515648629223065392170321)
theorem q11EdgeS002G031082F02LogH6_exact : hsum (q11EdgeS002G031082F02LogY ^ 2) 6 0 = q11EdgeS002G031082F02LogH6 := by
  have hBridge1 : q11EdgeS002G031082F02LogY = N3.frac (-277349824325) (1921673431227) := rfl
  have hInt2 : (1921673431227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1921673431227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3692828776283751498725529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-277349824325 : Int) * (-277349824325 : Int) * (3692828776283751498725529 : Int) = (76922925053108361705625 : Int) * 1921673431227 * 1921673431227 := rfl
  have hBridge6 : (q11EdgeS002G031082F02LogY * q11EdgeS002G031082F02LogY) = N3.frac (76922925053108361705625) (3692828776283751498725529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082F02LogY ^ 2) = (q11EdgeS002G031082F02LogY * q11EdgeS002G031082F02LogY) := pow_two q11EdgeS002G031082F02LogY
  have hBridge8 : (q11EdgeS002G031082F02LogY ^ 2) = N3.frac (76922925053108361705625) (3692828776283751498725529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G031082F02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G031082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G031082F02LogH5_exact : hsum (q11EdgeS002G031082F02LogY ^ 2) 5 1 = q11EdgeS002G031082F02LogH5 := by
  have hBridge1 : q11EdgeS002G031082F02LogY = N3.frac (-277349824325) (1921673431227) := rfl
  have hInt2 : (1921673431227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1921673431227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3692828776283751498725529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-277349824325 : Int) * (-277349824325 : Int) * (3692828776283751498725529 : Int) = (76922925053108361705625 : Int) * 1921673431227 * 1921673431227 := rfl
  have hBridge6 : (q11EdgeS002G031082F02LogY * q11EdgeS002G031082F02LogY) = N3.frac (76922925053108361705625) (3692828776283751498725529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082F02LogY ^ 2) = (q11EdgeS002G031082F02LogY * q11EdgeS002G031082F02LogY) := pow_two q11EdgeS002G031082F02LogY
  have hBridge8 : (q11EdgeS002G031082F02LogY ^ 2) = N3.frac (76922925053108361705625) (3692828776283751498725529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G031082F02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G031082F02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3692828776283751498725529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (76922925053108361705625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3692828776283751498725529 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G031082F02LogY ^ 2) * q11EdgeS002G031082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G031082F02LogY ^ 2) * q11EdgeS002G031082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G031082F02LogY ^ 2) * q11EdgeS002G031082F02LogH6)) = q11EdgeS002G031082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G031082F02LogY ^ 2) 5 0 q11EdgeS002G031082F02LogH6 q11EdgeS002G031082F02LogH5 q11EdgeS002G031082F02LogH6_exact hBridge32
theorem q11EdgeS002G031082F02LogH4_exact : hsum (q11EdgeS002G031082F02LogY ^ 2) 4 2 = q11EdgeS002G031082F02LogH4 := by
  have hBridge1 : q11EdgeS002G031082F02LogY = N3.frac (-277349824325) (1921673431227) := rfl
  have hInt2 : (1921673431227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1921673431227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3692828776283751498725529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-277349824325 : Int) * (-277349824325 : Int) * (3692828776283751498725529 : Int) = (76922925053108361705625 : Int) * 1921673431227 * 1921673431227 := rfl
  have hBridge6 : (q11EdgeS002G031082F02LogY * q11EdgeS002G031082F02LogY) = N3.frac (76922925053108361705625) (3692828776283751498725529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082F02LogY ^ 2) = (q11EdgeS002G031082F02LogY * q11EdgeS002G031082F02LogY) := pow_two q11EdgeS002G031082F02LogY
  have hBridge8 : (q11EdgeS002G031082F02LogY ^ 2) = N3.frac (76922925053108361705625) (3692828776283751498725529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G031082F02LogH4 = N3.frac (510042257587644959769524) (4513457393235696276220091) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G031082F02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3692828776283751498725529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (40621116539121266485980819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (76922925053108361705625 : Int) * (1 : Int) * (40621116539121266485980819 : Int) = (76922925053108361705625 : Int) * 3692828776283751498725529 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G031082F02LogY ^ 2) * q11EdgeS002G031082F02LogH5) = N3.frac (76922925053108361705625) (40621116539121266485980819) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40621116539121266485980819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4513457393235696276220091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 40621116539121266485980819 + (76922925053108361705625 : Int) * 9) * (4513457393235696276220091 : Int) = (510042257587644959769524 : Int) * 9 * 40621116539121266485980819 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G031082F02LogY ^ 2) * q11EdgeS002G031082F02LogH5)) = N3.frac (510042257587644959769524) (4513457393235696276220091) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4513457393235696276220091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4513457393235696276220091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (510042257587644959769524 : Int) * 4513457393235696276220091 = (510042257587644959769524 : Int) * 4513457393235696276220091 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G031082F02LogY ^ 2) * q11EdgeS002G031082F02LogH5)) = q11EdgeS002G031082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G031082F02LogY ^ 2) 4 1 q11EdgeS002G031082F02LogH5 q11EdgeS002G031082F02LogH4 q11EdgeS002G031082F02LogH5_exact hBridge32
theorem q11EdgeS002G031082F02LogH3_exact : hsum (q11EdgeS002G031082F02LogY ^ 2) 3 3 = q11EdgeS002G031082F02LogH3 := by
  have hBridge1 : q11EdgeS002G031082F02LogY = N3.frac (-277349824325) (1921673431227) := rfl
  have hInt2 : (1921673431227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1921673431227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3692828776283751498725529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-277349824325 : Int) * (-277349824325 : Int) * (3692828776283751498725529 : Int) = (76922925053108361705625 : Int) * 1921673431227 * 1921673431227 := rfl
  have hBridge6 : (q11EdgeS002G031082F02LogY * q11EdgeS002G031082F02LogY) = N3.frac (76922925053108361705625) (3692828776283751498725529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082F02LogY ^ 2) = (q11EdgeS002G031082F02LogY * q11EdgeS002G031082F02LogY) := pow_two q11EdgeS002G031082F02LogY
  have hBridge8 : (q11EdgeS002G031082F02LogY ^ 2) = N3.frac (76922925053108361705625) (3692828776283751498725529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G031082F02LogH3 = N3.frac (16942062938751755479062725891924756407428745010639) (116671977395899990812902312680521930577752030821973) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G031082F02LogH4 = N3.frac (510042257587644959769524) (4513457393235696276220091) := rfl
  have hInt19 : (3692828776283751498725529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4513457393235696276220091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (16667425342271427258986044668645990082536004403139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (76922925053108361705625 : Int) * (510042257587644959769524 : Int) * (16667425342271427258986044668645990082536004403139 : Int) = (39233942354332602868097317611252332127534372500 : Int) * 3692828776283751498725529 * 4513457393235696276220091 := rfl
  have hBridge23 : ((q11EdgeS002G031082F02LogY ^ 2) * q11EdgeS002G031082F02LogH4) = N3.frac (39233942354332602868097317611252332127534372500) (16667425342271427258986044668645990082536004403139) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (16667425342271427258986044668645990082536004403139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (116671977395899990812902312680521930577752030821973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 16667425342271427258986044668645990082536004403139 + (39233942354332602868097317611252332127534372500 : Int) * 7) * (116671977395899990812902312680521930577752030821973 : Int) = (16942062938751755479062725891924756407428745010639 : Int) * 7 * 16667425342271427258986044668645990082536004403139 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G031082F02LogY ^ 2) * q11EdgeS002G031082F02LogH4)) = N3.frac (16942062938751755479062725891924756407428745010639) (116671977395899990812902312680521930577752030821973) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (116671977395899990812902312680521930577752030821973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (116671977395899990812902312680521930577752030821973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (16942062938751755479062725891924756407428745010639 : Int) * 116671977395899990812902312680521930577752030821973 = (16942062938751755479062725891924756407428745010639 : Int) * 116671977395899990812902312680521930577752030821973 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G031082F02LogY ^ 2) * q11EdgeS002G031082F02LogH4)) = q11EdgeS002G031082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G031082F02LogY ^ 2) 3 2 q11EdgeS002G031082F02LogH4 q11EdgeS002G031082F02LogH3 q11EdgeS002G031082F02LogH4_exact hBridge32
theorem q11EdgeS002G031082F02LogH2_exact : hsum (q11EdgeS002G031082F02LogY ^ 2) 2 4 = q11EdgeS002G031082F02LogH2 := by
  have hBridge1 : q11EdgeS002G031082F02LogY = N3.frac (-277349824325) (1921673431227) := rfl
  have hInt2 : (1921673431227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1921673431227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3692828776283751498725529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-277349824325 : Int) * (-277349824325 : Int) * (3692828776283751498725529 : Int) = (76922925053108361705625 : Int) * 1921673431227 * 1921673431227 := rfl
  have hBridge6 : (q11EdgeS002G031082F02LogY * q11EdgeS002G031082F02LogY) = N3.frac (76922925053108361705625) (3692828776283751498725529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082F02LogY ^ 2) = (q11EdgeS002G031082F02LogY * q11EdgeS002G031082F02LogY) := pow_two q11EdgeS002G031082F02LogY
  have hBridge8 : (q11EdgeS002G031082F02LogY ^ 2) = N3.frac (76922925053108361705625) (3692828776283751498725529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G031082F02LogH2 = N3.frac (62480828671702872767429117708001599610977624079492126148259318355692138656) (307749739652504913526699254916427338087038357179925976773907759454135177655) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G031082F02LogH3 = N3.frac (16942062938751755479062725891924756407428745010639) (116671977395899990812902312680521930577752030821973) := rfl
  have hInt19 : (3692828776283751498725529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (116671977395899990812902312680521930577752030821973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (61549947930500982705339850983285467617407671435985195354781551890827035531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (76922925053108361705625 : Int) * (16942062938751755479062725891924756407428745010639 : Int) * (61549947930500982705339850983285467617407671435985195354781551890827035531 : Int) = (186176148240378012417853344943226398713990528701386158695553292973020625 : Int) * 3692828776283751498725529 * 116671977395899990812902312680521930577752030821973 := rfl
  have hBridge23 : ((q11EdgeS002G031082F02LogY ^ 2) * q11EdgeS002G031082F02LogH3) = N3.frac (186176148240378012417853344943226398713990528701386158695553292973020625) (61549947930500982705339850983285467617407671435985195354781551890827035531) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (61549947930500982705339850983285467617407671435985195354781551890827035531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (307749739652504913526699254916427338087038357179925976773907759454135177655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 61549947930500982705339850983285467617407671435985195354781551890827035531 + (186176148240378012417853344943226398713990528701386158695553292973020625 : Int) * 5) * (307749739652504913526699254916427338087038357179925976773907759454135177655 : Int) = (62480828671702872767429117708001599610977624079492126148259318355692138656 : Int) * 5 * 61549947930500982705339850983285467617407671435985195354781551890827035531 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G031082F02LogY ^ 2) * q11EdgeS002G031082F02LogH3)) = N3.frac (62480828671702872767429117708001599610977624079492126148259318355692138656) (307749739652504913526699254916427338087038357179925976773907759454135177655) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (307749739652504913526699254916427338087038357179925976773907759454135177655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (307749739652504913526699254916427338087038357179925976773907759454135177655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (62480828671702872767429117708001599610977624079492126148259318355692138656 : Int) * 307749739652504913526699254916427338087038357179925976773907759454135177655 = (62480828671702872767429117708001599610977624079492126148259318355692138656 : Int) * 307749739652504913526699254916427338087038357179925976773907759454135177655 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G031082F02LogY ^ 2) * q11EdgeS002G031082F02LogH3)) = q11EdgeS002G031082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G031082F02LogY ^ 2) 2 3 q11EdgeS002G031082F02LogH3 q11EdgeS002G031082F02LogH2 q11EdgeS002G031082F02LogH3_exact hBridge32
theorem q11EdgeS002G031082F02LogH1_exact : hsum (q11EdgeS002G031082F02LogY ^ 2) 1 5 = q11EdgeS002G031082F02LogH1 := by
  have hBridge1 : q11EdgeS002G031082F02LogY = N3.frac (-277349824325) (1921673431227) := rfl
  have hInt2 : (1921673431227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1921673431227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3692828776283751498725529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-277349824325 : Int) * (-277349824325 : Int) * (3692828776283751498725529 : Int) = (76922925053108361705625 : Int) * 1921673431227 * 1921673431227 := rfl
  have hBridge6 : (q11EdgeS002G031082F02LogY * q11EdgeS002G031082F02LogY) = N3.frac (76922925053108361705625) (3692828776283751498725529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082F02LogY ^ 2) = (q11EdgeS002G031082F02LogY * q11EdgeS002G031082F02LogY) := pow_two q11EdgeS002G031082F02LogY
  have hBridge8 : (q11EdgeS002G031082F02LogY ^ 2) = N3.frac (76922925053108361705625) (3692828776283751498725529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G031082F02LogH1 = N3.frac (76725714585740756498025913594751493512686010983461307960418902307732756943826868433408141530951633) (227293418896520567002315256475809192637005748744081410997761624753404096859997448408620323699770899) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G031082F02LogH2 = N3.frac (62480828671702872767429117708001599610977624079492126148259318355692138656) (307749739652504913526699254916427338087038357179925976773907759454135177655) := rfl
  have hInt19 : (3692828776283751498725529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (307749739652504913526699254916427338087038357179925976773907759454135177655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (227293418896520567002315256475809192637005748744081410997761624753404096859997448408620323699770899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (76922925053108361705625 : Int) * (62480828671702872767429117708001599610977624079492126148259318355692138656 : Int) * (227293418896520567002315256475809192637005748744081410997761624753404096859997448408620323699770899 : Int) = (961241620233900830587494769481762633684094735434170961165027389931391323827718963868033631028000 : Int) * 3692828776283751498725529 * 307749739652504913526699254916427338087038357179925976773907759454135177655 := rfl
  have hBridge23 : ((q11EdgeS002G031082F02LogY ^ 2) * q11EdgeS002G031082F02LogH2) = N3.frac (961241620233900830587494769481762633684094735434170961165027389931391323827718963868033631028000) (227293418896520567002315256475809192637005748744081410997761624753404096859997448408620323699770899) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (227293418896520567002315256475809192637005748744081410997761624753404096859997448408620323699770899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (227293418896520567002315256475809192637005748744081410997761624753404096859997448408620323699770899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 227293418896520567002315256475809192637005748744081410997761624753404096859997448408620323699770899 + (961241620233900830587494769481762633684094735434170961165027389931391323827718963868033631028000 : Int) * 3) * (227293418896520567002315256475809192637005748744081410997761624753404096859997448408620323699770899 : Int) = (76725714585740756498025913594751493512686010983461307960418902307732756943826868433408141530951633 : Int) * 3 * 227293418896520567002315256475809192637005748744081410997761624753404096859997448408620323699770899 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G031082F02LogY ^ 2) * q11EdgeS002G031082F02LogH2)) = N3.frac (76725714585740756498025913594751493512686010983461307960418902307732756943826868433408141530951633) (227293418896520567002315256475809192637005748744081410997761624753404096859997448408620323699770899) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (227293418896520567002315256475809192637005748744081410997761624753404096859997448408620323699770899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (227293418896520567002315256475809192637005748744081410997761624753404096859997448408620323699770899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (76725714585740756498025913594751493512686010983461307960418902307732756943826868433408141530951633 : Int) * 227293418896520567002315256475809192637005748744081410997761624753404096859997448408620323699770899 = (76725714585740756498025913594751493512686010983461307960418902307732756943826868433408141530951633 : Int) * 227293418896520567002315256475809192637005748744081410997761624753404096859997448408620323699770899 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G031082F02LogY ^ 2) * q11EdgeS002G031082F02LogH2)) = q11EdgeS002G031082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G031082F02LogY ^ 2) 1 4 q11EdgeS002G031082F02LogH2 q11EdgeS002G031082F02LogH1 q11EdgeS002G031082F02LogH2_exact hBridge32
theorem q11EdgeS002G031082F02LogH0_exact : hsum (q11EdgeS002G031082F02LogY ^ 2) 0 6 = q11EdgeS002G031082F02LogH0 := by
  have hBridge1 : q11EdgeS002G031082F02LogY = N3.frac (-277349824325) (1921673431227) := rfl
  have hInt2 : (1921673431227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1921673431227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3692828776283751498725529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-277349824325 : Int) * (-277349824325 : Int) * (3692828776283751498725529 : Int) = (76922925053108361705625 : Int) * 1921673431227 * 1921673431227 := rfl
  have hBridge6 : (q11EdgeS002G031082F02LogY * q11EdgeS002G031082F02LogY) = N3.frac (76922925053108361705625) (3692828776283751498725529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082F02LogY ^ 2) = (q11EdgeS002G031082F02LogY * q11EdgeS002G031082F02LogY) := pow_two q11EdgeS002G031082F02LogY
  have hBridge8 : (q11EdgeS002G031082F02LogY ^ 2) = N3.frac (76922925053108361705625) (3692828776283751498725529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G031082F02LogH0 = N3.frac (845257644353713283648206000433557655244728734202615393178185763226696770538363723400682293703933137867077430548309041616196) (839355677960988164364323022530978528405149996328128013384695862362997730551377107699002431069809582144102413681627782580571) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G031082F02LogH1 = N3.frac (76725714585740756498025913594751493512686010983461307960418902307732756943826868433408141530951633) (227293418896520567002315256475809192637005748744081410997761624753404096859997448408620323699770899) := rfl
  have hInt19 : (3692828776283751498725529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (227293418896520567002315256475809192637005748744081410997761624753404096859997448408620323699770899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (839355677960988164364323022530978528405149996328128013384695862362997730551377107699002431069809582144102413681627782580571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (76922925053108361705625 : Int) * (76725714585740756498025913594751493512686010983461307960418902307732756943826868433408141530951633 : Int) * (839355677960988164364323022530978528405149996328128013384695862362997730551377107699002431069809582144102413681627782580571 : Int) = (5901966392725119283882977902579126839578737874487379793489900863699039986986615701679862634123555722975016866681259035625 : Int) * 3692828776283751498725529 * 227293418896520567002315256475809192637005748744081410997761624753404096859997448408620323699770899 := rfl
  have hBridge23 : ((q11EdgeS002G031082F02LogY ^ 2) * q11EdgeS002G031082F02LogH1) = N3.frac (5901966392725119283882977902579126839578737874487379793489900863699039986986615701679862634123555722975016866681259035625) (839355677960988164364323022530978528405149996328128013384695862362997730551377107699002431069809582144102413681627782580571) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (839355677960988164364323022530978528405149996328128013384695862362997730551377107699002431069809582144102413681627782580571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (839355677960988164364323022530978528405149996328128013384695862362997730551377107699002431069809582144102413681627782580571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 839355677960988164364323022530978528405149996328128013384695862362997730551377107699002431069809582144102413681627782580571 + (5901966392725119283882977902579126839578737874487379793489900863699039986986615701679862634123555722975016866681259035625 : Int) * 1) * (839355677960988164364323022530978528405149996328128013384695862362997730551377107699002431069809582144102413681627782580571 : Int) = (845257644353713283648206000433557655244728734202615393178185763226696770538363723400682293703933137867077430548309041616196 : Int) * 1 * 839355677960988164364323022530978528405149996328128013384695862362997730551377107699002431069809582144102413681627782580571 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G031082F02LogY ^ 2) * q11EdgeS002G031082F02LogH1)) = N3.frac (845257644353713283648206000433557655244728734202615393178185763226696770538363723400682293703933137867077430548309041616196) (839355677960988164364323022530978528405149996328128013384695862362997730551377107699002431069809582144102413681627782580571) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (839355677960988164364323022530978528405149996328128013384695862362997730551377107699002431069809582144102413681627782580571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (839355677960988164364323022530978528405149996328128013384695862362997730551377107699002431069809582144102413681627782580571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (845257644353713283648206000433557655244728734202615393178185763226696770538363723400682293703933137867077430548309041616196 : Int) * 839355677960988164364323022530978528405149996328128013384695862362997730551377107699002431069809582144102413681627782580571 = (845257644353713283648206000433557655244728734202615393178185763226696770538363723400682293703933137867077430548309041616196 : Int) * 839355677960988164364323022530978528405149996328128013384695862362997730551377107699002431069809582144102413681627782580571 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G031082F02LogY ^ 2) * q11EdgeS002G031082F02LogH1)) = q11EdgeS002G031082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G031082F02LogY ^ 2) 0 5 q11EdgeS002G031082F02LogH1 q11EdgeS002G031082F02LogH0 q11EdgeS002G031082F02LogH1_exact hBridge32
theorem q11EdgeS002G031082F02LogP0_exact : (q11EdgeS002G031082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G031082F02LogP0 := by
  have hBridge1 : q11EdgeS002G031082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G031082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G031082F02LogP1_exact : (q11EdgeS002G031082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G031082F02LogP1 := by
  have hBridge1 : q11EdgeS002G031082F02LogP1 = N3.frac (76922925053108361705625) (3692828776283751498725529) := rfl
  have hBridge2 : q11EdgeS002G031082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G031082F02LogY = N3.frac (-277349824325) (1921673431227) := rfl
  have hInt4 : (1921673431227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1921673431227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3692828776283751498725529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-277349824325 : Int) * (-277349824325 : Int) * (3692828776283751498725529 : Int) = (76922925053108361705625 : Int) * 1921673431227 * 1921673431227 := rfl
  have hBridge8 : (q11EdgeS002G031082F02LogY * q11EdgeS002G031082F02LogY) = N3.frac (76922925053108361705625) (3692828776283751498725529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G031082F02LogY ^ 2) = (q11EdgeS002G031082F02LogY * q11EdgeS002G031082F02LogY) := pow_two q11EdgeS002G031082F02LogY
  have hBridge10 : (q11EdgeS002G031082F02LogY ^ 2) = N3.frac (76922925053108361705625) (3692828776283751498725529) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3692828776283751498725529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3692828776283751498725529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (76922925053108361705625 : Int) * (3692828776283751498725529 : Int) = (76922925053108361705625 : Int) * 1 * 3692828776283751498725529 := rfl
  have hBridge15 : (q11EdgeS002G031082F02LogP0 * (q11EdgeS002G031082F02LogY ^ 2)) = N3.frac (76922925053108361705625) (3692828776283751498725529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3692828776283751498725529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3692828776283751498725529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (76922925053108361705625 : Int) * 3692828776283751498725529 = (76922925053108361705625 : Int) * 3692828776283751498725529 := rfl
  have hBridge19 : (q11EdgeS002G031082F02LogP0 * (q11EdgeS002G031082F02LogY ^ 2)) = q11EdgeS002G031082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G031082F02LogY ^ 2) 0 q11EdgeS002G031082F02LogP0 q11EdgeS002G031082F02LogP1 q11EdgeS002G031082F02LogP0_exact hBridge19
theorem q11EdgeS002G031082F02LogP2_exact : (q11EdgeS002G031082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G031082F02LogP2 := by
  have hBridge1 : q11EdgeS002G031082F02LogP2 = N3.frac (5917136398726126051529825989305495959156640625) (13636984370949349575534036547073991885711276329841) := rfl
  have hBridge2 : q11EdgeS002G031082F02LogP1 = N3.frac (76922925053108361705625) (3692828776283751498725529) := rfl
  have hBridge3 : q11EdgeS002G031082F02LogY = N3.frac (-277349824325) (1921673431227) := rfl
  have hInt4 : (1921673431227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1921673431227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3692828776283751498725529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-277349824325 : Int) * (-277349824325 : Int) * (3692828776283751498725529 : Int) = (76922925053108361705625 : Int) * 1921673431227 * 1921673431227 := rfl
  have hBridge8 : (q11EdgeS002G031082F02LogY * q11EdgeS002G031082F02LogY) = N3.frac (76922925053108361705625) (3692828776283751498725529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G031082F02LogY ^ 2) = (q11EdgeS002G031082F02LogY * q11EdgeS002G031082F02LogY) := pow_two q11EdgeS002G031082F02LogY
  have hBridge10 : (q11EdgeS002G031082F02LogY ^ 2) = N3.frac (76922925053108361705625) (3692828776283751498725529) := hBridge9.trans hBridge8
  have hInt11 : (3692828776283751498725529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3692828776283751498725529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13636984370949349575534036547073991885711276329841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (76922925053108361705625 : Int) * (76922925053108361705625 : Int) * (13636984370949349575534036547073991885711276329841 : Int) = (5917136398726126051529825989305495959156640625 : Int) * 3692828776283751498725529 * 3692828776283751498725529 := rfl
  have hBridge15 : (q11EdgeS002G031082F02LogP1 * (q11EdgeS002G031082F02LogY ^ 2)) = N3.frac (5917136398726126051529825989305495959156640625) (13636984370949349575534036547073991885711276329841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13636984370949349575534036547073991885711276329841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13636984370949349575534036547073991885711276329841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5917136398726126051529825989305495959156640625 : Int) * 13636984370949349575534036547073991885711276329841 = (5917136398726126051529825989305495959156640625 : Int) * 13636984370949349575534036547073991885711276329841 := rfl
  have hBridge19 : (q11EdgeS002G031082F02LogP1 * (q11EdgeS002G031082F02LogY ^ 2)) = q11EdgeS002G031082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G031082F02LogY ^ 2) 1 q11EdgeS002G031082F02LogP1 q11EdgeS002G031082F02LogP2 q11EdgeS002G031082F02LogP1_exact hBridge19
theorem q11EdgeS002G031082F02LogP3_exact : (q11EdgeS002G031082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G031082F02LogP3 := by
  have hBridge1 : q11EdgeS002G031082F02LogP3 = N3.frac (455163439728229309927441353665670763771961212435450837039670166015625) (50359048306773531304368968986324473505151731174896978017548542456131210889) := rfl
  have hBridge2 : q11EdgeS002G031082F02LogP2 = N3.frac (5917136398726126051529825989305495959156640625) (13636984370949349575534036547073991885711276329841) := rfl
  have hBridge3 : q11EdgeS002G031082F02LogY = N3.frac (-277349824325) (1921673431227) := rfl
  have hInt4 : (1921673431227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1921673431227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3692828776283751498725529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-277349824325 : Int) * (-277349824325 : Int) * (3692828776283751498725529 : Int) = (76922925053108361705625 : Int) * 1921673431227 * 1921673431227 := rfl
  have hBridge8 : (q11EdgeS002G031082F02LogY * q11EdgeS002G031082F02LogY) = N3.frac (76922925053108361705625) (3692828776283751498725529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G031082F02LogY ^ 2) = (q11EdgeS002G031082F02LogY * q11EdgeS002G031082F02LogY) := pow_two q11EdgeS002G031082F02LogY
  have hBridge10 : (q11EdgeS002G031082F02LogY ^ 2) = N3.frac (76922925053108361705625) (3692828776283751498725529) := hBridge9.trans hBridge8
  have hInt11 : (13636984370949349575534036547073991885711276329841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3692828776283751498725529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (50359048306773531304368968986324473505151731174896978017548542456131210889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5917136398726126051529825989305495959156640625 : Int) * (76922925053108361705625 : Int) * (50359048306773531304368968986324473505151731174896978017548542456131210889 : Int) = (455163439728229309927441353665670763771961212435450837039670166015625 : Int) * 13636984370949349575534036547073991885711276329841 * 3692828776283751498725529 := rfl
  have hBridge15 : (q11EdgeS002G031082F02LogP2 * (q11EdgeS002G031082F02LogY ^ 2)) = N3.frac (455163439728229309927441353665670763771961212435450837039670166015625) (50359048306773531304368968986324473505151731174896978017548542456131210889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (50359048306773531304368968986324473505151731174896978017548542456131210889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (50359048306773531304368968986324473505151731174896978017548542456131210889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (455163439728229309927441353665670763771961212435450837039670166015625 : Int) * 50359048306773531304368968986324473505151731174896978017548542456131210889 = (455163439728229309927441353665670763771961212435450837039670166015625 : Int) * 50359048306773531304368968986324473505151731174896978017548542456131210889 := rfl
  have hBridge19 : (q11EdgeS002G031082F02LogP2 * (q11EdgeS002G031082F02LogY ^ 2)) = q11EdgeS002G031082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G031082F02LogY ^ 2) 2 q11EdgeS002G031082F02LogP2 q11EdgeS002G031082F02LogP3 q11EdgeS002G031082F02LogP2_exact hBridge19
theorem q11EdgeS002G031082F02LogP4_exact : (q11EdgeS002G031082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G031082F02LogP4 := by
  have hBridge1 : q11EdgeS002G031082F02LogP4 = N3.frac (35012503161129588182613572930562113270679210856967222513399512981177442086930005035400390625) (185967342733516827547348846207480248521186521699702972634532238434603351976361548697962083027085281) := rfl
  have hBridge2 : q11EdgeS002G031082F02LogP3 = N3.frac (455163439728229309927441353665670763771961212435450837039670166015625) (50359048306773531304368968986324473505151731174896978017548542456131210889) := rfl
  have hBridge3 : q11EdgeS002G031082F02LogY = N3.frac (-277349824325) (1921673431227) := rfl
  have hInt4 : (1921673431227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1921673431227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3692828776283751498725529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-277349824325 : Int) * (-277349824325 : Int) * (3692828776283751498725529 : Int) = (76922925053108361705625 : Int) * 1921673431227 * 1921673431227 := rfl
  have hBridge8 : (q11EdgeS002G031082F02LogY * q11EdgeS002G031082F02LogY) = N3.frac (76922925053108361705625) (3692828776283751498725529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G031082F02LogY ^ 2) = (q11EdgeS002G031082F02LogY * q11EdgeS002G031082F02LogY) := pow_two q11EdgeS002G031082F02LogY
  have hBridge10 : (q11EdgeS002G031082F02LogY ^ 2) = N3.frac (76922925053108361705625) (3692828776283751498725529) := hBridge9.trans hBridge8
  have hInt11 : (50359048306773531304368968986324473505151731174896978017548542456131210889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3692828776283751498725529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (185967342733516827547348846207480248521186521699702972634532238434603351976361548697962083027085281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (455163439728229309927441353665670763771961212435450837039670166015625 : Int) * (76922925053108361705625 : Int) * (185967342733516827547348846207480248521186521699702972634532238434603351976361548697962083027085281 : Int) = (35012503161129588182613572930562113270679210856967222513399512981177442086930005035400390625 : Int) * 50359048306773531304368968986324473505151731174896978017548542456131210889 * 3692828776283751498725529 := rfl
  have hBridge15 : (q11EdgeS002G031082F02LogP3 * (q11EdgeS002G031082F02LogY ^ 2)) = N3.frac (35012503161129588182613572930562113270679210856967222513399512981177442086930005035400390625) (185967342733516827547348846207480248521186521699702972634532238434603351976361548697962083027085281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (185967342733516827547348846207480248521186521699702972634532238434603351976361548697962083027085281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (185967342733516827547348846207480248521186521699702972634532238434603351976361548697962083027085281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (35012503161129588182613572930562113270679210856967222513399512981177442086930005035400390625 : Int) * 185967342733516827547348846207480248521186521699702972634532238434603351976361548697962083027085281 = (35012503161129588182613572930562113270679210856967222513399512981177442086930005035400390625 : Int) * 185967342733516827547348846207480248521186521699702972634532238434603351976361548697962083027085281 := rfl
  have hBridge19 : (q11EdgeS002G031082F02LogP3 * (q11EdgeS002G031082F02LogY ^ 2)) = q11EdgeS002G031082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G031082F02LogY ^ 2) 3 q11EdgeS002G031082F02LogP3 q11EdgeS002G031082F02LogP4 q11EdgeS002G031082F02LogP3_exact hBridge19
theorem q11EdgeS002G031082F02LogP5_exact : (q11EdgeS002G031082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G031082F02LogP5 := by
  have hBridge1 : q11EdgeS002G031082F02LogP5 = N3.frac (2693264156585290909152679054575300863014784679439688806866495011444083847990849404340331254759424652957916259765625) (686745554695353952661718836616255159604213633359377465496569341933361779542035815390092898148026021754265611194059094838649) := rfl
  have hBridge2 : q11EdgeS002G031082F02LogP4 = N3.frac (35012503161129588182613572930562113270679210856967222513399512981177442086930005035400390625) (185967342733516827547348846207480248521186521699702972634532238434603351976361548697962083027085281) := rfl
  have hBridge3 : q11EdgeS002G031082F02LogY = N3.frac (-277349824325) (1921673431227) := rfl
  have hInt4 : (1921673431227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1921673431227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3692828776283751498725529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-277349824325 : Int) * (-277349824325 : Int) * (3692828776283751498725529 : Int) = (76922925053108361705625 : Int) * 1921673431227 * 1921673431227 := rfl
  have hBridge8 : (q11EdgeS002G031082F02LogY * q11EdgeS002G031082F02LogY) = N3.frac (76922925053108361705625) (3692828776283751498725529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G031082F02LogY ^ 2) = (q11EdgeS002G031082F02LogY * q11EdgeS002G031082F02LogY) := pow_two q11EdgeS002G031082F02LogY
  have hBridge10 : (q11EdgeS002G031082F02LogY ^ 2) = N3.frac (76922925053108361705625) (3692828776283751498725529) := hBridge9.trans hBridge8
  have hInt11 : (185967342733516827547348846207480248521186521699702972634532238434603351976361548697962083027085281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3692828776283751498725529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (686745554695353952661718836616255159604213633359377465496569341933361779542035815390092898148026021754265611194059094838649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (35012503161129588182613572930562113270679210856967222513399512981177442086930005035400390625 : Int) * (76922925053108361705625 : Int) * (686745554695353952661718836616255159604213633359377465496569341933361779542035815390092898148026021754265611194059094838649 : Int) = (2693264156585290909152679054575300863014784679439688806866495011444083847990849404340331254759424652957916259765625 : Int) * 185967342733516827547348846207480248521186521699702972634532238434603351976361548697962083027085281 * 3692828776283751498725529 := rfl
  have hBridge15 : (q11EdgeS002G031082F02LogP4 * (q11EdgeS002G031082F02LogY ^ 2)) = N3.frac (2693264156585290909152679054575300863014784679439688806866495011444083847990849404340331254759424652957916259765625) (686745554695353952661718836616255159604213633359377465496569341933361779542035815390092898148026021754265611194059094838649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (686745554695353952661718836616255159604213633359377465496569341933361779542035815390092898148026021754265611194059094838649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (686745554695353952661718836616255159604213633359377465496569341933361779542035815390092898148026021754265611194059094838649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2693264156585290909152679054575300863014784679439688806866495011444083847990849404340331254759424652957916259765625 : Int) * 686745554695353952661718836616255159604213633359377465496569341933361779542035815390092898148026021754265611194059094838649 = (2693264156585290909152679054575300863014784679439688806866495011444083847990849404340331254759424652957916259765625 : Int) * 686745554695353952661718836616255159604213633359377465496569341933361779542035815390092898148026021754265611194059094838649 := rfl
  have hBridge19 : (q11EdgeS002G031082F02LogP4 * (q11EdgeS002G031082F02LogY ^ 2)) = q11EdgeS002G031082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G031082F02LogY ^ 2) 4 q11EdgeS002G031082F02LogP4 q11EdgeS002G031082F02LogP5 q11EdgeS002G031082F02LogP4_exact hBridge19
theorem q11EdgeS002G031082F02LogP6_exact : (q11EdgeS002G031082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G031082F02LogP6 := by
  have hBridge1 : q11EdgeS002G031082F02LogP6 = N3.frac (207173756865233435704660021847961356256504493588985628671690591090542913750353588179964795685899505697625554867439444727957248687744140625) (2536033746363950070282438546738298787810296734620302349301910036550592491710124039899727174730211618043776569480841772268226515648629223065392170321) := rfl
  have hBridge2 : q11EdgeS002G031082F02LogP5 = N3.frac (2693264156585290909152679054575300863014784679439688806866495011444083847990849404340331254759424652957916259765625) (686745554695353952661718836616255159604213633359377465496569341933361779542035815390092898148026021754265611194059094838649) := rfl
  have hBridge3 : q11EdgeS002G031082F02LogY = N3.frac (-277349824325) (1921673431227) := rfl
  have hInt4 : (1921673431227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1921673431227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3692828776283751498725529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-277349824325 : Int) * (-277349824325 : Int) * (3692828776283751498725529 : Int) = (76922925053108361705625 : Int) * 1921673431227 * 1921673431227 := rfl
  have hBridge8 : (q11EdgeS002G031082F02LogY * q11EdgeS002G031082F02LogY) = N3.frac (76922925053108361705625) (3692828776283751498725529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G031082F02LogY ^ 2) = (q11EdgeS002G031082F02LogY * q11EdgeS002G031082F02LogY) := pow_two q11EdgeS002G031082F02LogY
  have hBridge10 : (q11EdgeS002G031082F02LogY ^ 2) = N3.frac (76922925053108361705625) (3692828776283751498725529) := hBridge9.trans hBridge8
  have hInt11 : (686745554695353952661718836616255159604213633359377465496569341933361779542035815390092898148026021754265611194059094838649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3692828776283751498725529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2536033746363950070282438546738298787810296734620302349301910036550592491710124039899727174730211618043776569480841772268226515648629223065392170321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2693264156585290909152679054575300863014784679439688806866495011444083847990849404340331254759424652957916259765625 : Int) * (76922925053108361705625 : Int) * (2536033746363950070282438546738298787810296734620302349301910036550592491710124039899727174730211618043776569480841772268226515648629223065392170321 : Int) = (207173756865233435704660021847961356256504493588985628671690591090542913750353588179964795685899505697625554867439444727957248687744140625 : Int) * 686745554695353952661718836616255159604213633359377465496569341933361779542035815390092898148026021754265611194059094838649 * 3692828776283751498725529 := rfl
  have hBridge15 : (q11EdgeS002G031082F02LogP5 * (q11EdgeS002G031082F02LogY ^ 2)) = N3.frac (207173756865233435704660021847961356256504493588985628671690591090542913750353588179964795685899505697625554867439444727957248687744140625) (2536033746363950070282438546738298787810296734620302349301910036550592491710124039899727174730211618043776569480841772268226515648629223065392170321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2536033746363950070282438546738298787810296734620302349301910036550592491710124039899727174730211618043776569480841772268226515648629223065392170321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2536033746363950070282438546738298787810296734620302349301910036550592491710124039899727174730211618043776569480841772268226515648629223065392170321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (207173756865233435704660021847961356256504493588985628671690591090542913750353588179964795685899505697625554867439444727957248687744140625 : Int) * 2536033746363950070282438546738298787810296734620302349301910036550592491710124039899727174730211618043776569480841772268226515648629223065392170321 = (207173756865233435704660021847961356256504493588985628671690591090542913750353588179964795685899505697625554867439444727957248687744140625 : Int) * 2536033746363950070282438546738298787810296734620302349301910036550592491710124039899727174730211618043776569480841772268226515648629223065392170321 := rfl
  have hBridge19 : (q11EdgeS002G031082F02LogP5 * (q11EdgeS002G031082F02LogY ^ 2)) = q11EdgeS002G031082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G031082F02LogY ^ 2) 5 q11EdgeS002G031082F02LogP5 q11EdgeS002G031082F02LogP6 q11EdgeS002G031082F02LogP5_exact hBridge19
def q11EdgeS002G031082F02LogPositive : QI := ⟨((3491006300535 : Rat) / 1099511627776), ((1745503150295 : Rat) / 549755813888)⟩
theorem q11EdgeS002G031082F02LogPositive_exact : logPos q11EdgeS002G031082F02LogArgument q11EdgeS002G031082F02LogK = q11EdgeS002G031082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G031082F02LogArgument q11EdgeS002G031082F02LogK q11EdgeS002G031082F02LogDown q11EdgeS002G031082F02LogUp q11EdgeS002G031082F02LogY q11EdgeS002G031082F02LogH0 q11EdgeS002G031082F02LogP6 q11EdgeS002G031082F02LogPositive
    q11EdgeS002G031082F02LogDown_exact q11EdgeS002G031082F02LogUp_exact q11EdgeS002G031082F02LogY_exact q11EdgeS002G031082F02LogH0_exact q11EdgeS002G031082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G031082F02LogDown = N3.frac (822161803451) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G031082F02LogUp = N3.frac (205540450863) (274877906944) := rfl
  have hBridge6 : q11EdgeS002G031082F02LogY = N3.frac (-277349824325) (1921673431227) := rfl
  have hBridge7 : q11EdgeS002G031082F02LogH0 = N3.frac (845257644353713283648206000433557655244728734202615393178185763226696770538363723400682293703933137867077430548309041616196) (839355677960988164364323022530978528405149996328128013384695862362997730551377107699002431069809582144102413681627782580571) := rfl
  have hBridge8 : q11EdgeS002G031082F02LogP6 = N3.frac (207173756865233435704660021847961356256504493588985628671690591090542913750353588179964795685899505697625554867439444727957248687744140625) (2536033746363950070282438546738298787810296734620302349301910036550592491710124039899727174730211618043776569480841772268226515648629223065392170321) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (822161803451 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 822161803450 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G031082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1921673431227 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1921673431226 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-277349824325 : Int) * 1 < (0 : Int) * 1921673431227 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 277349824324 rfl
  have hBridge16 : q11EdgeS002G031082F02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G031082F02LogY) = N3.frac (277349824325) (1921673431227) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-277349824325) (1921673431227))
  have hInt18 : (1921673431227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (839355677960988164364323022530978528405149996328128013384695862362997730551377107699002431069809582144102413681627782580571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1612967505687156948861524870010097138582187677461480210454667479756931577070278853161961120438935532088380396861666250522257414154890617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-277349824325 : Int) * (845257644353713283648206000433557655244728734202615393178185763226696770538363723400682293703933137867077430548309041616196 : Int) * (1612967505687156948861524870010097138582187677461480210454667479756931577070278853161961120438935532088380396861666250522257414154890617 : Int) = (-234432059170865707381248829321658089516884429313374998253510624853140394458860014358132125743923909348979930563745901118061074674767700 : Int) * 1921673431227 * 839355677960988164364323022530978528405149996328128013384695862362997730551377107699002431069809582144102413681627782580571 := rfl
  have hBridge22 : (q11EdgeS002G031082F02LogY * q11EdgeS002G031082F02LogH0) = N3.frac (-234432059170865707381248829321658089516884429313374998253510624853140394458860014358132125743923909348979930563745901118061074674767700) (1612967505687156948861524870010097138582187677461480210454667479756931577070278853161961120438935532088380396861666250522257414154890617) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1612967505687156948861524870010097138582187677461480210454667479756931577070278853161961120438935532088380396861666250522257414154890617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1612967505687156948861524870010097138582187677461480210454667479756931577070278853161961120438935532088380396861666250522257414154890617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-234432059170865707381248829321658089516884429313374998253510624853140394458860014358132125743923909348979930563745901118061074674767700 : Int) * (1612967505687156948861524870010097138582187677461480210454667479756931577070278853161961120438935532088380396861666250522257414154890617 : Int) = (-468864118341731414762497658643316179033768858626749996507021249706280788917720028716264251487847818697959861127491802236122149349535400 : Int) * 1 * 1612967505687156948861524870010097138582187677461480210454667479756931577070278853161961120438935532088380396861666250522257414154890617 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G031082F02LogY * q11EdgeS002G031082F02LogH0)) = N3.frac (-468864118341731414762497658643316179033768858626749996507021249706280788917720028716264251487847818697959861127491802236122149349535400) (1612967505687156948861524870010097138582187677461480210454667479756931577070278853161961120438935532088380396861666250522257414154890617) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1921673431227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2536033746363950070282438546738298787810296734620302349301910036550592491710124039899727174730211618043776569480841772268226515648629223065392170321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4873428671082675366696961487111354040784147727978830256599170548083046056924417616807887772884980328066003665767596378554954582916563928587175342937136464013867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (277349824325 : Int) * (207173756865233435704660021847961356256504493588985628671690591090542913750353588179964795685899505697625554867439444727957248687744140625 : Int) * (4873428671082675366696961487111354040784147727978830256599170548083046056924417616807887772884980328066003665767596378554954582916563928587175342937136464013867 : Int) = (57459605071322756092803639643382744017130260935478252867043068539717487297534194588346632568168745784840784212114978657874490339656174182891845703125 : Int) * 1921673431227 * 2536033746363950070282438546738298787810296734620302349301910036550592491710124039899727174730211618043776569480841772268226515648629223065392170321 := rfl
  have hBridge32 : ((-q11EdgeS002G031082F02LogY) * q11EdgeS002G031082F02LogP6) = N3.frac (57459605071322756092803639643382744017130260935478252867043068539717487297534194588346632568168745784840784212114978657874490339656174182891845703125) (4873428671082675366696961487111354040784147727978830256599170548083046056924417616807887772884980328066003665767596378554954582916563928587175342937136464013867) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1921673431227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1921673431227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3692828776283751498725529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-277349824325 : Int) * (-277349824325 : Int) * (3692828776283751498725529 : Int) = (76922925053108361705625 : Int) * 1921673431227 * 1921673431227 := rfl
  have hBridge37 : (q11EdgeS002G031082F02LogY * q11EdgeS002G031082F02LogY) = N3.frac (76922925053108361705625) (3692828776283751498725529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G031082F02LogY ^ 2) = (q11EdgeS002G031082F02LogY * q11EdgeS002G031082F02LogY) := pow_two q11EdgeS002G031082F02LogY
  have hBridge39 : (q11EdgeS002G031082F02LogY ^ 2) = N3.frac (76922925053108361705625) (3692828776283751498725529) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3692828776283751498725529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3692828776283751498725529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3692828776283751498725529 - (76922925053108361705625 : Int) * 1) * (3692828776283751498725529 : Int) = (3615905851230643137019904 : Int) * 1 * 3692828776283751498725529 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G031082F02LogY ^ 2)) = N3.frac (3615905851230643137019904) (3692828776283751498725529) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (4873428671082675366696961487111354040784147727978830256599170548083046056924417616807887772884980328066003665767596378554954582916563928587175342937136464013867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3692828776283751498725529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4771913434084707113754451056093948424644934977853418938747535481475138052672992751970136431516305392532928688632528399560314777137885119166453208119341840596992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3615905851230643137019904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (57459605071322756092803639643382744017130260935478252867043068539717487297534194588346632568168745784840784212114978657874490339656174182891845703125 : Int) * 3692828776283751498725529 * (4771913434084707113754451056093948424644934977853418938747535481475138052672992751970136431516305392532928688632528399560314777137885119166453208119341840596992 : Int) = (57459605071322756092803639643382744017130260935478252867043068539717487297534194588346632568168745784840784212114978657874490339656174182891845703125 : Int) * 4873428671082675366696961487111354040784147727978830256599170548083046056924417616807887772884980328066003665767596378554954582916563928587175342937136464013867 * (3615905851230643137019904 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G031082F02LogY) * q11EdgeS002G031082F02LogP6) / ((1 : Rat) - (q11EdgeS002G031082F02LogY ^ 2))) = N3.frac (57459605071322756092803639643382744017130260935478252867043068539717487297534194588346632568168745784840784212114978657874490339656174182891845703125) (4771913434084707113754451056093948424644934977853418938747535481475138052672992751970136431516305392532928688632528399560314777137885119166453208119341840596992) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4771913434084707113754451056093948424644934977853418938747535481475138052672992751970136431516305392532928688632528399560314777137885119166453208119341840596992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2385956717042353556877225528046974212322467488926709469373767740737569026336496375985068215758152696266464344316264199780157388568942559583226604059670920298496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (57459605071322756092803639643382744017130260935478252867043068539717487297534194588346632568168745784840784212114978657874490339656174182891845703125 : Int) * (2385956717042353556877225528046974212322467488926709469373767740737569026336496375985068215758152696266464344316264199780157388568942559583226604059670920298496 : Int) = (57459605071322756092803639643382744017130260935478252867043068539717487297534194588346632568168745784840784212114978657874490339656174182891845703125 : Int) * 1 * 4771913434084707113754451056093948424644934977853418938747535481475138052672992751970136431516305392532928688632528399560314777137885119166453208119341840596992 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G031082F02LogY) * q11EdgeS002G031082F02LogP6) / ((1 : Rat) - (q11EdgeS002G031082F02LogY ^ 2)))) = N3.frac (57459605071322756092803639643382744017130260935478252867043068539717487297534194588346632568168745784840784212114978657874490339656174182891845703125) (2385956717042353556877225528046974212322467488926709469373767740737569026336496375985068215758152696266464344316264199780157388568942559583226604059670920298496) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge61 : (q11EdgeS002G031082F02LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS002G031082F02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G031082F02LogK : Rat) = N3.frac (5) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G031082F02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((205540450863 : Int) * 1099511627776 - (822161803451 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS002G031082F02LogUp - q11EdgeS002G031082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (822161803451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (822161803451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (822161803451 : Int) = (1 : Int) * 1099511627776 * (822161803451 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G031082F02LogUp - q11EdgeS002G031082F02LogDown) / q11EdgeS002G031082F02LogDown) = N3.frac (1) (822161803451) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (1612967505687156948861524870010097138582187677461480210454667479756931577070278853161961120438935532088380396861666250522257414154890617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2385956717042353556877225528046974212322467488926709469373767740737569026336496375985068215758152696266464344316264199780157388568942559583226604059670920298496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (26245523887465889125649480808516716335547142378193804163111445148113259289701460135835750373339679658931107787478906197581731274258368155415492644656380123283456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-468864118341731414762497658643316179033768858626749996507021249706280788917720028716264251487847818697959861127491802236122149349535400 : Int) * 2385956717042353556877225528046974212322467488926709469373767740737569026336496375985068215758152696266464344316264199780157388568942559583226604059670920298496 - (57459605071322756092803639643382744017130260935478252867043068539717487297534194588346632568168745784840784212114978657874490339656174182891845703125 : Int) * 1612967505687156948861524870010097138582187677461480210454667479756931577070278853161961120438935532088380396861666250522257414154890617) * (26245523887465889125649480808516716335547142378193804163111445148113259289701460135835750373339679658931107787478906197581731274258368155415492644656380123283456 : Int) = (-7629158290879890646187392076857444422335838349951463885681436128832214716068818565848873984749116743884359368647686201146364767247503338526434298353223589441575 : Int) * 1612967505687156948861524870010097138582187677461480210454667479756931577070278853161961120438935532088380396861666250522257414154890617 * 2385956717042353556877225528046974212322467488926709469373767740737569026336496375985068215758152696266464344316264199780157388568942559583226604059670920298496 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G031082F02LogY * q11EdgeS002G031082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G031082F02LogY) * q11EdgeS002G031082F02LogP6) / ((1 : Rat) - (q11EdgeS002G031082F02LogY ^ 2))))) = N3.frac (-7629158290879890646187392076857444422335838349951463885681436128832214716068818565848873984749116743884359368647686201146364767247503338526434298353223589441575) (26245523887465889125649480808516716335547142378193804163111445148113259289701460135835750373339679658931107787478906197581731274258368155415492644656380123283456) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G031082F02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (26245523887465889125649480808516716335547142378193804163111445148113259289701460135835750373339679658931107787478906197581731274258368155415492644656380123283456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (2502968205210293686451862412311240800432886350459461609183449282466245583505769742568564450582473722355948237178698177107022406984173598805951370683324825600000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-7629158290879890646187392076857444422335838349951463885681436128832214716068818565848873984749116743884359368647686201146364767247503338526434298353223589441575 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 26245523887465889125649480808516716335547142378193804163111445148113259289701460135835750373339679658931107787478906197581731274258368155415492644656380123283456) * (2502968205210293686451862412311240800432886350459461609183449282466245583505769742568564450582473722355948237178698177107022406984173598805951370683324825600000000000000000000 : Int) = (7947053540582512978733766961102870535272390310210227540466572718657820675356821436214173438468820038606952427721665419414272932045991547648387546190879252758631356634713829001 : Int) * 26245523887465889125649480808516716335547142378193804163111445148113259289701460135835750373339679658931107787478906197581731274258368155415492644656380123283456 * 200000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G031082F02LogY * q11EdgeS002G031082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G031082F02LogY) * q11EdgeS002G031082F02LogP6) / ((1 : Rat) - (q11EdgeS002G031082F02LogY ^ 2))))) + ((q11EdgeS002G031082F02LogK : Rat) * L2.lo)) = N3.frac (7947053540582512978733766961102870535272390310210227540466572718657820675356821436214173438468820038606952427721665419414272932045991547648387546190879252758631356634713829001) (2502968205210293686451862412311240800432886350459461609183449282466245583505769742568564450582473722355948237178698177107022406984173598805951370683324825600000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (1612967505687156948861524870010097138582187677461480210454667479756931577070278853161961120438935532088380396861666250522257414154890617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2385956717042353556877225528046974212322467488926709469373767740737569026336496375985068215758152696266464344316264199780157388568942559583226604059670920298496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (26245523887465889125649480808516716335547142378193804163111445148113259289701460135835750373339679658931107787478906197581731274258368155415492644656380123283456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-468864118341731414762497658643316179033768858626749996507021249706280788917720028716264251487847818697959861127491802236122149349535400 : Int) * 2385956717042353556877225528046974212322467488926709469373767740737569026336496375985068215758152696266464344316264199780157388568942559583226604059670920298496 + (57459605071322756092803639643382744017130260935478252867043068539717487297534194588346632568168745784840784212114978657874490339656174182891845703125 : Int) * 1612967505687156948861524870010097138582187677461480210454667479756931577070278853161961120438935532088380396861666250522257414154890617) * (26245523887465889125649480808516716335547142378193804163111445148113259289701460135835750373339679658931107787478906197581731274258368155415492644656380123283456 : Int) = (-7629158289615779334618291442815764350181417981574598145100914565757267208195033845303121703805490827384646961381188948479835236774264551053998466329602983972825 : Int) * 1612967505687156948861524870010097138582187677461480210454667479756931577070278853161961120438935532088380396861666250522257414154890617 * 2385956717042353556877225528046974212322467488926709469373767740737569026336496375985068215758152696266464344316264199780157388568942559583226604059670920298496 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G031082F02LogY * q11EdgeS002G031082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G031082F02LogY) * q11EdgeS002G031082F02LogP6) / ((1 : Rat) - (q11EdgeS002G031082F02LogY ^ 2))))) = N3.frac (-7629158289615779334618291442815764350181417981574598145100914565757267208195033845303121703805490827384646961381188948479835236774264551053998466329602983972825) (26245523887465889125649480808516716335547142378193804163111445148113259289701460135835750373339679658931107787478906197581731274258368155415492644656380123283456) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (26245523887465889125649480808516716335547142378193804163111445148113259289701460135835750373339679658931107787478906197581731274258368155415492644656380123283456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (822161803451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (26245523887465889125649480808516716335547142378193804163111445148113259289701460135835750373339679658931107787478906197581731274258368155415492644656380123283456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-7629158289615779334618291442815764350181417981574598145100914565757267208195033845303121703805490827384646961381188948479835236774264551053998466329602983972825 : Int) * 822161803451 + (1 : Int) * 26245523887465889125649480808516716335547142378193804163111445148113259289701460135835750373339679658931107787478906197581731274258368155415492644656380123283456) * (26245523887465889125649480808516716335547142378193804163111445148113259289701460135835750373339679658931107787478906197581731274258368155415492644656380123283456 : Int) = (-7629158289583856757119189594279078503784256424787427286632828148230029603307995448694896956023664736974878663152274991884555765036131893581998955747202802372569 : Int) * 26245523887465889125649480808516716335547142378193804163111445148113259289701460135835750373339679658931107787478906197581731274258368155415492644656380123283456 * 822161803451 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G031082F02LogY * q11EdgeS002G031082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G031082F02LogY) * q11EdgeS002G031082F02LogP6) / ((1 : Rat) - (q11EdgeS002G031082F02LogY ^ 2))))) + ((q11EdgeS002G031082F02LogUp - q11EdgeS002G031082F02LogDown) / q11EdgeS002G031082F02LogDown)) = N3.frac (-7629158289583856757119189594279078503784256424787427286632828148230029603307995448694896956023664736974878663152274991884555765036131893581998955747202802372569) (26245523887465889125649480808516716335547142378193804163111445148113259289701460135835750373339679658931107787478906197581731274258368155415492644656380123283456) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G031082F02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (26245523887465889125649480808516716335547142378193804163111445148113259289701460135835750373339679658931107787478906197581731274258368155415492644656380123283456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (2502968205210293686451862412311240800432886350459461609183449282466245583505769742568564450582473722355948237178698177107022406984173598805951370683324825600000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-7629158289583856757119189594279078503784256424787427286632828148230029603307995448694896956023664736974878663152274991884555765036131893581998955747202802372569 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 26245523887465889125649480808516716335547142378193804163111445148113259289701460135835750373339679658931107787478906197581731274258368155415492644656380123283456) * (2502968205210293686451862412311240800432886350459461609183449282466245583505769742568564450582473722355948237178698177107022406984173598805951370683324825600000000000000000000 : Int) = (7947053540706112402065926966864560232936634898032819339318190883911760698166458538617293796475674983559789366328128814299952610118803244266691226513270059705012302147798421879 : Int) * 26245523887465889125649480808516716335547142378193804163111445148113259289701460135835750373339679658931107787478906197581731274258368155415492644656380123283456 * 100000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G031082F02LogY * q11EdgeS002G031082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G031082F02LogY) * q11EdgeS002G031082F02LogP6) / ((1 : Rat) - (q11EdgeS002G031082F02LogY ^ 2))))) + ((q11EdgeS002G031082F02LogUp - q11EdgeS002G031082F02LogDown) / q11EdgeS002G031082F02LogDown)) + ((q11EdgeS002G031082F02LogK : Rat) * L2.hi)) = N3.frac (7947053540706112402065926966864560232936634898032819339318190883911760698166458538617293796475674983559789366328128814299952610118803244266691226513270059705012302147798421879) (2502968205210293686451862412311240800432886350459461609183449282466245583505769742568564450582473722355948237178698177107022406984173598805951370683324825600000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (2502968205210293686451862412311240800432886350459461609183449282466245583505769742568564450582473722355948237178698177107022406984173598805951370683324825600000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (3491006300535 : Int) * 2502968205210293686451862412311240800432886350459461609183449282466245583505769742568564450582473722355948237178698177107022406984173598805951370683324825600000000000000000000 ≤ (7947053540582512978733766961102870535272390310210227540466572718657820675356821436214173438468820038606952427721665419414272932045991547648387546190879252758631356634713829001 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 986846447027132374980472708771488660074306018375018674045861229026742125392501079598882280047847349681463392102462226253379189034467903713781173729239671349379552827225931776 rfl
  have hInt115 : (7947053540582512978733766961102870535272390310210227540466572718657820675356821436214173438468820038606952427721665419414272932045991547648387546190879252758631356634713829001 : Int) * 1099511627776 < ((3491006300535 : Int)+1) * 2502968205210293686451862412311240800432886350459461609183449282466245583505769742568564450582473722355948237178698177107022406984173598805951370683324825600000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1516121758183161311471389703539752140358580332084442935137588053439503458113268662969682170534626372674484845076235950853643217949705695092170196954085154250620447172774068223 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G031082F02LogY * q11EdgeS002G031082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G031082F02LogY) * q11EdgeS002G031082F02LogP6) / ((1 : Rat) - (q11EdgeS002G031082F02LogY ^ 2))))) + ((q11EdgeS002G031082F02LogK : Rat) * L2.lo))) = N3.frac (3491006300535) 1099511627776 := root129_rdn_cert (3491006300535 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (2502968205210293686451862412311240800432886350459461609183449282466245583505769742568564450582473722355948237178698177107022406984173598805951370683324825600000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((3491006300590 : Int)-1) * 2502968205210293686451862412311240800432886350459461609183449282466245583505769742568564450582473722355948237178698177107022406984173598805951370683324825600000000000000000000 < (7947053540706112402065926966864560232936634898032819339318190883911760698166458538617293796475674983559789366328128814299952610118803244266691226513270059705012302147798421879 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1725566505789435171700880662987357306914539356094748148109758852748140059179801154657357440002884258753402969765496932435012409812447675355863762463180442230983774903262511103 rfl
  have hInt119 : (7947053540706112402065926966864560232936634898032819339318190883911760698166458538617293796475674983559789366328128814299952610118803244266691226513270059705012302147798421879 : Int) * 1099511627776 ≤ (3491006300590 : Int) * 2502968205210293686451862412311240800432886350459461609183449282466245583505769742568564450582473722355948237178698177107022406984173598805951370683324825600000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 777401699420858514750981749323883493518346994364713461073690429718105524325968587911207010579589463602545267413201244672009997171725923450087608220144383369016225096737488896 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G031082F02LogY * q11EdgeS002G031082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G031082F02LogY) * q11EdgeS002G031082F02LogP6) / ((1 : Rat) - (q11EdgeS002G031082F02LogY ^ 2))))) + ((q11EdgeS002G031082F02LogUp - q11EdgeS002G031082F02LogDown) / q11EdgeS002G031082F02LogDown)) + ((q11EdgeS002G031082F02LogK : Rat) * L2.hi))) = N3.frac (3491006300590) 1099511627776 := root129_rup_cert (3491006300590 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G031082F02LogPositive.lo = N3.frac (3491006300535) (1099511627776) := rfl
  have hBridge122 : q11EdgeS002G031082F02LogPositive.hi = N3.frac (1745503150295) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (3491006300535 : Int) * 1099511627776 = (3491006300535 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G031082F02LogY * q11EdgeS002G031082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G031082F02LogY) * q11EdgeS002G031082F02LogP6) / ((1 : Rat) - (q11EdgeS002G031082F02LogY ^ 2))))) + ((q11EdgeS002G031082F02LogK : Rat) * L2.lo))) = q11EdgeS002G031082F02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (3491006300590 : Int) * 549755813888 = (1745503150295 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G031082F02LogY * q11EdgeS002G031082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G031082F02LogY) * q11EdgeS002G031082F02LogP6) / ((1 : Rat) - (q11EdgeS002G031082F02LogY ^ 2))))) + ((q11EdgeS002G031082F02LogUp - q11EdgeS002G031082F02LogDown) / q11EdgeS002G031082F02LogDown)) + ((q11EdgeS002G031082F02LogK : Rat) * L2.hi))) = q11EdgeS002G031082F02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G031082F02LogValue : QI := ⟨((3491006300535 : Rat) / 1099511627776), ((1745503150295 : Rat) / 549755813888)⟩
theorem q11EdgeS002G031082F02LogValue_exact : logI q11EdgeS002G031082F02LogArgument = q11EdgeS002G031082F02LogValue := by
  refine q11LogI082_exact q11EdgeS002G031082F02LogArgument q11EdgeS002G031082F02LogK q11EdgeS002G031082F02LogPositive q11EdgeS002G031082F02LogValue q11EdgeS002G031082F02LogK_exact q11EdgeS002G031082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G031082F02LogArgument = N3.frac (1553988028731358857440549336885434769161) (64944177496557835733102512254025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (64944177496557835733102512254025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 64944177496557835733102512254024999999 rfl
  have hInt7 : (0 : Int) * 64944177496557835733102512254025000000 < (1553988028731358857440549336885434769161 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1553988028731358857440549336885434769160 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G031082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G031082F02LogPositive.lo = N3.frac (3491006300535) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G031082F02LogPositive.hi = N3.frac (1745503150295) (549755813888) := rfl
  have hBridge11 : q11EdgeS002G031082F02LogValue.lo = N3.frac (3491006300535) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G031082F02LogValue.hi = N3.frac (1745503150295) (549755813888) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3491006300535 : Int) * 1099511627776 = (3491006300535 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G031082F02LogPositive.lo = q11EdgeS002G031082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1745503150295 : Int) * 549755813888 = (1745503150295 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS002G031082F02LogPositive.hi = q11EdgeS002G031082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G031082F02AtanMagnitude : Rat := ((39389356584967103869 : Rat) / 1570546578000000000)
def q11EdgeS002G031082F02AtanReduced : Rat := ((1570546578000000000 : Rat) / 39389356584967103869)
def q11EdgeS002G031082F02AtanRatio : Rat := ((1570546578000000000 : Rat) / 39389356584967103869)
def q11EdgeS002G031082F02AtanDown : Rat := ((43840122667 : Rat) / 1099511627776)
def q11EdgeS002G031082F02AtanUp : Rat := ((10960030667 : Rat) / 274877906944)
def q11EdgeS002G031082F02AtanIndex : Nat := 0
theorem q11EdgeS002G031082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G031082F02AtanArgument = q11EdgeS002G031082F02AtanMagnitude := by
  have hBridge1 : q11EdgeS002G031082F02AtanArgument = N3.frac (39389356584967103869) (1570546578000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1570546578000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1570546577999999999 rfl
  have hInt5 : (0 : Int) * 1570546578000000000 ≤ (39389356584967103869 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 39389356584967103869 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G031082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G031082F02AtanMagnitude = N3.frac (39389356584967103869) (1570546578000000000) := rfl
  have hInt8 : (1570546578000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1570546578000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (39389356584967103869 : Int) * 1570546578000000000 = (39389356584967103869 : Int) * 1570546578000000000 := rfl
  have hBridge11 : q11EdgeS002G031082F02AtanArgument = q11EdgeS002G031082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G031082F02AtanReduced_exact : q11AtanPArg082 q11EdgeS002G031082F02AtanMagnitude = q11EdgeS002G031082F02AtanReduced := by
  have hBridge1 : q11EdgeS002G031082F02AtanMagnitude = N3.frac (39389356584967103869) (1570546578000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1570546578000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1570546577999999999 rfl
  have hInt5 : (1 : Int) * 1570546578000000000 < (39389356584967103869 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37818810006967103868 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G031082F02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1570546578000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (39389356584967103869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (39389356584967103869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1570546578000000000 * (39389356584967103869 : Int) = (1570546578000000000 : Int) * 1 * (39389356584967103869 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G031082F02AtanMagnitude) = N3.frac (1570546578000000000) (39389356584967103869) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G031082F02AtanReduced = N3.frac (1570546578000000000) (39389356584967103869) := rfl
  have hInt14 : (39389356584967103869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (39389356584967103869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1570546578000000000 : Int) * 39389356584967103869 = (1570546578000000000 : Int) * 39389356584967103869 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G031082F02AtanMagnitude) = q11EdgeS002G031082F02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G031082F02AtanIndex_exact : atIdx q11EdgeS002G031082F02AtanReduced = q11EdgeS002G031082F02AtanIndex := by
  have hBridge1 : q11EdgeS002G031082F02AtanReduced = N3.frac (1570546578000000000) (39389356584967103869) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (39389356584967103869 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 39389356584967103868 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (1570546578000000000 : Int) * 8 < (1 : Int) * 39389356584967103869 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26824983960967103868 rfl
  have hBridge13 : q11EdgeS002G031082F02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G031082F02AtanIndex]
theorem q11EdgeS002G031082F02AtanRatio_exact : (q11EdgeS002G031082F02AtanReduced - (q11EdgeS002G031082F02AtanIndex : Rat) / 4) / (1 + q11EdgeS002G031082F02AtanReduced * ((q11EdgeS002G031082F02AtanIndex : Rat) / 4)) = q11EdgeS002G031082F02AtanRatio := by
  have hBridge1 : q11EdgeS002G031082F02AtanReduced = N3.frac (1570546578000000000) (39389356584967103869) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G031082F02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G031082F02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G031082F02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G031082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (39389356584967103869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (39389356584967103869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1570546578000000000 : Int) * 1 - (0 : Int) * 39389356584967103869) * (39389356584967103869 : Int) = (1570546578000000000 : Int) * 39389356584967103869 * 1 := rfl
  have hBridge16 : (q11EdgeS002G031082F02AtanReduced - ((q11EdgeS002G031082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (1570546578000000000) (39389356584967103869) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (39389356584967103869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1570546578000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 39389356584967103869 * 1 := rfl
  have hBridge22 : (q11EdgeS002G031082F02AtanReduced * ((q11EdgeS002G031082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G031082F02AtanReduced * ((q11EdgeS002G031082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (39389356584967103869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (39389356584967103869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1570546578000000000 : Int) * 1 * (39389356584967103869 : Int) = (1570546578000000000 : Int) * 39389356584967103869 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G031082F02AtanReduced - ((q11EdgeS002G031082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G031082F02AtanReduced * ((q11EdgeS002G031082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1570546578000000000) (39389356584967103869) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G031082F02AtanRatio = N3.frac (1570546578000000000) (39389356584967103869) := rfl
  have hInt35 : (39389356584967103869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (39389356584967103869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (1570546578000000000 : Int) * 39389356584967103869 = (1570546578000000000 : Int) * 39389356584967103869 := rfl
  have hBridge38 : ((q11EdgeS002G031082F02AtanReduced - ((q11EdgeS002G031082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G031082F02AtanReduced * ((q11EdgeS002G031082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G031082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G031082F02AtanDown_exact : rdn q11EdgeS002G031082F02AtanRatio = q11EdgeS002G031082F02AtanDown := by
  have hBridge1 : q11EdgeS002G031082F02AtanRatio = N3.frac (1570546578000000000) (39389356584967103869) := rfl
  have hInt2 : 0 < (39389356584967103869 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (43840122667 : Int) * 39389356584967103869 ≤ (1570546578000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15644508751309701377 rfl
  have hInt4 : (1570546578000000000 : Int) * 1099511627776 < ((43840122667 : Int)+1) * 39389356584967103869 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23744847833657402491 rfl
  have hBridge5 : (rdn q11EdgeS002G031082F02AtanRatio) = N3.frac (43840122667) 1099511627776 := root129_rdn_cert (43840122667 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G031082F02AtanDown = N3.frac (43840122667) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (43840122667 : Int) * 1099511627776 = (43840122667 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G031082F02AtanRatio) = q11EdgeS002G031082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G031082F02AtanUp_exact : rup q11EdgeS002G031082F02AtanRatio = q11EdgeS002G031082F02AtanUp := by
  have hBridge1 : q11EdgeS002G031082F02AtanRatio = N3.frac (1570546578000000000) (39389356584967103869) := rfl
  have hInt2 : 0 < (39389356584967103869 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((43840122668 : Int)-1) * 39389356584967103869 < (1570546578000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15644508751309701376 rfl
  have hInt4 : (1570546578000000000 : Int) * 1099511627776 ≤ (43840122668 : Int) * 39389356584967103869 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23744847833657402492 rfl
  have hBridge5 : (rup q11EdgeS002G031082F02AtanRatio) = N3.frac (43840122668) 1099511627776 := root129_rup_cert (43840122668 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G031082F02AtanUp = N3.frac (10960030667) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (43840122668 : Int) * 274877906944 = (10960030667 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G031082F02AtanRatio) = q11EdgeS002G031082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G031082F02AtanH0 : Rat := ((812978068550710577431068947719965757485933070427043771210274389047626866403553797514787112472160692335970476953070067250263 : Rat) / (315 * 2 ^ 400))
def q11EdgeS002G031082F02AtanH1 : Rat := ((224064945826043266035200859024061046466881041416236586035134647745367676296310723636605284230020593 : Rat) / (315 * 2 ^ 320))
def q11EdgeS002G031082F02AtanH2 : Rat := ((111185118769990750484578299365275271480066634388892830203394475092209390983 : Rat) / (315 * 2 ^ 240))
def q11EdgeS002G031082F02AtanH3 : Rat := ((13137271373407824319966133724649764798476316034829 : Rat) / (63 * 2 ^ 160))
def q11EdgeS002G031082F02AtanH4 : Rat := ((1207353309869254768821085 : Rat) / (9 * 2 ^ 80))
def q11EdgeS002G031082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G031082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G031082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G031082F02AtanP1 : Rat := ((1921956355457607192889 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G031082F02AtanP2 : Rat := ((3693916232283888130142853062173750452166321 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G031082F02AtanP3 : Rat := ((7099545779166037593659664825253227892072111895716979621756491369 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G031082F02AtanP4 : Rat := ((13645017131130395768094219280745049476539991910521664047601336195877805001881846675041 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G031082F02AtanP5 : Rat := ((26225127395503990466452687408252677690555223563518588139982997356602833257178794376400745054968010188983449 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G031082F02AtanP6 : Rat := ((50403550270474299835471149627870945343550039976742947879005519867981163794183463059043394687292675716353549941643061489371494161 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G031082F02AtanH6_exact : hsum (-q11EdgeS002G031082F02AtanDown ^ 2) 6 0 = q11EdgeS002G031082F02AtanH6 := by
  have hBridge1 : q11EdgeS002G031082F02AtanDown = N3.frac (43840122667) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (43840122667 : Int) * (43840122667 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1921956355457607192889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G031082F02AtanDown * q11EdgeS002G031082F02AtanDown) = N3.frac (1921956355457607192889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082F02AtanDown ^ 2) = (q11EdgeS002G031082F02AtanDown * q11EdgeS002G031082F02AtanDown) := pow_two q11EdgeS002G031082F02AtanDown
  have hBridge8 : (q11EdgeS002G031082F02AtanDown ^ 2) = N3.frac (1921956355457607192889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G031082F02AtanDown ^ 2)) = N3.frac (-1921956355457607192889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1921956355457607192889) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G031082F02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G031082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G031082F02AtanH5_exact : hsum (-q11EdgeS002G031082F02AtanDown ^ 2) 5 1 = q11EdgeS002G031082F02AtanH5 := by
  have hBridge1 : q11EdgeS002G031082F02AtanDown = N3.frac (43840122667) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (43840122667 : Int) * (43840122667 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1921956355457607192889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G031082F02AtanDown * q11EdgeS002G031082F02AtanDown) = N3.frac (1921956355457607192889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082F02AtanDown ^ 2) = (q11EdgeS002G031082F02AtanDown * q11EdgeS002G031082F02AtanDown) := pow_two q11EdgeS002G031082F02AtanDown
  have hBridge8 : (q11EdgeS002G031082F02AtanDown ^ 2) = N3.frac (1921956355457607192889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G031082F02AtanDown ^ 2)) = N3.frac (-1921956355457607192889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1921956355457607192889) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G031082F02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G031082F02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1921956355457607192889 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G031082F02AtanDown ^ 2)) * q11EdgeS002G031082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G031082F02AtanDown ^ 2)) * q11EdgeS002G031082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G031082F02AtanDown ^ 2)) * q11EdgeS002G031082F02AtanH6)) = q11EdgeS002G031082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G031082F02AtanDown ^ 2) 5 0 q11EdgeS002G031082F02AtanH6 q11EdgeS002G031082F02AtanH5 q11EdgeS002G031082F02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_73264b65e1628a1a : q11EdgeS002G031082F02AtanH4 = N3.frac (1207353309869254768821085) (((9 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G031082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G031082F02AtanH4_exact : hsum (-q11EdgeS002G031082F02AtanDown ^ 2) 4 2 = q11EdgeS002G031082F02AtanH4 := by
  have hBridge1 : q11EdgeS002G031082F02AtanDown = N3.frac (43840122667) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (43840122667 : Int) * (43840122667 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1921956355457607192889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G031082F02AtanDown * q11EdgeS002G031082F02AtanDown) = N3.frac (1921956355457607192889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082F02AtanDown ^ 2) = (q11EdgeS002G031082F02AtanDown * q11EdgeS002G031082F02AtanDown) := pow_two q11EdgeS002G031082F02AtanDown
  have hBridge8 : (q11EdgeS002G031082F02AtanDown ^ 2) = N3.frac (1921956355457607192889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G031082F02AtanDown ^ 2)) = N3.frac (-1921956355457607192889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1921956355457607192889) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G031082F02AtanH4 = N3.frac (1207353309869254768821085) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_73264b65e1628a1a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G031082F02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-1921956355457607192889 : Int) * (1 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (-174723305041600653899 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G031082F02AtanDown ^ 2)) * q11EdgeS002G031082F02AtanH5) = N3.frac (-174723305041600653899) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 80 : Nat) : Int) + (-174723305041600653899 : Int) * 9) * (((9 * 2 ^ 80 : Nat) : Int) : Int) = (1207353309869254768821085 : Int) * 9 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G031082F02AtanDown ^ 2)) * q11EdgeS002G031082F02AtanH5)) = N3.frac (1207353309869254768821085) (((9 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (1207353309869254768821085 : Int) * ((9 * 2 ^ 80 : Nat) : Int) = (1207353309869254768821085 : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G031082F02AtanDown ^ 2)) * q11EdgeS002G031082F02AtanH5)) = q11EdgeS002G031082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G031082F02AtanDown ^ 2) 4 1 q11EdgeS002G031082F02AtanH5 q11EdgeS002G031082F02AtanH4 q11EdgeS002G031082F02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_93a34197dd4f2567 : q11EdgeS002G031082F02AtanH3 = N3.frac (13137271373407824319966133724649764798476316034829) (((63 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G031082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G031082F02AtanH3_exact : hsum (-q11EdgeS002G031082F02AtanDown ^ 2) 3 3 = q11EdgeS002G031082F02AtanH3 := by
  have hBridge1 : q11EdgeS002G031082F02AtanDown = N3.frac (43840122667) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (43840122667 : Int) * (43840122667 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1921956355457607192889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G031082F02AtanDown * q11EdgeS002G031082F02AtanDown) = N3.frac (1921956355457607192889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082F02AtanDown ^ 2) = (q11EdgeS002G031082F02AtanDown * q11EdgeS002G031082F02AtanDown) := pow_two q11EdgeS002G031082F02AtanDown
  have hBridge8 : (q11EdgeS002G031082F02AtanDown ^ 2) = N3.frac (1921956355457607192889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G031082F02AtanDown ^ 2)) = N3.frac (-1921956355457607192889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1921956355457607192889) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G031082F02AtanH3 = N3.frac (13137271373407824319966133724649764798476316034829) (((63 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_93a34197dd4f2567
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G031082F02AtanH4 = N3.frac (1207353309869254768821085) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_73264b65e1628a1a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-1921956355457607192889 : Int) * (1207353309869254768821085 : Int) * (((9 * 2 ^ 160 : Nat) : Int) : Int) = (-2320480367185991981004252828111768346725264565 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G031082F02AtanDown ^ 2)) * q11EdgeS002G031082F02AtanH4) = N3.frac (-2320480367185991981004252828111768346725264565) (((9 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((9 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 160 : Nat) : Int) + (-2320480367185991981004252828111768346725264565 : Int) * 7) * (((63 * 2 ^ 160 : Nat) : Int) : Int) = (13137271373407824319966133724649764798476316034829 : Int) * 7 * ((9 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G031082F02AtanDown ^ 2)) * q11EdgeS002G031082F02AtanH4)) = N3.frac (13137271373407824319966133724649764798476316034829) (((63 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (13137271373407824319966133724649764798476316034829 : Int) * ((63 * 2 ^ 160 : Nat) : Int) = (13137271373407824319966133724649764798476316034829 : Int) * ((63 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G031082F02AtanDown ^ 2)) * q11EdgeS002G031082F02AtanH4)) = q11EdgeS002G031082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G031082F02AtanDown ^ 2) 3 2 q11EdgeS002G031082F02AtanH4 q11EdgeS002G031082F02AtanH3 q11EdgeS002G031082F02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_448693253f7d38ea : q11EdgeS002G031082F02AtanH2 = N3.frac (111185118769990750484578299365275271480066634388892830203394475092209390983) (((315 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G031082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G031082F02AtanH2_exact : hsum (-q11EdgeS002G031082F02AtanDown ^ 2) 2 4 = q11EdgeS002G031082F02AtanH2 := by
  have hBridge1 : q11EdgeS002G031082F02AtanDown = N3.frac (43840122667) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (43840122667 : Int) * (43840122667 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1921956355457607192889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G031082F02AtanDown * q11EdgeS002G031082F02AtanDown) = N3.frac (1921956355457607192889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082F02AtanDown ^ 2) = (q11EdgeS002G031082F02AtanDown * q11EdgeS002G031082F02AtanDown) := pow_two q11EdgeS002G031082F02AtanDown
  have hBridge8 : (q11EdgeS002G031082F02AtanDown ^ 2) = N3.frac (1921956355457607192889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G031082F02AtanDown ^ 2)) = N3.frac (-1921956355457607192889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1921956355457607192889) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G031082F02AtanH2 = N3.frac (111185118769990750484578299365275271480066634388892830203394475092209390983) (((315 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_448693253f7d38ea
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G031082F02AtanH3 = N3.frac (13137271373407824319966133724649764798476316034829) (((63 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_93a34197dd4f2567
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-1921956355457607192889 : Int) * (13137271373407824319966133724649764798476316034829 : Int) * (((63 * 2 ^ 240 : Nat) : Int) : Int) = (-25249262209492455833888636305719003412970222854232831653343117845130981 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((63 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G031082F02AtanDown ^ 2)) * q11EdgeS002G031082F02AtanH3) = N3.frac (-25249262209492455833888636305719003412970222854232831653343117845130981) (((63 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 240 : Nat) : Int) + (-25249262209492455833888636305719003412970222854232831653343117845130981 : Int) * 5) * (((315 * 2 ^ 240 : Nat) : Int) : Int) = (111185118769990750484578299365275271480066634388892830203394475092209390983 : Int) * 5 * ((63 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G031082F02AtanDown ^ 2)) * q11EdgeS002G031082F02AtanH3)) = N3.frac (111185118769990750484578299365275271480066634388892830203394475092209390983) (((315 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (111185118769990750484578299365275271480066634388892830203394475092209390983 : Int) * ((315 * 2 ^ 240 : Nat) : Int) = (111185118769990750484578299365275271480066634388892830203394475092209390983 : Int) * ((315 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G031082F02AtanDown ^ 2)) * q11EdgeS002G031082F02AtanH3)) = q11EdgeS002G031082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G031082F02AtanDown ^ 2) 2 3 q11EdgeS002G031082F02AtanH3 q11EdgeS002G031082F02AtanH2 q11EdgeS002G031082F02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_06bc3bd13a42c6c4 : q11EdgeS002G031082F02AtanH1 = N3.frac (224064945826043266035200859024061046466881041416236586035134647745367676296310723636605284230020593) (((315 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G031082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G031082F02AtanH1_exact : hsum (-q11EdgeS002G031082F02AtanDown ^ 2) 1 5 = q11EdgeS002G031082F02AtanH1 := by
  have hBridge1 : q11EdgeS002G031082F02AtanDown = N3.frac (43840122667) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (43840122667 : Int) * (43840122667 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1921956355457607192889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G031082F02AtanDown * q11EdgeS002G031082F02AtanDown) = N3.frac (1921956355457607192889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082F02AtanDown ^ 2) = (q11EdgeS002G031082F02AtanDown * q11EdgeS002G031082F02AtanDown) := pow_two q11EdgeS002G031082F02AtanDown
  have hBridge8 : (q11EdgeS002G031082F02AtanDown ^ 2) = N3.frac (1921956355457607192889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G031082F02AtanDown ^ 2)) = N3.frac (-1921956355457607192889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1921956355457607192889) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G031082F02AtanH1 = N3.frac (224064945826043266035200859024061046466881041416236586035134647745367676296310723636605284230020593) (((315 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_06bc3bd13a42c6c4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G031082F02AtanH2 = N3.frac (111185118769990750484578299365275271480066634388892830203394475092209390983) (((315 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_448693253f7d38ea
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-1921956355457607192889 : Int) * (111185118769990750484578299365275271480066634388892830203394475092209390983 : Int) * (((315 * 2 ^ 320 : Nat) : Int) : Int) = (-213692945652292616276420123741925566402933431211954809304721075965394910656534115805734898319887 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((315 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G031082F02AtanDown ^ 2)) * q11EdgeS002G031082F02AtanH2) = N3.frac (-213692945652292616276420123741925566402933431211954809304721075965394910656534115805734898319887) (((315 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 320 : Nat) : Int) + (-213692945652292616276420123741925566402933431211954809304721075965394910656534115805734898319887 : Int) * 3) * (((315 * 2 ^ 320 : Nat) : Int) : Int) = (224064945826043266035200859024061046466881041416236586035134647745367676296310723636605284230020593 : Int) * 3 * ((315 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G031082F02AtanDown ^ 2)) * q11EdgeS002G031082F02AtanH2)) = N3.frac (224064945826043266035200859024061046466881041416236586035134647745367676296310723636605284230020593) (((315 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (224064945826043266035200859024061046466881041416236586035134647745367676296310723636605284230020593 : Int) * ((315 * 2 ^ 320 : Nat) : Int) = (224064945826043266035200859024061046466881041416236586035134647745367676296310723636605284230020593 : Int) * ((315 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G031082F02AtanDown ^ 2)) * q11EdgeS002G031082F02AtanH2)) = q11EdgeS002G031082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G031082F02AtanDown ^ 2) 1 4 q11EdgeS002G031082F02AtanH2 q11EdgeS002G031082F02AtanH1 q11EdgeS002G031082F02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_3091e350946ead50 : q11EdgeS002G031082F02AtanH0 = N3.frac (812978068550710577431068947719965757485933070427043771210274389047626866403553797514787112472160692335970476953070067250263) (((315 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G031082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G031082F02AtanH0_exact : hsum (-q11EdgeS002G031082F02AtanDown ^ 2) 0 6 = q11EdgeS002G031082F02AtanH0 := by
  have hBridge1 : q11EdgeS002G031082F02AtanDown = N3.frac (43840122667) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (43840122667 : Int) * (43840122667 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1921956355457607192889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G031082F02AtanDown * q11EdgeS002G031082F02AtanDown) = N3.frac (1921956355457607192889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082F02AtanDown ^ 2) = (q11EdgeS002G031082F02AtanDown * q11EdgeS002G031082F02AtanDown) := pow_two q11EdgeS002G031082F02AtanDown
  have hBridge8 : (q11EdgeS002G031082F02AtanDown ^ 2) = N3.frac (1921956355457607192889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G031082F02AtanDown ^ 2)) = N3.frac (-1921956355457607192889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1921956355457607192889) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G031082F02AtanH0 = N3.frac (812978068550710577431068947719965757485933070427043771210274389047626866403553797514787112472160692335970476953070067250263) (((315 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_3091e350946ead50
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G031082F02AtanH1 = N3.frac (224064945826043266035200859024061046466881041416236586035134647745367676296310723636605284230020593) (((315 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_06bc3bd13a42c6c4
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-1921956355457607192889 : Int) * (224064945826043266035200859024061046466881041416236586035134647745367676296310723636605284230020593 : Int) * (((315 * 2 ^ 400 : Nat) : Int) : Int) = (-430643046665628310545591460982982927924254314161635331383308262677134531751178793551173811082724566339022218345393163177 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((315 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G031082F02AtanDown ^ 2)) * q11EdgeS002G031082F02AtanH1) = N3.frac (-430643046665628310545591460982982927924254314161635331383308262677134531751178793551173811082724566339022218345393163177) (((315 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 400 : Nat) : Int) + (-430643046665628310545591460982982927924254314161635331383308262677134531751178793551173811082724566339022218345393163177 : Int) * 1) * (((315 * 2 ^ 400 : Nat) : Int) : Int) = (812978068550710577431068947719965757485933070427043771210274389047626866403553797514787112472160692335970476953070067250263 : Int) * 1 * ((315 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G031082F02AtanDown ^ 2)) * q11EdgeS002G031082F02AtanH1)) = N3.frac (812978068550710577431068947719965757485933070427043771210274389047626866403553797514787112472160692335970476953070067250263) (((315 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (812978068550710577431068947719965757485933070427043771210274389047626866403553797514787112472160692335970476953070067250263 : Int) * ((315 * 2 ^ 400 : Nat) : Int) = (812978068550710577431068947719965757485933070427043771210274389047626866403553797514787112472160692335970476953070067250263 : Int) * ((315 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G031082F02AtanDown ^ 2)) * q11EdgeS002G031082F02AtanH1)) = q11EdgeS002G031082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G031082F02AtanDown ^ 2) 0 5 q11EdgeS002G031082F02AtanH1 q11EdgeS002G031082F02AtanH0 q11EdgeS002G031082F02AtanH1_exact hBridge33
theorem q11EdgeS002G031082F02AtanP0_exact : (q11EdgeS002G031082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G031082F02AtanP0 := by
  have hBridge1 : q11EdgeS002G031082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G031082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_5a833eb2b289c45d : q11EdgeS002G031082F02AtanP1 = N3.frac (1921956355457607192889) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G031082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G031082F02AtanP1_exact : (q11EdgeS002G031082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G031082F02AtanP1 := by
  have hBridge1 : q11EdgeS002G031082F02AtanP1 = N3.frac (1921956355457607192889) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5a833eb2b289c45d
  have hBridge2 : q11EdgeS002G031082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G031082F02AtanDown = N3.frac (43840122667) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (43840122667 : Int) * (43840122667 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1921956355457607192889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G031082F02AtanDown * q11EdgeS002G031082F02AtanDown) = N3.frac (1921956355457607192889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G031082F02AtanDown ^ 2) = (q11EdgeS002G031082F02AtanDown * q11EdgeS002G031082F02AtanDown) := pow_two q11EdgeS002G031082F02AtanDown
  have hBridge10 : (q11EdgeS002G031082F02AtanDown ^ 2) = N3.frac (1921956355457607192889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1921956355457607192889 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1921956355457607192889 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G031082F02AtanP0 * (q11EdgeS002G031082F02AtanDown ^ 2)) = N3.frac (1921956355457607192889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1921956355457607192889 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (1921956355457607192889 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G031082F02AtanP0 * (q11EdgeS002G031082F02AtanDown ^ 2)) = q11EdgeS002G031082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G031082F02AtanDown ^ 2) 0 q11EdgeS002G031082F02AtanP0 q11EdgeS002G031082F02AtanP1 q11EdgeS002G031082F02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_6d22797722159532 : q11EdgeS002G031082F02AtanP2 = N3.frac (3693916232283888130142853062173750452166321) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G031082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G031082F02AtanP2_exact : (q11EdgeS002G031082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G031082F02AtanP2 := by
  have hBridge1 : q11EdgeS002G031082F02AtanP2 = N3.frac (3693916232283888130142853062173750452166321) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6d22797722159532
  have hBridge2 : q11EdgeS002G031082F02AtanP1 = N3.frac (1921956355457607192889) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5a833eb2b289c45d
  have hBridge3 : q11EdgeS002G031082F02AtanDown = N3.frac (43840122667) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (43840122667 : Int) * (43840122667 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1921956355457607192889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G031082F02AtanDown * q11EdgeS002G031082F02AtanDown) = N3.frac (1921956355457607192889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G031082F02AtanDown ^ 2) = (q11EdgeS002G031082F02AtanDown * q11EdgeS002G031082F02AtanDown) := pow_two q11EdgeS002G031082F02AtanDown
  have hBridge10 : (q11EdgeS002G031082F02AtanDown ^ 2) = N3.frac (1921956355457607192889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1921956355457607192889 : Int) * (1921956355457607192889 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (3693916232283888130142853062173750452166321 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G031082F02AtanP1 * (q11EdgeS002G031082F02AtanDown ^ 2)) = N3.frac (3693916232283888130142853062173750452166321) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3693916232283888130142853062173750452166321 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (3693916232283888130142853062173750452166321 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G031082F02AtanP1 * (q11EdgeS002G031082F02AtanDown ^ 2)) = q11EdgeS002G031082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G031082F02AtanDown ^ 2) 1 q11EdgeS002G031082F02AtanP1 q11EdgeS002G031082F02AtanP2 q11EdgeS002G031082F02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_4e5bd11b1ddb5ad5 : q11EdgeS002G031082F02AtanP3 = N3.frac (7099545779166037593659664825253227892072111895716979621756491369) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G031082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G031082F02AtanP3_exact : (q11EdgeS002G031082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G031082F02AtanP3 := by
  have hBridge1 : q11EdgeS002G031082F02AtanP3 = N3.frac (7099545779166037593659664825253227892072111895716979621756491369) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4e5bd11b1ddb5ad5
  have hBridge2 : q11EdgeS002G031082F02AtanP2 = N3.frac (3693916232283888130142853062173750452166321) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6d22797722159532
  have hBridge3 : q11EdgeS002G031082F02AtanDown = N3.frac (43840122667) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (43840122667 : Int) * (43840122667 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1921956355457607192889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G031082F02AtanDown * q11EdgeS002G031082F02AtanDown) = N3.frac (1921956355457607192889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G031082F02AtanDown ^ 2) = (q11EdgeS002G031082F02AtanDown * q11EdgeS002G031082F02AtanDown) := pow_two q11EdgeS002G031082F02AtanDown
  have hBridge10 : (q11EdgeS002G031082F02AtanDown ^ 2) = N3.frac (1921956355457607192889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3693916232283888130142853062173750452166321 : Int) * (1921956355457607192889 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (7099545779166037593659664825253227892072111895716979621756491369 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G031082F02AtanP2 * (q11EdgeS002G031082F02AtanDown ^ 2)) = N3.frac (7099545779166037593659664825253227892072111895716979621756491369) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7099545779166037593659664825253227892072111895716979621756491369 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (7099545779166037593659664825253227892072111895716979621756491369 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G031082F02AtanP2 * (q11EdgeS002G031082F02AtanDown ^ 2)) = q11EdgeS002G031082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G031082F02AtanDown ^ 2) 2 q11EdgeS002G031082F02AtanP2 q11EdgeS002G031082F02AtanP3 q11EdgeS002G031082F02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_f4595fc1108d17bf : q11EdgeS002G031082F02AtanP4 = N3.frac (13645017131130395768094219280745049476539991910521664047601336195877805001881846675041) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G031082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G031082F02AtanP4_exact : (q11EdgeS002G031082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G031082F02AtanP4 := by
  have hBridge1 : q11EdgeS002G031082F02AtanP4 = N3.frac (13645017131130395768094219280745049476539991910521664047601336195877805001881846675041) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f4595fc1108d17bf
  have hBridge2 : q11EdgeS002G031082F02AtanP3 = N3.frac (7099545779166037593659664825253227892072111895716979621756491369) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4e5bd11b1ddb5ad5
  have hBridge3 : q11EdgeS002G031082F02AtanDown = N3.frac (43840122667) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (43840122667 : Int) * (43840122667 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1921956355457607192889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G031082F02AtanDown * q11EdgeS002G031082F02AtanDown) = N3.frac (1921956355457607192889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G031082F02AtanDown ^ 2) = (q11EdgeS002G031082F02AtanDown * q11EdgeS002G031082F02AtanDown) := pow_two q11EdgeS002G031082F02AtanDown
  have hBridge10 : (q11EdgeS002G031082F02AtanDown ^ 2) = N3.frac (1921956355457607192889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7099545779166037593659664825253227892072111895716979621756491369 : Int) * (1921956355457607192889 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (13645017131130395768094219280745049476539991910521664047601336195877805001881846675041 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G031082F02AtanP3 * (q11EdgeS002G031082F02AtanDown ^ 2)) = N3.frac (13645017131130395768094219280745049476539991910521664047601336195877805001881846675041) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13645017131130395768094219280745049476539991910521664047601336195877805001881846675041 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (13645017131130395768094219280745049476539991910521664047601336195877805001881846675041 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G031082F02AtanP3 * (q11EdgeS002G031082F02AtanDown ^ 2)) = q11EdgeS002G031082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G031082F02AtanDown ^ 2) 3 q11EdgeS002G031082F02AtanP3 q11EdgeS002G031082F02AtanP4 q11EdgeS002G031082F02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_e1280a4ca3a2a64a : q11EdgeS002G031082F02AtanP5 = N3.frac (26225127395503990466452687408252677690555223563518588139982997356602833257178794376400745054968010188983449) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G031082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G031082F02AtanP5_exact : (q11EdgeS002G031082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G031082F02AtanP5 := by
  have hBridge1 : q11EdgeS002G031082F02AtanP5 = N3.frac (26225127395503990466452687408252677690555223563518588139982997356602833257178794376400745054968010188983449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e1280a4ca3a2a64a
  have hBridge2 : q11EdgeS002G031082F02AtanP4 = N3.frac (13645017131130395768094219280745049476539991910521664047601336195877805001881846675041) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f4595fc1108d17bf
  have hBridge3 : q11EdgeS002G031082F02AtanDown = N3.frac (43840122667) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (43840122667 : Int) * (43840122667 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1921956355457607192889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G031082F02AtanDown * q11EdgeS002G031082F02AtanDown) = N3.frac (1921956355457607192889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G031082F02AtanDown ^ 2) = (q11EdgeS002G031082F02AtanDown * q11EdgeS002G031082F02AtanDown) := pow_two q11EdgeS002G031082F02AtanDown
  have hBridge10 : (q11EdgeS002G031082F02AtanDown ^ 2) = N3.frac (1921956355457607192889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (13645017131130395768094219280745049476539991910521664047601336195877805001881846675041 : Int) * (1921956355457607192889 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (26225127395503990466452687408252677690555223563518588139982997356602833257178794376400745054968010188983449 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G031082F02AtanP4 * (q11EdgeS002G031082F02AtanDown ^ 2)) = N3.frac (26225127395503990466452687408252677690555223563518588139982997356602833257178794376400745054968010188983449) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (26225127395503990466452687408252677690555223563518588139982997356602833257178794376400745054968010188983449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (26225127395503990466452687408252677690555223563518588139982997356602833257178794376400745054968010188983449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G031082F02AtanP4 * (q11EdgeS002G031082F02AtanDown ^ 2)) = q11EdgeS002G031082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G031082F02AtanDown ^ 2) 4 q11EdgeS002G031082F02AtanP4 q11EdgeS002G031082F02AtanP5 q11EdgeS002G031082F02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_8b0f4a6379431a75 : q11EdgeS002G031082F02AtanP6 = N3.frac (50403550270474299835471149627870945343550039976742947879005519867981163794183463059043394687292675716353549941643061489371494161) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G031082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G031082F02AtanP6_exact : (q11EdgeS002G031082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G031082F02AtanP6 := by
  have hBridge1 : q11EdgeS002G031082F02AtanP6 = N3.frac (50403550270474299835471149627870945343550039976742947879005519867981163794183463059043394687292675716353549941643061489371494161) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_8b0f4a6379431a75
  have hBridge2 : q11EdgeS002G031082F02AtanP5 = N3.frac (26225127395503990466452687408252677690555223563518588139982997356602833257178794376400745054968010188983449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e1280a4ca3a2a64a
  have hBridge3 : q11EdgeS002G031082F02AtanDown = N3.frac (43840122667) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (43840122667 : Int) * (43840122667 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1921956355457607192889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G031082F02AtanDown * q11EdgeS002G031082F02AtanDown) = N3.frac (1921956355457607192889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G031082F02AtanDown ^ 2) = (q11EdgeS002G031082F02AtanDown * q11EdgeS002G031082F02AtanDown) := pow_two q11EdgeS002G031082F02AtanDown
  have hBridge10 : (q11EdgeS002G031082F02AtanDown ^ 2) = N3.frac (1921956355457607192889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (26225127395503990466452687408252677690555223563518588139982997356602833257178794376400745054968010188983449 : Int) * (1921956355457607192889 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (50403550270474299835471149627870945343550039976742947879005519867981163794183463059043394687292675716353549941643061489371494161 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G031082F02AtanP5 * (q11EdgeS002G031082F02AtanDown ^ 2)) = N3.frac (50403550270474299835471149627870945343550039976742947879005519867981163794183463059043394687292675716353549941643061489371494161) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (50403550270474299835471149627870945343550039976742947879005519867981163794183463059043394687292675716353549941643061489371494161 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (50403550270474299835471149627870945343550039976742947879005519867981163794183463059043394687292675716353549941643061489371494161 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G031082F02AtanP5 * (q11EdgeS002G031082F02AtanDown ^ 2)) = q11EdgeS002G031082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G031082F02AtanDown ^ 2) 5 q11EdgeS002G031082F02AtanP5 q11EdgeS002G031082F02AtanP6 q11EdgeS002G031082F02AtanP5_exact hBridge19
def q11EdgeS002G031082F02AtanSeries : QI := ⟨((560136142251844434166888858297415754157451340822952381203650794200061079159286762330186067578160952089705585348757336889969182094531989383039788515392866142343 : Rat) / (4095 * 2 ^ 520)), ((560136142264627995872542477312156824639990020822978287518950163257723064058910022539564923613479567396885641633871244180334130466290628394232587117050100266873 : Rat) / (4095 * 2 ^ 520))⟩
def q11EdgeS002G031082F02AtanShifted : QI := ⟨((560136142251844434166888858297415754157451340822952381203650794200061079159286762330186067578160952089705585348757336889969182094531989383039788515392866142343 : Rat) / (4095 * 2 ^ 520)), ((560136142264627995872542477312156824639990020822978287518950163257723064058910022539564923613479567396885641633871244180334130466290628394232587117050100266873 : Rat) / (4095 * 2 ^ 520))⟩
def q11EdgeS002G031082F02AtanPositive : QI := ⟨((410432123284272336671717189908274139842453833829640608806486893764661803412031289799294908250297712071781495418553203890123071953461115584632585681178232251542499597602406187 : Rat) / (78105926513671875 * 2 ^ 520)), ((410432123284516163762475169970002201278909863520013489158070283293754192977085212068597101975413528553195999672062449730137434657921811314753203260710938193039562788341661909 : Rat) / (78105926513671875 * 2 ^ 520))⟩
def q11EdgeS002G031082F02AtanValue : QI := ⟨((841645956895 : Rat) / 549755813888), ((26301436153 : Rat) / 17179869184)⟩
private theorem root158SharedFracBridge_eb4e88a37a63aa88 : q11EdgeS002G031082F02AtanSeries.lo = N3.frac (560136142251844434166888858297415754157451340822952381203650794200061079159286762330186067578160952089705585348757336889969182094531989383039788515392866142343) (((4095 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G031082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_558bea1665675deb : q11EdgeS002G031082F02AtanSeries.hi = N3.frac (560136142264627995872542477312156824639990020822978287518950163257723064058910022539564923613479567396885641633871244180334130466290628394232587117050100266873) (((4095 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G031082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G031082F02AtanSeries_exact : atser q11EdgeS002G031082F02AtanRatio = q11EdgeS002G031082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G031082F02AtanRatio q11EdgeS002G031082F02AtanDown q11EdgeS002G031082F02AtanUp q11EdgeS002G031082F02AtanH0 q11EdgeS002G031082F02AtanP6 q11EdgeS002G031082F02AtanSeries
    q11EdgeS002G031082F02AtanDown_exact q11EdgeS002G031082F02AtanUp_exact q11EdgeS002G031082F02AtanH0_exact q11EdgeS002G031082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G031082F02AtanDown = N3.frac (43840122667) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G031082F02AtanUp = N3.frac (10960030667) (274877906944) := rfl
  have hBridge6 : q11EdgeS002G031082F02AtanH0 = N3.frac (812978068550710577431068947719965757485933070427043771210274389047626866403553797514787112472160692335970476953070067250263) (((315 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_3091e350946ead50
  have hBridge7 : q11EdgeS002G031082F02AtanP6 = N3.frac (50403550270474299835471149627870945343550039976742947879005519867981163794183463059043394687292675716353549941643061489371494161) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_8b0f4a6379431a75
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (43840122667 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 43840122667 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G031082F02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt14 : (((315 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt15 : (43840122667 : Int) * (812978068550710577431068947719965757485933070427043771210274389047626866403553797514787112472160692335970476953070067250263 : Int) * (((315 * 2 ^ 440 : Nat) : Int) : Int) = (35641058250843886624592464404977908773222879334473549004036712266576443128376619607781946757170250374544592486113088150497469308011421 : Int) * 1099511627776 * ((315 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G031082F02AtanDown * q11EdgeS002G031082F02AtanH0) = N3.frac (35641058250843886624592464404977908773222879334473549004036712266576443128376619607781946757170250374544592486113088150497469308011421) (((315 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (43840122667 : Int) * (50403550270474299835471149627870945343550039976742947879005519867981163794183463059043394687292675716353549941643061489371494161 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (2209697826709894333057993117425373645906486209833164662142789464982399866382422161611325486767007009535591727382542507223470020751314247387 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G031082F02AtanDown * q11EdgeS002G031082F02AtanP6) = N3.frac (2209697826709894333057993117425373645906486209833164662142789464982399866382422161611325486767007009535591727382542507223470020751314247387) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (2209697826709894333057993117425373645906486209833164662142789464982399866382422161611325486767007009535591727382542507223470020751314247387 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (2209697826709894333057993117425373645906486209833164662142789464982399866382422161611325486767007009535591727382542507223470020751314247387 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G031082F02AtanDown * q11EdgeS002G031082F02AtanP6) / (13 : Rat)) = N3.frac (2209697826709894333057993117425373645906486209833164662142789464982399866382422161611325486767007009535591727382542507223470020751314247387) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((315 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt32 : ((35641058250843886624592464404977908773222879334473549004036712266576443128376619607781946757170250374544592486113088150497469308011421 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (2209697826709894333057993117425373645906486209833164662142789464982399866382422161611325486767007009535591727382542507223470020751314247387 : Int) * ((315 * 2 ^ 440 : Nat) : Int)) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (560136142251844434166888858297415754157451340822952381203650794200061079159286762330186067578160952089705585348757336889969182094531989383039788515392866142343 : Int) * ((315 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G031082F02AtanDown * q11EdgeS002G031082F02AtanH0) - ((q11EdgeS002G031082F02AtanDown * q11EdgeS002G031082F02AtanP6) / (13 : Rat))) = N3.frac (560136142251844434166888858297415754157451340822952381203650794200061079159286762330186067578160952089705585348757336889969182094531989383039788515392866142343) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((315 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt37 : ((35641058250843886624592464404977908773222879334473549004036712266576443128376619607781946757170250374544592486113088150497469308011421 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (2209697826709894333057993117425373645906486209833164662142789464982399866382422161611325486767007009535591727382542507223470020751314247387 : Int) * ((315 * 2 ^ 440 : Nat) : Int)) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (560136142251844435558998489124649183983987004800937778124737106394954816309244125269097983399086913904840642011971752897391970345533768933825901588720841996153 : Int) * ((315 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G031082F02AtanDown * q11EdgeS002G031082F02AtanH0) + ((q11EdgeS002G031082F02AtanDown * q11EdgeS002G031082F02AtanP6) / (13 : Rat))) = N3.frac (560136142251844435558998489124649183983987004800937778124737106394954816309244125269097983399086913904840642011971752897391970345533768933825901588720841996153) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((10960030667 : Int) * 1099511627776 - (43840122667 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G031082F02AtanUp - q11EdgeS002G031082F02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt47 : ((560136142251844435558998489124649183983987004800937778124737106394954816309244125269097983399086913904840642011971752897391970345533768933825901588720841996153 : Int) * 1099511627776 + (1 : Int) * ((4095 * 2 ^ 520 : Nat) : Int)) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (560136142264627995872542477312156824639990020822978287518950163257723064058910022539564923613479567396885641633871244180334130466290628394232587117050100266873 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G031082F02AtanDown * q11EdgeS002G031082F02AtanH0) + ((q11EdgeS002G031082F02AtanDown * q11EdgeS002G031082F02AtanP6) / (13 : Rat))) + (q11EdgeS002G031082F02AtanUp - q11EdgeS002G031082F02AtanDown)) = N3.frac (560136142264627995872542477312156824639990020822978287518950163257723064058910022539564923613479567396885641633871244180334130466290628394232587117050100266873) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G031082F02AtanSeries.lo = N3.frac (560136142251844434166888858297415754157451340822952381203650794200061079159286762330186067578160952089705585348757336889969182094531989383039788515392866142343) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_eb4e88a37a63aa88
  have hBridge52 : q11EdgeS002G031082F02AtanSeries.hi = N3.frac (560136142264627995872542477312156824639990020822978287518950163257723064058910022539564923613479567396885641633871244180334130466290628394232587117050100266873) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_558bea1665675deb
  have hInt53 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt54 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt55 : (560136142251844434166888858297415754157451340822952381203650794200061079159286762330186067578160952089705585348757336889969182094531989383039788515392866142343 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) = (560136142251844434166888858297415754157451340822952381203650794200061079159286762330186067578160952089705585348757336889969182094531989383039788515392866142343 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G031082F02AtanDown * q11EdgeS002G031082F02AtanH0) - ((q11EdgeS002G031082F02AtanDown * q11EdgeS002G031082F02AtanP6) / (13 : Rat))) = q11EdgeS002G031082F02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt58 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt59 : (560136142264627995872542477312156824639990020822978287518950163257723064058910022539564923613479567396885641633871244180334130466290628394232587117050100266873 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) = (560136142264627995872542477312156824639990020822978287518950163257723064058910022539564923613479567396885641633871244180334130466290628394232587117050100266873 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G031082F02AtanDown * q11EdgeS002G031082F02AtanH0) + ((q11EdgeS002G031082F02AtanDown * q11EdgeS002G031082F02AtanP6) / (13 : Rat))) + (q11EdgeS002G031082F02AtanUp - q11EdgeS002G031082F02AtanDown)) = q11EdgeS002G031082F02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_8ed09205f8c5ffde : q11EdgeS002G031082F02AtanShifted.lo = N3.frac (560136142251844434166888858297415754157451340822952381203650794200061079159286762330186067578160952089705585348757336889969182094531989383039788515392866142343) (((4095 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G031082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2df620e6d1de3225 : q11EdgeS002G031082F02AtanShifted.hi = N3.frac (560136142264627995872542477312156824639990020822978287518950163257723064058910022539564923613479567396885641633871244180334130466290628394232587117050100266873) (((4095 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G031082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G031082F02AtanShifted_exact : atanS q11EdgeS002G031082F02AtanReduced = q11EdgeS002G031082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G031082F02AtanReduced q11EdgeS002G031082F02AtanRatio q11EdgeS002G031082F02AtanIndex q11EdgeS002G031082F02AtanSeries q11EdgeS002G031082F02AtanShifted
    q11EdgeS002G031082F02AtanIndex_exact q11EdgeS002G031082F02AtanRatio_exact q11EdgeS002G031082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G031082F02AtanSeries.lo = N3.frac (560136142251844434166888858297415754157451340822952381203650794200061079159286762330186067578160952089705585348757336889969182094531989383039788515392866142343) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_eb4e88a37a63aa88
  have hBridge5 : q11EdgeS002G031082F02AtanSeries.hi = N3.frac (560136142264627995872542477312156824639990020822978287518950163257723064058910022539564923613479567396885641633871244180334130466290628394232587117050100266873) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_558bea1665675deb
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt8 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt9 : ((0 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) + (560136142251844434166888858297415754157451340822952381203650794200061079159286762330186067578160952089705585348757336889969182094531989383039788515392866142343 : Int) * 1) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (560136142251844434166888858297415754157451340822952381203650794200061079159286762330186067578160952089705585348757336889969182094531989383039788515392866142343 : Int) * 1 * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G031082F02AtanSeries.lo) = N3.frac (560136142251844434166888858297415754157451340822952381203650794200061079159286762330186067578160952089705585348757336889969182094531989383039788515392866142343) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt13 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt14 : ((0 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) + (560136142264627995872542477312156824639990020822978287518950163257723064058910022539564923613479567396885641633871244180334130466290628394232587117050100266873 : Int) * 1) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (560136142264627995872542477312156824639990020822978287518950163257723064058910022539564923613479567396885641633871244180334130466290628394232587117050100266873 : Int) * 1 * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G031082F02AtanSeries.hi) = N3.frac (560136142264627995872542477312156824639990020822978287518950163257723064058910022539564923613479567396885641633871244180334130466290628394232587117050100266873) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G031082F02AtanShifted.lo = N3.frac (560136142251844434166888858297415754157451340822952381203650794200061079159286762330186067578160952089705585348757336889969182094531989383039788515392866142343) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8ed09205f8c5ffde
  have hBridge17 : q11EdgeS002G031082F02AtanShifted.hi = N3.frac (560136142264627995872542477312156824639990020822978287518950163257723064058910022539564923613479567396885641633871244180334130466290628394232587117050100266873) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2df620e6d1de3225
  have hInt18 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt19 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt20 : (560136142251844434166888858297415754157451340822952381203650794200061079159286762330186067578160952089705585348757336889969182094531989383039788515392866142343 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) = (560136142251844434166888858297415754157451340822952381203650794200061079159286762330186067578160952089705585348757336889969182094531989383039788515392866142343 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G031082F02AtanSeries.lo) = q11EdgeS002G031082F02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt23 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt24 : (560136142264627995872542477312156824639990020822978287518950163257723064058910022539564923613479567396885641633871244180334130466290628394232587117050100266873 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) = (560136142264627995872542477312156824639990020822978287518950163257723064058910022539564923613479567396885641633871244180334130466290628394232587117050100266873 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G031082F02AtanSeries.hi) = q11EdgeS002G031082F02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G031082F02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_5d8484bf813f595e : q11EdgeS002G031082F02AtanPositive.lo = N3.frac (410432123284272336671717189908274139842453833829640608806486893764661803412031289799294908250297712071781495418553203890123071953461115584632585681178232251542499597602406187) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G031082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5ecfa265a352a7a9 : q11EdgeS002G031082F02AtanPositive.hi = N3.frac (410432123284516163762475169970002201278909863520013489158070283293754192977085212068597101975413528553195999672062449730137434657921811314753203260710938193039562788341661909) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G031082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G031082F02AtanPositive_exact : atanP q11EdgeS002G031082F02AtanMagnitude = q11EdgeS002G031082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G031082F02AtanMagnitude q11EdgeS002G031082F02AtanReduced q11EdgeS002G031082F02AtanShifted q11EdgeS002G031082F02AtanPositive
    q11EdgeS002G031082F02AtanReduced_exact q11EdgeS002G031082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G031082F02AtanMagnitude = N3.frac (39389356584967103869) (1570546578000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1570546578000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1570546577999999999 rfl
  have hInt7 : (1 : Int) * 1570546578000000000 < (39389356584967103869 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37818810006967103868 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G031082F02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G031082F02AtanShifted.lo = N3.frac (560136142251844434166888858297415754157451340822952381203650794200061079159286762330186067578160952089705585348757336889969182094531989383039788515392866142343) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8ed09205f8c5ffde
  have hBridge24 : q11EdgeS002G031082F02AtanShifted.hi = N3.frac (560136142264627995872542477312156824639990020822978287518950163257723064058910022539564923613479567396885641633871244180334130466290628394232587117050100266873) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2df620e6d1de3225
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt32 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt33 : ((157079632679489661923 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) - (560136142264627995872542477312156824639990020822978287518950163257723064058910022539564923613479567396885641633871244180334130466290628394232587117050100266873 : Int) * 100000000000000000000) * (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) = (410432123284272336671717189908274139842453833829640608806486893764661803412031289799294908250297712071781495418553203890123071953461115584632585681178232251542499597602406187 : Int) * 100000000000000000000 * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G031082F02AtanShifted.hi) = N3.frac (410432123284272336671717189908274139842453833829640608806486893764661803412031289799294908250297712071781495418553203890123071953461115584632585681178232251542499597602406187) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt42 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt43 : ((314159265358979323847 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) - (560136142251844434166888858297415754157451340822952381203650794200061079159286762330186067578160952089705585348757336889969182094531989383039788515392866142343 : Int) * 200000000000000000000) * (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) = (410432123284516163762475169970002201278909863520013489158070283293754192977085212068597101975413528553195999672062449730137434657921811314753203260710938193039562788341661909 : Int) * 200000000000000000000 * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G031082F02AtanShifted.lo) = N3.frac (410432123284516163762475169970002201278909863520013489158070283293754192977085212068597101975413528553195999672062449730137434657921811314753203260710938193039562788341661909) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G031082F02AtanPositive.lo = N3.frac (410432123284272336671717189908274139842453833829640608806486893764661803412031289799294908250297712071781495418553203890123071953461115584632585681178232251542499597602406187) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5d8484bf813f595e
  have hBridge46 : q11EdgeS002G031082F02AtanPositive.hi = N3.frac (410432123284516163762475169970002201278909863520013489158070283293754192977085212068597101975413528553195999672062449730137434657921811314753203260710938193039562788341661909) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5ecfa265a352a7a9
  have hInt47 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt48 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt49 : (410432123284272336671717189908274139842453833829640608806486893764661803412031289799294908250297712071781495418553203890123071953461115584632585681178232251542499597602406187 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) = (410432123284272336671717189908274139842453833829640608806486893764661803412031289799294908250297712071781495418553203890123071953461115584632585681178232251542499597602406187 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G031082F02AtanShifted.hi) = q11EdgeS002G031082F02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt52 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt53 : (410432123284516163762475169970002201278909863520013489158070283293754192977085212068597101975413528553195999672062449730137434657921811314753203260710938193039562788341661909 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) = (410432123284516163762475169970002201278909863520013489158070283293754192977085212068597101975413528553195999672062449730137434657921811314753203260710938193039562788341661909 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G031082F02AtanShifted.lo) = q11EdgeS002G031082F02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G031082F02AtanValue_exact : atanI q11EdgeS002G031082F02AtanArgument = q11EdgeS002G031082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G031082F02AtanArgument q11EdgeS002G031082F02AtanMagnitude q11EdgeS002G031082F02AtanPositive q11EdgeS002G031082F02AtanValue
    q11EdgeS002G031082F02AtanMagnitude_exact q11EdgeS002G031082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G031082F02AtanArgument = N3.frac (39389356584967103869) (1570546578000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1570546578000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1570546577999999999 rfl
  have hInt7 : (0 : Int) * 1570546578000000000 ≤ (39389356584967103869 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 39389356584967103869 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G031082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G031082F02AtanPositive.lo = N3.frac (410432123284272336671717189908274139842453833829640608806486893764661803412031289799294908250297712071781495418553203890123071953461115584632585681178232251542499597602406187) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5d8484bf813f595e
  have hBridge10 : q11EdgeS002G031082F02AtanPositive.hi = N3.frac (410432123284516163762475169970002201278909863520013489158070283293754192977085212068597101975413528553195999672062449730137434657921811314753203260710938193039562788341661909) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5ecfa265a352a7a9
  have hInt11 : 0 < ((78105926513671875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt12 : (1683291913790 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) ≤ (410432123284272336671717189908274139842453833829640608806486893764661803412031289799294908250297712071781495418553203890123071953461115584632585681178232251542499597602406187 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 232891904588227987048923528575145664757713096320649087496627614685552626237446009021105067985397933599330131122387428690325082137543151764689793127471443403646613522703450112 rfl
  have hInt13 : (410432123284272336671717189908274139842453833829640608806486893764661803412031289799294908250297712071781495418553203890123071953461115584632585681178232251542499597602406187 : Int) * 1099511627776 < ((1683291913790 : Int)+1) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 35198786198466032105156707595034705808829887250277918762053948361520731688096837023834752576093616871327488307659741125329811173564861926377813282098450996353386477296549887 rfl
  have hBridge14 : (rdn q11EdgeS002G031082F02AtanPositive.lo) = N3.frac (1683291913790) 1099511627776 := root129_rdn_cert (1683291913790 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((78105926513671875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt16 : ((1683291913792 : Int)-1) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) < (410432123284516163762475169970002201278909863520013489158070283293754192977085212068597101975413528553195999672062449730137434657921811314753203260710938193039562788341661909 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 232891935256727111227217081859667287703241064524861881373793410204433987845734021325949721027256805880699165512688671275515367264808165764028837883284124176898041201645584383 rfl
  have hInt17 : (410432123284516163762475169970002201278909863520013489158070283293754192977085212068597101975413528553195999672062449730137434657921811314753203260710938193039562788341661909 : Int) * 1099511627776 ≤ (1683291913792 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 35198755529966907926863154310513082863301919046065124884888152842639370079808824718990099534234744589958453917358498540139526046299847927038768526285770223101958798354415616 rfl
  have hBridge18 : (rup q11EdgeS002G031082F02AtanPositive.hi) = N3.frac (1683291913792) 1099511627776 := root129_rup_cert (1683291913792 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G031082F02AtanValue.lo = N3.frac (841645956895) (549755813888) := rfl
  have hBridge20 : q11EdgeS002G031082F02AtanValue.hi = N3.frac (26301436153) (17179869184) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1683291913790 : Int) * 549755813888 = (841645956895 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G031082F02AtanPositive.lo) = q11EdgeS002G031082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1683291913792 : Int) * 17179869184 = (26301436153 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G031082F02AtanPositive.hi) = q11EdgeS002G031082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G031082F02 : EV := ⟨⟨((871373407745 : Rat) / 274877906944), ((871373407779 : Rat) / 274877906944)⟩, ⟨((3491006300535 : Rat) / 2199023255552), ((1745503150295 : Rat) / 1099511627776)⟩, ⟨((841645956895 : Rat) / 549755813888), ((26301436153 : Rat) / 17179869184)⟩⟩
theorem q11EdgeS002G031082F02AtU_exact : edge q11EdgeS002G031082F02U q11EdgeS002G031082Y = q11EdgeS002G031082F02 := by
  refine q11Edge082_exact q11EdgeS002G031082F02U q11EdgeS002G031082Y q11EdgeS002G031082F02LogArgument q11EdgeS002G031082F02AtanArgument q11EdgeS002G031082F02LogValue q11EdgeS002G031082F02AtanValue q11EdgeS002G031082F02
    q11EdgeS002G031082F02LogArgument_exact q11EdgeS002G031082F02AtanArgument_exact q11EdgeS002G031082F02LogValue_exact q11EdgeS002G031082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G031082F02U = N3.frac (39389356584967103869) (8058795039989405000) := rfl
  have hBridge5 : q11EdgeS002G031082Y = N3.frac (314109315600000) (1611759007997881) := rfl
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
  have hInt17 : 0 < (8058795039989405000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8058795039989404999 rfl
  have hInt18 : (0 : Int) * 8058795039989405000 ≤ (39389356584967103869 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 39389356584967103869 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G031082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1611759007997881 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1611759007997880 rfl
  have hInt22 : (0 : Int) * 1611759007997881 ≤ (314109315600000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 314109315600000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G031082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G031082F02LogValue.lo = N3.frac (3491006300535) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G031082F02LogValue.hi = N3.frac (1745503150295) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (3491006300535 : Int) * (2199023255552 : Int) = (3491006300535 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G031082F02LogValue.lo) = N3.frac (3491006300535) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1745503150295 : Int) * (1099511627776 : Int) = (1745503150295 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G031082F02LogValue.hi) = N3.frac (1745503150295) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G031082F02AtanValue.lo = N3.frac (841645956895) (549755813888) := rfl
  have hBridge37 : q11EdgeS002G031082F02AtanValue.hi = N3.frac (26301436153) (17179869184) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((3491006300535 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1291983044983 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G031082F02LogValue.lo) - (1 : Rat)) = N3.frac (1291983044983) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (8058795039989405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (17721477704663811410687426560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (39389356584967103869 : Int) * (1291983044983 : Int) * (17721477704663811410687426560000 : Int) = (50890380860566981019557460339227 : Int) * 8058795039989405000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G031082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G031082F02LogValue.lo) - (1 : Rat))) = N3.frac (50890380860566981019557460339227) (17721477704663811410687426560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1611759007997881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (6922452228384301332299776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (314109315600000 : Int) * (841645956895 : Int) * (6922452228384301332299776 : Int) = (2065381527326527742671875 : Int) * 1611759007997881 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS002G031082Y * q11EdgeS002G031082F02AtanValue.lo) = N3.frac (2065381527326527742671875) (6922452228384301332299776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (17721477704663811410687426560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (6922452228384301332299776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (17721477704663811410687426560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((50890380860566981019557460339227 : Int) * 6922452228384301332299776 + (2065381527326527742671875 : Int) * 17721477704663811410687426560000) * (17721477704663811410687426560000 : Int) = (56177757570522892040797460339227 : Int) * 17721477704663811410687426560000 * 6922452228384301332299776 := rfl
  have hBridge57 : ((q11EdgeS002G031082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G031082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G031082Y * q11EdgeS002G031082F02AtanValue.lo)) = N3.frac (56177757570522892040797460339227) (17721477704663811410687426560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1745503150295 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (645991522519 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G031082F02LogValue.hi) - (1 : Rat)) = N3.frac (645991522519) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (8058795039989405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (8860738852331905705343713280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (39389356584967103869 : Int) * (645991522519 : Int) * (8860738852331905705343713280000 : Int) = (25445190431366697815865325526011 : Int) * 8058795039989405000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS002G031082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G031082F02LogValue.hi) - (1 : Rat))) = N3.frac (25445190431366697815865325526011) (8860738852331905705343713280000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1611759007997881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (216326632137009416634368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (314109315600000 : Int) * (26301436153 : Int) * (216326632137009416634368 : Int) = (64543172729030678803125 : Int) * 1611759007997881 * 17179869184 := rfl
  have hBridge72 : (q11EdgeS002G031082Y * q11EdgeS002G031082F02AtanValue.hi) = N3.frac (64543172729030678803125) (216326632137009416634368) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (8860738852331905705343713280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (216326632137009416634368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (8860738852331905705343713280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((25445190431366697815865325526011 : Int) * 216326632137009416634368 + (64543172729030678803125 : Int) * 8860738852331905705343713280000) * (8860738852331905705343713280000 : Int) = (28088878786347794419641325526011 : Int) * 8860738852331905705343713280000 * 216326632137009416634368 := rfl
  have hBridge77 : ((q11EdgeS002G031082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G031082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G031082Y * q11EdgeS002G031082F02AtanValue.hi)) = N3.frac (28088878786347794419641325526011) (8860738852331905705343713280000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (17721477704663811410687426560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (3485493630980 : Int) * 17721477704663811410687426560000 ≤ (56177757570522892040797460339227 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11348029205455840263789086769152 rfl
  have hInt80 : (56177757570522892040797460339227 : Int) * 1099511627776 < ((3485493630980 : Int)+1) * 17721477704663811410687426560000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6373448499207971146898339790847 rfl
  have hBridge81 : (rdn ((q11EdgeS002G031082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G031082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G031082Y * q11EdgeS002G031082F02AtanValue.lo))) = N3.frac (3485493630980) 1099511627776 := root129_rdn_cert (3485493630980 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (8860738852331905705343713280000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((3485493631116 : Int)-1) * 8860738852331905705343713280000 < (28088878786347794419641325526011 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3926966320998595738007330881535 rfl
  have hInt84 : (28088878786347794419641325526011 : Int) * 1099511627776 ≤ (3485493631116 : Int) * 8860738852331905705343713280000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4933772531333309967336382398464 rfl
  have hBridge85 : (rup ((q11EdgeS002G031082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G031082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G031082Y * q11EdgeS002G031082F02AtanValue.hi))) = N3.frac (3485493631116) 1099511627776 := root129_rup_cert (3485493631116 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G031082F02.g.lo = N3.frac (871373407745) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3485493630980 : Int) * 274877906944 = (871373407745 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G031082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G031082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G031082Y * q11EdgeS002G031082F02AtanValue.lo))) = q11EdgeS002G031082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G031082F02.g.hi = N3.frac (871373407779) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3485493631116 : Int) * 274877906944 = (871373407779 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G031082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G031082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G031082Y * q11EdgeS002G031082F02AtanValue.hi))) = q11EdgeS002G031082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G031082F02.l.lo = N3.frac (3491006300535) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3491006300535 : Int) * 2199023255552 = (3491006300535 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G031082F02LogValue.lo) = q11EdgeS002G031082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G031082F02.l.hi = N3.frac (1745503150295) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1745503150295 : Int) * 1099511627776 = (1745503150295 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G031082F02LogValue.hi) = q11EdgeS002G031082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G031082F02.a.lo = N3.frac (841645956895) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (841645956895 : Int) * 549755813888 = (841645956895 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS002G031082F02AtanValue.lo = q11EdgeS002G031082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G031082F02.a.hi = N3.frac (26301436153) (17179869184) := rfl
  have hInt112 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (26301436153 : Int) * 17179869184 = (26301436153 : Int) * 17179869184 := rfl
  have hBridge115 : q11EdgeS002G031082F02AtanValue.hi = q11EdgeS002G031082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G031082F02_exact : edge (q11EdgeS002G031082X + frequencyEdge 2) q11EdgeS002G031082Y = q11EdgeS002G031082F02 := by
  rw [q11EdgeS002G031082F02U_exact]
  exact q11EdgeS002G031082F02AtU_exact

end Li2Lean.P0.Q11Data
end
