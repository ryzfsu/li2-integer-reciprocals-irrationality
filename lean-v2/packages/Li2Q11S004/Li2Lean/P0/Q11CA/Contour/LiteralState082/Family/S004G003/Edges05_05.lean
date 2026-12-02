/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G003.Coordinates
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
def q11EdgeS004G003082P05U : Rat := ((145474797735315204917 : Rat) / 107476787226575102500)
def q11EdgeS004G003082P05LogArgument : Rat := ((25083818765619119375341404280129700976889 : Rat) / 11551259792546497113127612072885506250000)
def q11EdgeS004G003082P05AtanArgument : Rat := ((145474797735315204917 : Rat) / 62617106205000000000)
theorem q11EdgeS004G003082P05U_exact : q11EdgeS004G003082X - pinnedEdge 5 = q11EdgeS004G003082P05U := by
  have hBridge1 : q11EdgeS004G003082X = N3.frac (479033973117136839209) (214953574453150205000) := rfl
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (214953574453150205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (107476787226575102500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((479033973117136839209 : Int) * 32 - (28 : Int) * 214953574453150205000) * (107476787226575102500 : Int) = (145474797735315204917 : Int) * 214953574453150205000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G003082X - pinnedEdge 5) = N3.frac (145474797735315204917) (107476787226575102500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G003082P05U = N3.frac (145474797735315204917) (107476787226575102500) := rfl
  have hInt9 : (107476787226575102500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (107476787226575102500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (145474797735315204917 : Int) * 107476787226575102500 = (145474797735315204917 : Int) * 107476787226575102500 := rfl
  have hBridge12 : (q11EdgeS004G003082X - pinnedEdge 5) = q11EdgeS004G003082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G003082P05LogArgument_exact : q11EdgeS004G003082P05U ^ 2 + q11EdgeS004G003082Y ^ 2 = q11EdgeS004G003082P05LogArgument := by
  have hBridge1 : q11EdgeS004G003082P05U = N3.frac (145474797735315204917) (107476787226575102500) := rfl
  have hInt2 : (107476787226575102500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (107476787226575102500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (11551259792546497113127612072885506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (145474797735315204917 : Int) * (145474797735315204917 : Int) * (11551259792546497113127612072885506250000 : Int) = (21162916776130869873316404280129700976889 : Int) * 107476787226575102500 * 107476787226575102500 := rfl
  have hBridge6 : (q11EdgeS004G003082P05U * q11EdgeS004G003082P05U) = N3.frac (21162916776130869873316404280129700976889) (11551259792546497113127612072885506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082P05U ^ 2) = (q11EdgeS004G003082P05U * q11EdgeS004G003082P05U) := pow_two q11EdgeS004G003082P05U
  have hBridge8 : (q11EdgeS004G003082P05U ^ 2) = N3.frac (21162916776130869873316404280129700976889) (11551259792546497113127612072885506250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G003082Y = N3.frac (25046842482000000) (42990714890630041) := rfl
  have hInt10 : (42990714890630041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (42990714890630041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1848201566807439538100417931661681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (25046842482000000 : Int) * (25046842482000000 : Int) * (1848201566807439538100417931661681 : Int) = (627344318318119920324000000000000 : Int) * 42990714890630041 * 42990714890630041 := rfl
  have hBridge14 : (q11EdgeS004G003082Y * q11EdgeS004G003082Y) = N3.frac (627344318318119920324000000000000) (1848201566807439538100417931661681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G003082Y ^ 2) = (q11EdgeS004G003082Y * q11EdgeS004G003082Y) := pow_two q11EdgeS004G003082Y
  have hBridge16 : (q11EdgeS004G003082Y ^ 2) = N3.frac (627344318318119920324000000000000) (1848201566807439538100417931661681) := hBridge15.trans hBridge14
  have hInt17 : (11551259792546497113127612072885506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1848201566807439538100417931661681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (11551259792546497113127612072885506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((21162916776130869873316404280129700976889 : Int) * 1848201566807439538100417931661681 + (627344318318119920324000000000000 : Int) * 11551259792546497113127612072885506250000) * (11551259792546497113127612072885506250000 : Int) = (25083818765619119375341404280129700976889 : Int) * 11551259792546497113127612072885506250000 * 1848201566807439538100417931661681 := rfl
  have hBridge21 : ((q11EdgeS004G003082P05U ^ 2) + (q11EdgeS004G003082Y ^ 2)) = N3.frac (25083818765619119375341404280129700976889) (11551259792546497113127612072885506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G003082P05LogArgument = N3.frac (25083818765619119375341404280129700976889) (11551259792546497113127612072885506250000) := rfl
  have hInt23 : (11551259792546497113127612072885506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (11551259792546497113127612072885506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (25083818765619119375341404280129700976889 : Int) * 11551259792546497113127612072885506250000 = (25083818765619119375341404280129700976889 : Int) * 11551259792546497113127612072885506250000 := rfl
  have hBridge26 : ((q11EdgeS004G003082P05U ^ 2) + (q11EdgeS004G003082Y ^ 2)) = q11EdgeS004G003082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G003082P05AtanArgument_exact : q11EdgeS004G003082P05U / q11EdgeS004G003082Y = q11EdgeS004G003082P05AtanArgument := by
  have hBridge1 : q11EdgeS004G003082P05U = N3.frac (145474797735315204917) (107476787226575102500) := rfl
  have hBridge2 : q11EdgeS004G003082Y = N3.frac (25046842482000000) (42990714890630041) := rfl
  have hInt3 : (107476787226575102500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (42990714890630041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (62617106205000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (25046842482000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (145474797735315204917 : Int) * 42990714890630041 * (62617106205000000000 : Int) = (145474797735315204917 : Int) * 107476787226575102500 * (25046842482000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G003082P05U / q11EdgeS004G003082Y) = N3.frac (145474797735315204917) (62617106205000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G003082P05AtanArgument = N3.frac (145474797735315204917) (62617106205000000000) := rfl
  have hInt10 : (62617106205000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (62617106205000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (145474797735315204917 : Int) * 62617106205000000000 = (145474797735315204917 : Int) * 62617106205000000000 := rfl
  have hBridge13 : (q11EdgeS004G003082P05U / q11EdgeS004G003082Y) = q11EdgeS004G003082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G003082P05LogK : Int := 1
def q11EdgeS004G003082P05LogDown : Rat := ((1193807034779 : Rat) / 1099511627776)
def q11EdgeS004G003082P05LogUp : Rat := ((298451758695 : Rat) / 274877906944)
def q11EdgeS004G003082P05LogY : Rat := ((94295407003 : Rat) / 2293318662555)
theorem q11EdgeS004G003082P05LogK_exact : logRed q11EdgeS004G003082P05LogArgument = q11EdgeS004G003082P05LogK := by
  have hBridge1 : q11EdgeS004G003082P05LogArgument = N3.frac (25083818765619119375341404280129700976889) (11551259792546497113127612072885506250000) := rfl
  have hInt2 : (11551259792546497113127612072885506250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (272937197264407416776309805566084372009 : Int) * 25083818765619119375341404280129700976889 + (-592689222953330247919568793189085104382 : Int) * 11551259792546497113127612072885506250000 = 1 := rfl
  have hBridge4 : q11EdgeS004G003082P05LogArgument.num = (25083818765619119375341404280129700976889 : Int) ∧ q11EdgeS004G003082P05LogArgument.den = (11551259792546497113127612072885506250000 : Nat) := N3.canonical hInt2 (272937197264407416776309805566084372009) (-592689222953330247919568793189085104382) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 134 ≤ 25083818765619119375341404280129700976889 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (25083818765619119375341404280129700976889 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 25083818765619119375341404280129700976889 = 134 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 133 ≤ 11551259792546497113127612072885506250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (11551259792546497113127612072885506250000 : Nat) < 2 ^ (133 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 11551259792546497113127612072885506250000 = 133 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (11551259792546497113127612072885506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (23102519585092994226255224145771012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (25083818765619119375341404280129700976889 : Int) * 1 * (23102519585092994226255224145771012500000 : Int) = (25083818765619119375341404280129700976889 : Int) * 11551259792546497113127612072885506250000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS004G003082P05LogArgument / pow2z (1 : Int)) = N3.frac (25083818765619119375341404280129700976889) (23102519585092994226255224145771012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (23102519585092994226255224145771012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23102519585092994226255224145771012499999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (25083818765619119375341404280129700976889 : Int) * 3 ≤ (4 : Int) * 23102519585092994226255224145771012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17158622043514618778996683742694947069333 rfl
  have hBridge42 : (q11EdgeS004G003082P05LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (23102519585092994226255224145771012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23102519585092994226255224145771012499999 rfl
  have hInt45 : (2 : Int) * 23102519585092994226255224145771012500000 ≤ (25083818765619119375341404280129700976889 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29046417126671369673513764548847077930667 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G003082P05LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (134 : Int) - 133 = 1 := rfl
  have he : (Nat.log2 q11EdgeS004G003082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G003082P05LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 25083818765619119375341404280129700976889 : Int) - (Nat.log2 11551259792546497113127612072885506250000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G003082P05LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS004G003082P05LogDown_exact : rdn (q11EdgeS004G003082P05LogArgument / pow2z q11EdgeS004G003082P05LogK) = q11EdgeS004G003082P05LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G003082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G003082P05LogK]
  have hBridge8 : pow2z q11EdgeS004G003082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G003082P05LogArgument = N3.frac (25083818765619119375341404280129700976889) (11551259792546497113127612072885506250000) := rfl
  have hInt10 : (11551259792546497113127612072885506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (23102519585092994226255224145771012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (25083818765619119375341404280129700976889 : Int) * 1 * (23102519585092994226255224145771012500000 : Int) = (25083818765619119375341404280129700976889 : Int) * 11551259792546497113127612072885506250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G003082P05LogArgument / pow2z q11EdgeS004G003082P05LogK) = N3.frac (25083818765619119375341404280129700976889) (23102519585092994226255224145771012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (23102519585092994226255224145771012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1193807034779 : Int) * 23102519585092994226255224145771012500000 ≤ (25083818765619119375341404280129700976889 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20412160596971169054205328145818008968864 rfl
  have hInt18 : (25083818765619119375341404280129700976889 : Int) * 1099511627776 < ((1193807034779 : Int)+1) * 23102519585092994226255224145771012500000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2690358988121825172049895999953003531135 rfl
  have hBridge19 : (rdn (q11EdgeS004G003082P05LogArgument / pow2z q11EdgeS004G003082P05LogK)) = N3.frac (1193807034779) 1099511627776 := root129_rdn_cert (1193807034779 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G003082P05LogDown = N3.frac (1193807034779) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1193807034779 : Int) * 1099511627776 = (1193807034779 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G003082P05LogArgument / pow2z q11EdgeS004G003082P05LogK)) = q11EdgeS004G003082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G003082P05LogUp_exact : rup (q11EdgeS004G003082P05LogArgument / pow2z q11EdgeS004G003082P05LogK) = q11EdgeS004G003082P05LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G003082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G003082P05LogK]
  have hBridge8 : pow2z q11EdgeS004G003082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G003082P05LogArgument = N3.frac (25083818765619119375341404280129700976889) (11551259792546497113127612072885506250000) := rfl
  have hInt10 : (11551259792546497113127612072885506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (23102519585092994226255224145771012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (25083818765619119375341404280129700976889 : Int) * 1 * (23102519585092994226255224145771012500000 : Int) = (25083818765619119375341404280129700976889 : Int) * 11551259792546497113127612072885506250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G003082P05LogArgument / pow2z q11EdgeS004G003082P05LogK) = N3.frac (25083818765619119375341404280129700976889) (23102519585092994226255224145771012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (23102519585092994226255224145771012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1193807034780 : Int)-1) * 23102519585092994226255224145771012500000 < (25083818765619119375341404280129700976889 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20412160596971169054205328145818008968863 rfl
  have hInt18 : (25083818765619119375341404280129700976889 : Int) * 1099511627776 ≤ (1193807034780 : Int) * 23102519585092994226255224145771012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2690358988121825172049895999953003531136 rfl
  have hBridge19 : (rup (q11EdgeS004G003082P05LogArgument / pow2z q11EdgeS004G003082P05LogK)) = N3.frac (1193807034780) 1099511627776 := root129_rup_cert (1193807034780 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G003082P05LogUp = N3.frac (298451758695) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1193807034780 : Int) * 274877906944 = (298451758695 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G003082P05LogArgument / pow2z q11EdgeS004G003082P05LogK)) = q11EdgeS004G003082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G003082P05LogY_exact : logCoordinate q11EdgeS004G003082P05LogDown = q11EdgeS004G003082P05LogY := by
  have hBridge1 : q11EdgeS004G003082P05LogDown = N3.frac (1193807034779) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1193807034779 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (94295407003 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G003082P05LogDown - (1 : Rat)) = N3.frac (94295407003) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1193807034779 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2293318662555 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G003082P05LogDown + (1 : Rat)) = N3.frac (2293318662555) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2293318662555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2293318662555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (94295407003 : Int) * 1099511627776 * (2293318662555 : Int) = (94295407003 : Int) * 1099511627776 * (2293318662555 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G003082P05LogDown - (1 : Rat)) / (q11EdgeS004G003082P05LogDown + (1 : Rat))) = N3.frac (94295407003) (2293318662555) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G003082P05LogDown = ((q11EdgeS004G003082P05LogDown - (1 : Rat)) / (q11EdgeS004G003082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G003082P05LogDown = N3.frac (94295407003) (2293318662555) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G003082P05LogY = N3.frac (94295407003) (2293318662555) := rfl
  have hInt23 : (2293318662555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2293318662555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (94295407003 : Int) * 2293318662555 = (94295407003 : Int) * 2293318662555 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G003082P05LogDown = q11EdgeS004G003082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G003082P05LogH0 : Rat := ((14762516920724124654421529934485598701460897960799324523795404543154207334472863369203093501168332319252407732494103945890508 : Rat) / 14754193777883998156922805532780277838472643326927177513790238490704980034824382124712287125963003901856612762004380244140625)
def q11EdgeS004G003082P05LogH1 : Rat := ((936065565111447504889785340195265625790331617174380847008240321991836471382236301851261485436943987 : Rat) / 2805347547265652856285262538769618139470774653258726114389850161949244231115624585110748646834765625)
def q11EdgeS004G003082P05LogH2 : Rat := ((106810189701676066344102400509025749279411173605542380718715654433188329568 : Rat) / 533405957616350513729116454204794017688567737650160167703481994631938390625)
def q11EdgeS004G003082P05LogH3 : Rat := ((101554819568930172309742716459646481175262068535789 : Rat) / 709948901442018546052986829266752833945270736949375)
def q11EdgeS004G003082P05LogH4 : Rat := ((2145645925270012827532828 : Rat) / 19284138456084531183469425)
def q11EdgeS004G003082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G003082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G003082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G003082P05LogP1 : Rat := ((8891623781861421442009 : Rat) / 5259310488023053959128025)
def q11EdgeS004G003082P05LogP2 : Rat := ((79060973478163606720203120532810864949956081 : Rat) / 27660346809429294002064421919483876647218340400625)
def q11EdgeS004G003082P05LogP3 : Rat := ((702980431995554627502284478054092212646964436408415983916238406729 : Rat) / 145474352077186503744304487510398368460518473904589136646404180354165015625)
def q11EdgeS004G003082P05LogP4 : Rat := ((6250637527314889229617629725593689667365751968352139362777616607065777461744523828878561 : Rat) / 765094785617905324441435237846259492582938541797834394833595498713430244849715795939295085500390625)
def q11EdgeS004G003082P05LogP5 : Rat := ((55578317289668539341704048010934677099792838953640491349298172059270624387348173782788447098090772973964869049 : Rat) / 4023871030331999497342583327121893955947084543707412049215519588374085464043013306739714670717182882324530753273921884765625)
def q11EdgeS004G003082P05LogP6 : Rat := ((494181487768656604242329808075363971566966034760899286732561303100324146802668271810485750744966709116201288620649517179296432479441 : Rat) / 21162787112277217236654294382804122497561147675460618960727044227592132546804656705511878348374484999109238815855256600630393144963483292656494140625)
theorem q11EdgeS004G003082P05LogH6_exact : hsum (q11EdgeS004G003082P05LogY ^ 2) 6 0 = q11EdgeS004G003082P05LogH6 := by
  have hBridge1 : q11EdgeS004G003082P05LogY = N3.frac (94295407003) (2293318662555) := rfl
  have hInt2 : (2293318662555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2293318662555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5259310488023053959128025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (94295407003 : Int) * (94295407003 : Int) * (5259310488023053959128025 : Int) = (8891623781861421442009 : Int) * 2293318662555 * 2293318662555 := rfl
  have hBridge6 : (q11EdgeS004G003082P05LogY * q11EdgeS004G003082P05LogY) = N3.frac (8891623781861421442009) (5259310488023053959128025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082P05LogY ^ 2) = (q11EdgeS004G003082P05LogY * q11EdgeS004G003082P05LogY) := pow_two q11EdgeS004G003082P05LogY
  have hBridge8 : (q11EdgeS004G003082P05LogY ^ 2) = N3.frac (8891623781861421442009) (5259310488023053959128025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G003082P05LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G003082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G003082P05LogH5_exact : hsum (q11EdgeS004G003082P05LogY ^ 2) 5 1 = q11EdgeS004G003082P05LogH5 := by
  have hBridge1 : q11EdgeS004G003082P05LogY = N3.frac (94295407003) (2293318662555) := rfl
  have hInt2 : (2293318662555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2293318662555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5259310488023053959128025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (94295407003 : Int) * (94295407003 : Int) * (5259310488023053959128025 : Int) = (8891623781861421442009 : Int) * 2293318662555 * 2293318662555 := rfl
  have hBridge6 : (q11EdgeS004G003082P05LogY * q11EdgeS004G003082P05LogY) = N3.frac (8891623781861421442009) (5259310488023053959128025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082P05LogY ^ 2) = (q11EdgeS004G003082P05LogY * q11EdgeS004G003082P05LogY) := pow_two q11EdgeS004G003082P05LogY
  have hBridge8 : (q11EdgeS004G003082P05LogY ^ 2) = N3.frac (8891623781861421442009) (5259310488023053959128025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G003082P05LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G003082P05LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5259310488023053959128025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8891623781861421442009 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5259310488023053959128025 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G003082P05LogY ^ 2) * q11EdgeS004G003082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G003082P05LogY ^ 2) * q11EdgeS004G003082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G003082P05LogY ^ 2) * q11EdgeS004G003082P05LogH6)) = q11EdgeS004G003082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G003082P05LogY ^ 2) 5 0 q11EdgeS004G003082P05LogH6 q11EdgeS004G003082P05LogH5 q11EdgeS004G003082P05LogH6_exact hBridge32
theorem q11EdgeS004G003082P05LogH4_exact : hsum (q11EdgeS004G003082P05LogY ^ 2) 4 2 = q11EdgeS004G003082P05LogH4 := by
  have hBridge1 : q11EdgeS004G003082P05LogY = N3.frac (94295407003) (2293318662555) := rfl
  have hInt2 : (2293318662555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2293318662555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5259310488023053959128025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (94295407003 : Int) * (94295407003 : Int) * (5259310488023053959128025 : Int) = (8891623781861421442009 : Int) * 2293318662555 * 2293318662555 := rfl
  have hBridge6 : (q11EdgeS004G003082P05LogY * q11EdgeS004G003082P05LogY) = N3.frac (8891623781861421442009) (5259310488023053959128025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082P05LogY ^ 2) = (q11EdgeS004G003082P05LogY * q11EdgeS004G003082P05LogY) := pow_two q11EdgeS004G003082P05LogY
  have hBridge8 : (q11EdgeS004G003082P05LogY ^ 2) = N3.frac (8891623781861421442009) (5259310488023053959128025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G003082P05LogH4 = N3.frac (2145645925270012827532828) (19284138456084531183469425) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G003082P05LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5259310488023053959128025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (57852415368253593550408275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8891623781861421442009 : Int) * (1 : Int) * (57852415368253593550408275 : Int) = (8891623781861421442009 : Int) * 5259310488023053959128025 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G003082P05LogY ^ 2) * q11EdgeS004G003082P05LogH5) = N3.frac (8891623781861421442009) (57852415368253593550408275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (57852415368253593550408275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (19284138456084531183469425 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 57852415368253593550408275 + (8891623781861421442009 : Int) * 9) * (19284138456084531183469425 : Int) = (2145645925270012827532828 : Int) * 9 * 57852415368253593550408275 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G003082P05LogY ^ 2) * q11EdgeS004G003082P05LogH5)) = N3.frac (2145645925270012827532828) (19284138456084531183469425) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (19284138456084531183469425 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19284138456084531183469425 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2145645925270012827532828 : Int) * 19284138456084531183469425 = (2145645925270012827532828 : Int) * 19284138456084531183469425 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G003082P05LogY ^ 2) * q11EdgeS004G003082P05LogH5)) = q11EdgeS004G003082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G003082P05LogY ^ 2) 4 1 q11EdgeS004G003082P05LogH5 q11EdgeS004G003082P05LogH4 q11EdgeS004G003082P05LogH5_exact hBridge32
theorem q11EdgeS004G003082P05LogH3_exact : hsum (q11EdgeS004G003082P05LogY ^ 2) 3 3 = q11EdgeS004G003082P05LogH3 := by
  have hBridge1 : q11EdgeS004G003082P05LogY = N3.frac (94295407003) (2293318662555) := rfl
  have hInt2 : (2293318662555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2293318662555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5259310488023053959128025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (94295407003 : Int) * (94295407003 : Int) * (5259310488023053959128025 : Int) = (8891623781861421442009 : Int) * 2293318662555 * 2293318662555 := rfl
  have hBridge6 : (q11EdgeS004G003082P05LogY * q11EdgeS004G003082P05LogY) = N3.frac (8891623781861421442009) (5259310488023053959128025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082P05LogY ^ 2) = (q11EdgeS004G003082P05LogY * q11EdgeS004G003082P05LogY) := pow_two q11EdgeS004G003082P05LogY
  have hBridge8 : (q11EdgeS004G003082P05LogY ^ 2) = N3.frac (8891623781861421442009) (5259310488023053959128025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G003082P05LogH3 = N3.frac (101554819568930172309742716459646481175262068535789) (709948901442018546052986829266752833945270736949375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G003082P05LogH4 = N3.frac (2145645925270012827532828) (19284138456084531183469425) := rfl
  have hInt19 : (5259310488023053959128025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (19284138456084531183469425 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (101421271634574078007569547038107547706467248135625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8891623781861421442009 : Int) * (2145645925270012827532828 : Int) * (101421271634574078007569547038107547706467248135625 : Int) = (19078276336584900310452774505561924113545771452 : Int) * 5259310488023053959128025 * 19284138456084531183469425 := rfl
  have hBridge23 : ((q11EdgeS004G003082P05LogY ^ 2) * q11EdgeS004G003082P05LogH4) = N3.frac (19078276336584900310452774505561924113545771452) (101421271634574078007569547038107547706467248135625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (101421271634574078007569547038107547706467248135625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (709948901442018546052986829266752833945270736949375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 101421271634574078007569547038107547706467248135625 + (19078276336584900310452774505561924113545771452 : Int) * 7) * (709948901442018546052986829266752833945270736949375 : Int) = (101554819568930172309742716459646481175262068535789 : Int) * 7 * 101421271634574078007569547038107547706467248135625 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G003082P05LogY ^ 2) * q11EdgeS004G003082P05LogH4)) = N3.frac (101554819568930172309742716459646481175262068535789) (709948901442018546052986829266752833945270736949375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (709948901442018546052986829266752833945270736949375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (709948901442018546052986829266752833945270736949375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (101554819568930172309742716459646481175262068535789 : Int) * 709948901442018546052986829266752833945270736949375 = (101554819568930172309742716459646481175262068535789 : Int) * 709948901442018546052986829266752833945270736949375 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G003082P05LogY ^ 2) * q11EdgeS004G003082P05LogH4)) = q11EdgeS004G003082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G003082P05LogY ^ 2) 3 2 q11EdgeS004G003082P05LogH4 q11EdgeS004G003082P05LogH3 q11EdgeS004G003082P05LogH4_exact hBridge32
theorem q11EdgeS004G003082P05LogH2_exact : hsum (q11EdgeS004G003082P05LogY ^ 2) 2 4 = q11EdgeS004G003082P05LogH2 := by
  have hBridge1 : q11EdgeS004G003082P05LogY = N3.frac (94295407003) (2293318662555) := rfl
  have hInt2 : (2293318662555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2293318662555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5259310488023053959128025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (94295407003 : Int) * (94295407003 : Int) * (5259310488023053959128025 : Int) = (8891623781861421442009 : Int) * 2293318662555 * 2293318662555 := rfl
  have hBridge6 : (q11EdgeS004G003082P05LogY * q11EdgeS004G003082P05LogY) = N3.frac (8891623781861421442009) (5259310488023053959128025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082P05LogY ^ 2) = (q11EdgeS004G003082P05LogY * q11EdgeS004G003082P05LogY) := pow_two q11EdgeS004G003082P05LogY
  have hBridge8 : (q11EdgeS004G003082P05LogY ^ 2) = N3.frac (8891623781861421442009) (5259310488023053959128025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G003082P05LogH2 = N3.frac (106810189701676066344102400509025749279411173605542380718715654433188329568) (533405957616350513729116454204794017688567737650160167703481994631938390625) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G003082P05LogH3 = N3.frac (101554819568930172309742716459646481175262068535789) (709948901442018546052986829266752833945270736949375) := rfl
  have hInt19 : (5259310488023053959128025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (709948901442018546052986829266752833945270736949375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (533405957616350513729116454204794017688567737650160167703481994631938390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8891623781861421442009 : Int) * (101554819568930172309742716459646481175262068535789 : Int) * (533405957616350513729116454204794017688567737650160167703481994631938390625 : Int) = (128998178405963598279109668066945741697626075510347178019255506800651443 : Int) * 5259310488023053959128025 * 709948901442018546052986829266752833945270736949375 := rfl
  have hBridge23 : ((q11EdgeS004G003082P05LogY ^ 2) * q11EdgeS004G003082P05LogH3) = N3.frac (128998178405963598279109668066945741697626075510347178019255506800651443) (533405957616350513729116454204794017688567737650160167703481994631938390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (533405957616350513729116454204794017688567737650160167703481994631938390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (533405957616350513729116454204794017688567737650160167703481994631938390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 533405957616350513729116454204794017688567737650160167703481994631938390625 + (128998178405963598279109668066945741697626075510347178019255506800651443 : Int) * 5) * (533405957616350513729116454204794017688567737650160167703481994631938390625 : Int) = (106810189701676066344102400509025749279411173605542380718715654433188329568 : Int) * 5 * 533405957616350513729116454204794017688567737650160167703481994631938390625 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G003082P05LogY ^ 2) * q11EdgeS004G003082P05LogH3)) = N3.frac (106810189701676066344102400509025749279411173605542380718715654433188329568) (533405957616350513729116454204794017688567737650160167703481994631938390625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (533405957616350513729116454204794017688567737650160167703481994631938390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (533405957616350513729116454204794017688567737650160167703481994631938390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (106810189701676066344102400509025749279411173605542380718715654433188329568 : Int) * 533405957616350513729116454204794017688567737650160167703481994631938390625 = (106810189701676066344102400509025749279411173605542380718715654433188329568 : Int) * 533405957616350513729116454204794017688567737650160167703481994631938390625 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G003082P05LogY ^ 2) * q11EdgeS004G003082P05LogH3)) = q11EdgeS004G003082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G003082P05LogY ^ 2) 2 3 q11EdgeS004G003082P05LogH3 q11EdgeS004G003082P05LogH2 q11EdgeS004G003082P05LogH3_exact hBridge32
theorem q11EdgeS004G003082P05LogH1_exact : hsum (q11EdgeS004G003082P05LogY ^ 2) 1 5 = q11EdgeS004G003082P05LogH1 := by
  have hBridge1 : q11EdgeS004G003082P05LogY = N3.frac (94295407003) (2293318662555) := rfl
  have hInt2 : (2293318662555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2293318662555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5259310488023053959128025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (94295407003 : Int) * (94295407003 : Int) * (5259310488023053959128025 : Int) = (8891623781861421442009 : Int) * 2293318662555 * 2293318662555 := rfl
  have hBridge6 : (q11EdgeS004G003082P05LogY * q11EdgeS004G003082P05LogY) = N3.frac (8891623781861421442009) (5259310488023053959128025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082P05LogY ^ 2) = (q11EdgeS004G003082P05LogY * q11EdgeS004G003082P05LogY) := pow_two q11EdgeS004G003082P05LogY
  have hBridge8 : (q11EdgeS004G003082P05LogY ^ 2) = N3.frac (8891623781861421442009) (5259310488023053959128025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G003082P05LogH1 = N3.frac (936065565111447504889785340195265625790331617174380847008240321991836471382236301851261485436943987) (2805347547265652856285262538769618139470774653258726114389850161949244231115624585110748646834765625) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G003082P05LogH2 = N3.frac (106810189701676066344102400509025749279411173605542380718715654433188329568) (533405957616350513729116454204794017688567737650160167703481994631938390625) := rfl
  have hInt19 : (5259310488023053959128025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (533405957616350513729116454204794017688567737650160167703481994631938390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2805347547265652856285262538769618139470774653258726114389850161949244231115624585110748646834765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8891623781861421442009 : Int) * (106810189701676066344102400509025749279411173605542380718715654433188329568 : Int) * (2805347547265652856285262538769618139470774653258726114389850161949244231115624585110748646834765625 : Int) = (949716022896552794697827272059579300073399421472142211623601342088394343694773481011936492022112 : Int) * 5259310488023053959128025 * 533405957616350513729116454204794017688567737650160167703481994631938390625 := rfl
  have hBridge23 : ((q11EdgeS004G003082P05LogY ^ 2) * q11EdgeS004G003082P05LogH2) = N3.frac (949716022896552794697827272059579300073399421472142211623601342088394343694773481011936492022112) (2805347547265652856285262538769618139470774653258726114389850161949244231115624585110748646834765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2805347547265652856285262538769618139470774653258726114389850161949244231115624585110748646834765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2805347547265652856285262538769618139470774653258726114389850161949244231115624585110748646834765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2805347547265652856285262538769618139470774653258726114389850161949244231115624585110748646834765625 + (949716022896552794697827272059579300073399421472142211623601342088394343694773481011936492022112 : Int) * 3) * (2805347547265652856285262538769618139470774653258726114389850161949244231115624585110748646834765625 : Int) = (936065565111447504889785340195265625790331617174380847008240321991836471382236301851261485436943987 : Int) * 3 * 2805347547265652856285262538769618139470774653258726114389850161949244231115624585110748646834765625 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G003082P05LogY ^ 2) * q11EdgeS004G003082P05LogH2)) = N3.frac (936065565111447504889785340195265625790331617174380847008240321991836471382236301851261485436943987) (2805347547265652856285262538769618139470774653258726114389850161949244231115624585110748646834765625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2805347547265652856285262538769618139470774653258726114389850161949244231115624585110748646834765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2805347547265652856285262538769618139470774653258726114389850161949244231115624585110748646834765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (936065565111447504889785340195265625790331617174380847008240321991836471382236301851261485436943987 : Int) * 2805347547265652856285262538769618139470774653258726114389850161949244231115624585110748646834765625 = (936065565111447504889785340195265625790331617174380847008240321991836471382236301851261485436943987 : Int) * 2805347547265652856285262538769618139470774653258726114389850161949244231115624585110748646834765625 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G003082P05LogY ^ 2) * q11EdgeS004G003082P05LogH2)) = q11EdgeS004G003082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G003082P05LogY ^ 2) 1 4 q11EdgeS004G003082P05LogH2 q11EdgeS004G003082P05LogH1 q11EdgeS004G003082P05LogH2_exact hBridge32
theorem q11EdgeS004G003082P05LogH0_exact : hsum (q11EdgeS004G003082P05LogY ^ 2) 0 6 = q11EdgeS004G003082P05LogH0 := by
  have hBridge1 : q11EdgeS004G003082P05LogY = N3.frac (94295407003) (2293318662555) := rfl
  have hInt2 : (2293318662555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2293318662555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5259310488023053959128025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (94295407003 : Int) * (94295407003 : Int) * (5259310488023053959128025 : Int) = (8891623781861421442009 : Int) * 2293318662555 * 2293318662555 := rfl
  have hBridge6 : (q11EdgeS004G003082P05LogY * q11EdgeS004G003082P05LogY) = N3.frac (8891623781861421442009) (5259310488023053959128025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082P05LogY ^ 2) = (q11EdgeS004G003082P05LogY * q11EdgeS004G003082P05LogY) := pow_two q11EdgeS004G003082P05LogY
  have hBridge8 : (q11EdgeS004G003082P05LogY ^ 2) = N3.frac (8891623781861421442009) (5259310488023053959128025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G003082P05LogH0 = N3.frac (14762516920724124654421529934485598701460897960799324523795404543154207334472863369203093501168332319252407732494103945890508) (14754193777883998156922805532780277838472643326927177513790238490704980034824382124712287125963003901856612762004380244140625) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G003082P05LogH1 = N3.frac (936065565111447504889785340195265625790331617174380847008240321991836471382236301851261485436943987) (2805347547265652856285262538769618139470774653258726114389850161949244231115624585110748646834765625) := rfl
  have hInt19 : (5259310488023053959128025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2805347547265652856285262538769618139470774653258726114389850161949244231115624585110748646834765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14754193777883998156922805532780277838472643326927177513790238490704980034824382124712287125963003901856612762004380244140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8891623781861421442009 : Int) * (936065565111447504889785340195265625790331617174380847008240321991836471382236301851261485436943987 : Int) * (14754193777883998156922805532780277838472643326927177513790238490704980034824382124712287125963003901856612762004380244140625 : Int) = (8323142840126497498724401705320862988254633872147010005166052449227299648481244490806375205328417395794970489723701749883 : Int) * 5259310488023053959128025 * 2805347547265652856285262538769618139470774653258726114389850161949244231115624585110748646834765625 := rfl
  have hBridge23 : ((q11EdgeS004G003082P05LogY ^ 2) * q11EdgeS004G003082P05LogH1) = N3.frac (8323142840126497498724401705320862988254633872147010005166052449227299648481244490806375205328417395794970489723701749883) (14754193777883998156922805532780277838472643326927177513790238490704980034824382124712287125963003901856612762004380244140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14754193777883998156922805532780277838472643326927177513790238490704980034824382124712287125963003901856612762004380244140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (14754193777883998156922805532780277838472643326927177513790238490704980034824382124712287125963003901856612762004380244140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 14754193777883998156922805532780277838472643326927177513790238490704980034824382124712287125963003901856612762004380244140625 + (8323142840126497498724401705320862988254633872147010005166052449227299648481244490806375205328417395794970489723701749883 : Int) * 1) * (14754193777883998156922805532780277838472643326927177513790238490704980034824382124712287125963003901856612762004380244140625 : Int) = (14762516920724124654421529934485598701460897960799324523795404543154207334472863369203093501168332319252407732494103945890508 : Int) * 1 * 14754193777883998156922805532780277838472643326927177513790238490704980034824382124712287125963003901856612762004380244140625 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G003082P05LogY ^ 2) * q11EdgeS004G003082P05LogH1)) = N3.frac (14762516920724124654421529934485598701460897960799324523795404543154207334472863369203093501168332319252407732494103945890508) (14754193777883998156922805532780277838472643326927177513790238490704980034824382124712287125963003901856612762004380244140625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (14754193777883998156922805532780277838472643326927177513790238490704980034824382124712287125963003901856612762004380244140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14754193777883998156922805532780277838472643326927177513790238490704980034824382124712287125963003901856612762004380244140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (14762516920724124654421529934485598701460897960799324523795404543154207334472863369203093501168332319252407732494103945890508 : Int) * 14754193777883998156922805532780277838472643326927177513790238490704980034824382124712287125963003901856612762004380244140625 = (14762516920724124654421529934485598701460897960799324523795404543154207334472863369203093501168332319252407732494103945890508 : Int) * 14754193777883998156922805532780277838472643326927177513790238490704980034824382124712287125963003901856612762004380244140625 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G003082P05LogY ^ 2) * q11EdgeS004G003082P05LogH1)) = q11EdgeS004G003082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G003082P05LogY ^ 2) 0 5 q11EdgeS004G003082P05LogH1 q11EdgeS004G003082P05LogH0 q11EdgeS004G003082P05LogH1_exact hBridge32
theorem q11EdgeS004G003082P05LogP0_exact : (q11EdgeS004G003082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G003082P05LogP0 := by
  have hBridge1 : q11EdgeS004G003082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G003082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G003082P05LogP1_exact : (q11EdgeS004G003082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G003082P05LogP1 := by
  have hBridge1 : q11EdgeS004G003082P05LogP1 = N3.frac (8891623781861421442009) (5259310488023053959128025) := rfl
  have hBridge2 : q11EdgeS004G003082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G003082P05LogY = N3.frac (94295407003) (2293318662555) := rfl
  have hInt4 : (2293318662555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2293318662555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5259310488023053959128025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (94295407003 : Int) * (94295407003 : Int) * (5259310488023053959128025 : Int) = (8891623781861421442009 : Int) * 2293318662555 * 2293318662555 := rfl
  have hBridge8 : (q11EdgeS004G003082P05LogY * q11EdgeS004G003082P05LogY) = N3.frac (8891623781861421442009) (5259310488023053959128025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G003082P05LogY ^ 2) = (q11EdgeS004G003082P05LogY * q11EdgeS004G003082P05LogY) := pow_two q11EdgeS004G003082P05LogY
  have hBridge10 : (q11EdgeS004G003082P05LogY ^ 2) = N3.frac (8891623781861421442009) (5259310488023053959128025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5259310488023053959128025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5259310488023053959128025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (8891623781861421442009 : Int) * (5259310488023053959128025 : Int) = (8891623781861421442009 : Int) * 1 * 5259310488023053959128025 := rfl
  have hBridge15 : (q11EdgeS004G003082P05LogP0 * (q11EdgeS004G003082P05LogY ^ 2)) = N3.frac (8891623781861421442009) (5259310488023053959128025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5259310488023053959128025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5259310488023053959128025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8891623781861421442009 : Int) * 5259310488023053959128025 = (8891623781861421442009 : Int) * 5259310488023053959128025 := rfl
  have hBridge19 : (q11EdgeS004G003082P05LogP0 * (q11EdgeS004G003082P05LogY ^ 2)) = q11EdgeS004G003082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G003082P05LogY ^ 2) 0 q11EdgeS004G003082P05LogP0 q11EdgeS004G003082P05LogP1 q11EdgeS004G003082P05LogP0_exact hBridge19
theorem q11EdgeS004G003082P05LogP2_exact : (q11EdgeS004G003082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G003082P05LogP2 := by
  have hBridge1 : q11EdgeS004G003082P05LogP2 = N3.frac (79060973478163606720203120532810864949956081) (27660346809429294002064421919483876647218340400625) := rfl
  have hBridge2 : q11EdgeS004G003082P05LogP1 = N3.frac (8891623781861421442009) (5259310488023053959128025) := rfl
  have hBridge3 : q11EdgeS004G003082P05LogY = N3.frac (94295407003) (2293318662555) := rfl
  have hInt4 : (2293318662555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2293318662555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5259310488023053959128025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (94295407003 : Int) * (94295407003 : Int) * (5259310488023053959128025 : Int) = (8891623781861421442009 : Int) * 2293318662555 * 2293318662555 := rfl
  have hBridge8 : (q11EdgeS004G003082P05LogY * q11EdgeS004G003082P05LogY) = N3.frac (8891623781861421442009) (5259310488023053959128025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G003082P05LogY ^ 2) = (q11EdgeS004G003082P05LogY * q11EdgeS004G003082P05LogY) := pow_two q11EdgeS004G003082P05LogY
  have hBridge10 : (q11EdgeS004G003082P05LogY ^ 2) = N3.frac (8891623781861421442009) (5259310488023053959128025) := hBridge9.trans hBridge8
  have hInt11 : (5259310488023053959128025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5259310488023053959128025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (27660346809429294002064421919483876647218340400625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8891623781861421442009 : Int) * (8891623781861421442009 : Int) * (27660346809429294002064421919483876647218340400625 : Int) = (79060973478163606720203120532810864949956081 : Int) * 5259310488023053959128025 * 5259310488023053959128025 := rfl
  have hBridge15 : (q11EdgeS004G003082P05LogP1 * (q11EdgeS004G003082P05LogY ^ 2)) = N3.frac (79060973478163606720203120532810864949956081) (27660346809429294002064421919483876647218340400625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (27660346809429294002064421919483876647218340400625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (27660346809429294002064421919483876647218340400625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (79060973478163606720203120532810864949956081 : Int) * 27660346809429294002064421919483876647218340400625 = (79060973478163606720203120532810864949956081 : Int) * 27660346809429294002064421919483876647218340400625 := rfl
  have hBridge19 : (q11EdgeS004G003082P05LogP1 * (q11EdgeS004G003082P05LogY ^ 2)) = q11EdgeS004G003082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G003082P05LogY ^ 2) 1 q11EdgeS004G003082P05LogP1 q11EdgeS004G003082P05LogP2 q11EdgeS004G003082P05LogP1_exact hBridge19
theorem q11EdgeS004G003082P05LogP3_exact : (q11EdgeS004G003082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G003082P05LogP3 := by
  have hBridge1 : q11EdgeS004G003082P05LogP3 = N3.frac (702980431995554627502284478054092212646964436408415983916238406729) (145474352077186503744304487510398368460518473904589136646404180354165015625) := rfl
  have hBridge2 : q11EdgeS004G003082P05LogP2 = N3.frac (79060973478163606720203120532810864949956081) (27660346809429294002064421919483876647218340400625) := rfl
  have hBridge3 : q11EdgeS004G003082P05LogY = N3.frac (94295407003) (2293318662555) := rfl
  have hInt4 : (2293318662555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2293318662555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5259310488023053959128025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (94295407003 : Int) * (94295407003 : Int) * (5259310488023053959128025 : Int) = (8891623781861421442009 : Int) * 2293318662555 * 2293318662555 := rfl
  have hBridge8 : (q11EdgeS004G003082P05LogY * q11EdgeS004G003082P05LogY) = N3.frac (8891623781861421442009) (5259310488023053959128025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G003082P05LogY ^ 2) = (q11EdgeS004G003082P05LogY * q11EdgeS004G003082P05LogY) := pow_two q11EdgeS004G003082P05LogY
  have hBridge10 : (q11EdgeS004G003082P05LogY ^ 2) = N3.frac (8891623781861421442009) (5259310488023053959128025) := hBridge9.trans hBridge8
  have hInt11 : (27660346809429294002064421919483876647218340400625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5259310488023053959128025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (145474352077186503744304487510398368460518473904589136646404180354165015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (79060973478163606720203120532810864949956081 : Int) * (8891623781861421442009 : Int) * (145474352077186503744304487510398368460518473904589136646404180354165015625 : Int) = (702980431995554627502284478054092212646964436408415983916238406729 : Int) * 27660346809429294002064421919483876647218340400625 * 5259310488023053959128025 := rfl
  have hBridge15 : (q11EdgeS004G003082P05LogP2 * (q11EdgeS004G003082P05LogY ^ 2)) = N3.frac (702980431995554627502284478054092212646964436408415983916238406729) (145474352077186503744304487510398368460518473904589136646404180354165015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (145474352077186503744304487510398368460518473904589136646404180354165015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (145474352077186503744304487510398368460518473904589136646404180354165015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (702980431995554627502284478054092212646964436408415983916238406729 : Int) * 145474352077186503744304487510398368460518473904589136646404180354165015625 = (702980431995554627502284478054092212646964436408415983916238406729 : Int) * 145474352077186503744304487510398368460518473904589136646404180354165015625 := rfl
  have hBridge19 : (q11EdgeS004G003082P05LogP2 * (q11EdgeS004G003082P05LogY ^ 2)) = q11EdgeS004G003082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G003082P05LogY ^ 2) 2 q11EdgeS004G003082P05LogP2 q11EdgeS004G003082P05LogP3 q11EdgeS004G003082P05LogP2_exact hBridge19
theorem q11EdgeS004G003082P05LogP4_exact : (q11EdgeS004G003082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G003082P05LogP4 := by
  have hBridge1 : q11EdgeS004G003082P05LogP4 = N3.frac (6250637527314889229617629725593689667365751968352139362777616607065777461744523828878561) (765094785617905324441435237846259492582938541797834394833595498713430244849715795939295085500390625) := rfl
  have hBridge2 : q11EdgeS004G003082P05LogP3 = N3.frac (702980431995554627502284478054092212646964436408415983916238406729) (145474352077186503744304487510398368460518473904589136646404180354165015625) := rfl
  have hBridge3 : q11EdgeS004G003082P05LogY = N3.frac (94295407003) (2293318662555) := rfl
  have hInt4 : (2293318662555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2293318662555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5259310488023053959128025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (94295407003 : Int) * (94295407003 : Int) * (5259310488023053959128025 : Int) = (8891623781861421442009 : Int) * 2293318662555 * 2293318662555 := rfl
  have hBridge8 : (q11EdgeS004G003082P05LogY * q11EdgeS004G003082P05LogY) = N3.frac (8891623781861421442009) (5259310488023053959128025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G003082P05LogY ^ 2) = (q11EdgeS004G003082P05LogY * q11EdgeS004G003082P05LogY) := pow_two q11EdgeS004G003082P05LogY
  have hBridge10 : (q11EdgeS004G003082P05LogY ^ 2) = N3.frac (8891623781861421442009) (5259310488023053959128025) := hBridge9.trans hBridge8
  have hInt11 : (145474352077186503744304487510398368460518473904589136646404180354165015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5259310488023053959128025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (765094785617905324441435237846259492582938541797834394833595498713430244849715795939295085500390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (702980431995554627502284478054092212646964436408415983916238406729 : Int) * (8891623781861421442009 : Int) * (765094785617905324441435237846259492582938541797834394833595498713430244849715795939295085500390625 : Int) = (6250637527314889229617629725593689667365751968352139362777616607065777461744523828878561 : Int) * 145474352077186503744304487510398368460518473904589136646404180354165015625 * 5259310488023053959128025 := rfl
  have hBridge15 : (q11EdgeS004G003082P05LogP3 * (q11EdgeS004G003082P05LogY ^ 2)) = N3.frac (6250637527314889229617629725593689667365751968352139362777616607065777461744523828878561) (765094785617905324441435237846259492582938541797834394833595498713430244849715795939295085500390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (765094785617905324441435237846259492582938541797834394833595498713430244849715795939295085500390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (765094785617905324441435237846259492582938541797834394833595498713430244849715795939295085500390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6250637527314889229617629725593689667365751968352139362777616607065777461744523828878561 : Int) * 765094785617905324441435237846259492582938541797834394833595498713430244849715795939295085500390625 = (6250637527314889229617629725593689667365751968352139362777616607065777461744523828878561 : Int) * 765094785617905324441435237846259492582938541797834394833595498713430244849715795939295085500390625 := rfl
  have hBridge19 : (q11EdgeS004G003082P05LogP3 * (q11EdgeS004G003082P05LogY ^ 2)) = q11EdgeS004G003082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G003082P05LogY ^ 2) 3 q11EdgeS004G003082P05LogP3 q11EdgeS004G003082P05LogP4 q11EdgeS004G003082P05LogP3_exact hBridge19
theorem q11EdgeS004G003082P05LogP5_exact : (q11EdgeS004G003082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G003082P05LogP5 := by
  have hBridge1 : q11EdgeS004G003082P05LogP5 = N3.frac (55578317289668539341704048010934677099792838953640491349298172059270624387348173782788447098090772973964869049) (4023871030331999497342583327121893955947084543707412049215519588374085464043013306739714670717182882324530753273921884765625) := rfl
  have hBridge2 : q11EdgeS004G003082P05LogP4 = N3.frac (6250637527314889229617629725593689667365751968352139362777616607065777461744523828878561) (765094785617905324441435237846259492582938541797834394833595498713430244849715795939295085500390625) := rfl
  have hBridge3 : q11EdgeS004G003082P05LogY = N3.frac (94295407003) (2293318662555) := rfl
  have hInt4 : (2293318662555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2293318662555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5259310488023053959128025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (94295407003 : Int) * (94295407003 : Int) * (5259310488023053959128025 : Int) = (8891623781861421442009 : Int) * 2293318662555 * 2293318662555 := rfl
  have hBridge8 : (q11EdgeS004G003082P05LogY * q11EdgeS004G003082P05LogY) = N3.frac (8891623781861421442009) (5259310488023053959128025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G003082P05LogY ^ 2) = (q11EdgeS004G003082P05LogY * q11EdgeS004G003082P05LogY) := pow_two q11EdgeS004G003082P05LogY
  have hBridge10 : (q11EdgeS004G003082P05LogY ^ 2) = N3.frac (8891623781861421442009) (5259310488023053959128025) := hBridge9.trans hBridge8
  have hInt11 : (765094785617905324441435237846259492582938541797834394833595498713430244849715795939295085500390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5259310488023053959128025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4023871030331999497342583327121893955947084543707412049215519588374085464043013306739714670717182882324530753273921884765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6250637527314889229617629725593689667365751968352139362777616607065777461744523828878561 : Int) * (8891623781861421442009 : Int) * (4023871030331999497342583327121893955947084543707412049215519588374085464043013306739714670717182882324530753273921884765625 : Int) = (55578317289668539341704048010934677099792838953640491349298172059270624387348173782788447098090772973964869049 : Int) * 765094785617905324441435237846259492582938541797834394833595498713430244849715795939295085500390625 * 5259310488023053959128025 := rfl
  have hBridge15 : (q11EdgeS004G003082P05LogP4 * (q11EdgeS004G003082P05LogY ^ 2)) = N3.frac (55578317289668539341704048010934677099792838953640491349298172059270624387348173782788447098090772973964869049) (4023871030331999497342583327121893955947084543707412049215519588374085464043013306739714670717182882324530753273921884765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4023871030331999497342583327121893955947084543707412049215519588374085464043013306739714670717182882324530753273921884765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4023871030331999497342583327121893955947084543707412049215519588374085464043013306739714670717182882324530753273921884765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (55578317289668539341704048010934677099792838953640491349298172059270624387348173782788447098090772973964869049 : Int) * 4023871030331999497342583327121893955947084543707412049215519588374085464043013306739714670717182882324530753273921884765625 = (55578317289668539341704048010934677099792838953640491349298172059270624387348173782788447098090772973964869049 : Int) * 4023871030331999497342583327121893955947084543707412049215519588374085464043013306739714670717182882324530753273921884765625 := rfl
  have hBridge19 : (q11EdgeS004G003082P05LogP4 * (q11EdgeS004G003082P05LogY ^ 2)) = q11EdgeS004G003082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G003082P05LogY ^ 2) 4 q11EdgeS004G003082P05LogP4 q11EdgeS004G003082P05LogP5 q11EdgeS004G003082P05LogP4_exact hBridge19
theorem q11EdgeS004G003082P05LogP6_exact : (q11EdgeS004G003082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G003082P05LogP6 := by
  have hBridge1 : q11EdgeS004G003082P05LogP6 = N3.frac (494181487768656604242329808075363971566966034760899286732561303100324146802668271810485750744966709116201288620649517179296432479441) (21162787112277217236654294382804122497561147675460618960727044227592132546804656705511878348374484999109238815855256600630393144963483292656494140625) := rfl
  have hBridge2 : q11EdgeS004G003082P05LogP5 = N3.frac (55578317289668539341704048010934677099792838953640491349298172059270624387348173782788447098090772973964869049) (4023871030331999497342583327121893955947084543707412049215519588374085464043013306739714670717182882324530753273921884765625) := rfl
  have hBridge3 : q11EdgeS004G003082P05LogY = N3.frac (94295407003) (2293318662555) := rfl
  have hInt4 : (2293318662555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2293318662555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5259310488023053959128025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (94295407003 : Int) * (94295407003 : Int) * (5259310488023053959128025 : Int) = (8891623781861421442009 : Int) * 2293318662555 * 2293318662555 := rfl
  have hBridge8 : (q11EdgeS004G003082P05LogY * q11EdgeS004G003082P05LogY) = N3.frac (8891623781861421442009) (5259310488023053959128025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G003082P05LogY ^ 2) = (q11EdgeS004G003082P05LogY * q11EdgeS004G003082P05LogY) := pow_two q11EdgeS004G003082P05LogY
  have hBridge10 : (q11EdgeS004G003082P05LogY ^ 2) = N3.frac (8891623781861421442009) (5259310488023053959128025) := hBridge9.trans hBridge8
  have hInt11 : (4023871030331999497342583327121893955947084543707412049215519588374085464043013306739714670717182882324530753273921884765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5259310488023053959128025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (21162787112277217236654294382804122497561147675460618960727044227592132546804656705511878348374484999109238815855256600630393144963483292656494140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (55578317289668539341704048010934677099792838953640491349298172059270624387348173782788447098090772973964869049 : Int) * (8891623781861421442009 : Int) * (21162787112277217236654294382804122497561147675460618960727044227592132546804656705511878348374484999109238815855256600630393144963483292656494140625 : Int) = (494181487768656604242329808075363971566966034760899286732561303100324146802668271810485750744966709116201288620649517179296432479441 : Int) * 4023871030331999497342583327121893955947084543707412049215519588374085464043013306739714670717182882324530753273921884765625 * 5259310488023053959128025 := rfl
  have hBridge15 : (q11EdgeS004G003082P05LogP5 * (q11EdgeS004G003082P05LogY ^ 2)) = N3.frac (494181487768656604242329808075363971566966034760899286732561303100324146802668271810485750744966709116201288620649517179296432479441) (21162787112277217236654294382804122497561147675460618960727044227592132546804656705511878348374484999109238815855256600630393144963483292656494140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (21162787112277217236654294382804122497561147675460618960727044227592132546804656705511878348374484999109238815855256600630393144963483292656494140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (21162787112277217236654294382804122497561147675460618960727044227592132546804656705511878348374484999109238815855256600630393144963483292656494140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (494181487768656604242329808075363971566966034760899286732561303100324146802668271810485750744966709116201288620649517179296432479441 : Int) * 21162787112277217236654294382804122497561147675460618960727044227592132546804656705511878348374484999109238815855256600630393144963483292656494140625 = (494181487768656604242329808075363971566966034760899286732561303100324146802668271810485750744966709116201288620649517179296432479441 : Int) * 21162787112277217236654294382804122497561147675460618960727044227592132546804656705511878348374484999109238815855256600630393144963483292656494140625 := rfl
  have hBridge19 : (q11EdgeS004G003082P05LogP5 * (q11EdgeS004G003082P05LogY ^ 2)) = q11EdgeS004G003082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G003082P05LogY ^ 2) 5 q11EdgeS004G003082P05LogP5 q11EdgeS004G003082P05LogP6 q11EdgeS004G003082P05LogP5_exact hBridge19
def q11EdgeS004G003082P05LogPositive : QI := ⟨((426296306111 : Rat) / 549755813888), ((6660879783 : Rat) / 8589934592)⟩
theorem q11EdgeS004G003082P05LogPositive_exact : logPos q11EdgeS004G003082P05LogArgument q11EdgeS004G003082P05LogK = q11EdgeS004G003082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G003082P05LogArgument q11EdgeS004G003082P05LogK q11EdgeS004G003082P05LogDown q11EdgeS004G003082P05LogUp q11EdgeS004G003082P05LogY q11EdgeS004G003082P05LogH0 q11EdgeS004G003082P05LogP6 q11EdgeS004G003082P05LogPositive
    q11EdgeS004G003082P05LogDown_exact q11EdgeS004G003082P05LogUp_exact q11EdgeS004G003082P05LogY_exact q11EdgeS004G003082P05LogH0_exact q11EdgeS004G003082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G003082P05LogDown = N3.frac (1193807034779) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G003082P05LogUp = N3.frac (298451758695) (274877906944) := rfl
  have hBridge6 : q11EdgeS004G003082P05LogY = N3.frac (94295407003) (2293318662555) := rfl
  have hBridge7 : q11EdgeS004G003082P05LogH0 = N3.frac (14762516920724124654421529934485598701460897960799324523795404543154207334472863369203093501168332319252407732494103945890508) (14754193777883998156922805532780277838472643326927177513790238490704980034824382124712287125963003901856612762004380244140625) := rfl
  have hBridge8 : q11EdgeS004G003082P05LogP6 = N3.frac (494181487768656604242329808075363971566966034760899286732561303100324146802668271810485750744966709116201288620649517179296432479441) (21162787112277217236654294382804122497561147675460618960727044227592132546804656705511878348374484999109238815855256600630393144963483292656494140625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1193807034779 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1193807034778 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G003082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2293318662555 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2293318662554 rfl
  have hInt15 : (0 : Int) * 2293318662555 ≤ (94295407003 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 94295407003 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS004G003082P05LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2293318662555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14754193777883998156922805532780277838472643326927177513790238490704980034824382124712287125963003901856612762004380244140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (33836067941774233391170293398814020983207388718464180353806499804318026612541429338549431525888620924616053660742429822544242500341796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (94295407003 : Int) * (14762516920724124654421529934485598701460897960799324523795404543154207334472863369203093501168332319252407732494103945890508 : Int) * (33836067941774233391170293398814020983207388718464180353806499804318026612541429338549431525888620924616053660742429822544242500341796875 : Int) = (1392037541428355619769584888698267454996383663903425045178766829697761257995966403857815557459332152058664719823235879875533741134427524 : Int) * 2293318662555 * 14754193777883998156922805532780277838472643326927177513790238490704980034824382124712287125963003901856612762004380244140625 := rfl
  have hBridge21 : (q11EdgeS004G003082P05LogY * q11EdgeS004G003082P05LogH0) = N3.frac (1392037541428355619769584888698267454996383663903425045178766829697761257995966403857815557459332152058664719823235879875533741134427524) (33836067941774233391170293398814020983207388718464180353806499804318026612541429338549431525888620924616053660742429822544242500341796875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (33836067941774233391170293398814020983207388718464180353806499804318026612541429338549431525888620924616053660742429822544242500341796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (33836067941774233391170293398814020983207388718464180353806499804318026612541429338549431525888620924616053660742429822544242500341796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (1392037541428355619769584888698267454996383663903425045178766829697761257995966403857815557459332152058664719823235879875533741134427524 : Int) * (33836067941774233391170293398814020983207388718464180353806499804318026612541429338549431525888620924616053660742429822544242500341796875 : Int) = (2784075082856711239539169777396534909992767327806850090357533659395522515991932807715631114918664304117329439646471759751067482268855048 : Int) * 1 * 33836067941774233391170293398814020983207388718464180353806499804318026612541429338549431525888620924616053660742429822544242500341796875 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS004G003082P05LogY * q11EdgeS004G003082P05LogH0)) = N3.frac (2784075082856711239539169777396534909992767327806850090357533659395522515991932807715631114918664304117329439646471759751067482268855048) (33836067941774233391170293398814020983207388718464180353806499804318026612541429338549431525888620924616053660742429822544242500341796875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2293318662555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (21162787112277217236654294382804122497561147675460618960727044227592132546804656705511878348374484999109238815855256600630393144963483292656494140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (48533014636263778453561219316869599396647317436418193868587019138439922440278341254730413350560036296444109927521268995824028977091495739029078795613319091796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (94295407003 : Int) * (494181487768656604242329808075363971566966034760899286732561303100324146802668271810485750744966709116201288620649517179296432479441 : Int) * (48533014636263778453561219316869599396647317436418193868587019138439922440278341254730413350560036296444109927521268995824028977091495739029078795613319091796875 : Int) = (46599044522493540803574385693425321796269581917656044032739266088493111163986325816764385549628646289797710931757218692637197625834797524925323 : Int) * 2293318662555 * 21162787112277217236654294382804122497561147675460618960727044227592132546804656705511878348374484999109238815855256600630393144963483292656494140625 := rfl
  have hBridge31 : (q11EdgeS004G003082P05LogY * q11EdgeS004G003082P05LogP6) = N3.frac (46599044522493540803574385693425321796269581917656044032739266088493111163986325816764385549628646289797710931757218692637197625834797524925323) (48533014636263778453561219316869599396647317436418193868587019138439922440278341254730413350560036296444109927521268995824028977091495739029078795613319091796875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2293318662555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2293318662555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5259310488023053959128025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (94295407003 : Int) * (94295407003 : Int) * (5259310488023053959128025 : Int) = (8891623781861421442009 : Int) * 2293318662555 * 2293318662555 := rfl
  have hBridge36 : (q11EdgeS004G003082P05LogY * q11EdgeS004G003082P05LogY) = N3.frac (8891623781861421442009) (5259310488023053959128025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS004G003082P05LogY ^ 2) = (q11EdgeS004G003082P05LogY * q11EdgeS004G003082P05LogY) := pow_two q11EdgeS004G003082P05LogY
  have hBridge38 : (q11EdgeS004G003082P05LogY ^ 2) = N3.frac (8891623781861421442009) (5259310488023053959128025) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5259310488023053959128025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5259310488023053959128025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5259310488023053959128025 - (8891623781861421442009 : Int) * 1) * (5259310488023053959128025 : Int) = (5250418864241192537686016 : Int) * 1 * 5259310488023053959128025 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS004G003082P05LogY ^ 2)) = N3.frac (5250418864241192537686016) (5259310488023053959128025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (48533014636263778453561219316869599396647317436418193868587019138439922440278341254730413350560036296444109927521268995824028977091495739029078795613319091796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5259310488023053959128025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (48450962567246753377726957940601403624335078398180984056061289589268112552608707566522108104836939130263754884227749915745401977897331220190751568691200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5250418864241192537686016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (46599044522493540803574385693425321796269581917656044032739266088493111163986325816764385549628646289797710931757218692637197625834797524925323 : Int) * 5259310488023053959128025 * (48450962567246753377726957940601403624335078398180984056061289589268112552608707566522108104836939130263754884227749915745401977897331220190751568691200000000000 : Int) = (46599044522493540803574385693425321796269581917656044032739266088493111163986325816764385549628646289797710931757218692637197625834797524925323 : Int) * 48533014636263778453561219316869599396647317436418193868587019138439922440278341254730413350560036296444109927521268995824028977091495739029078795613319091796875 * (5250418864241192537686016 : Int) := rfl
  have hBridge49 : ((q11EdgeS004G003082P05LogY * q11EdgeS004G003082P05LogP6) / ((1 : Rat) - (q11EdgeS004G003082P05LogY ^ 2))) = N3.frac (46599044522493540803574385693425321796269581917656044032739266088493111163986325816764385549628646289797710931757218692637197625834797524925323) (48450962567246753377726957940601403624335078398180984056061289589268112552608707566522108104836939130263754884227749915745401977897331220190751568691200000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (48450962567246753377726957940601403624335078398180984056061289589268112552608707566522108104836939130263754884227749915745401977897331220190751568691200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (24225481283623376688863478970300701812167539199090492028030644794634056276304353783261054052418469565131877442113874957872700988948665610095375784345600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (46599044522493540803574385693425321796269581917656044032739266088493111163986325816764385549628646289797710931757218692637197625834797524925323 : Int) * (24225481283623376688863478970300701812167539199090492028030644794634056276304353783261054052418469565131877442113874957872700988948665610095375784345600000000000 : Int) = (46599044522493540803574385693425321796269581917656044032739266088493111163986325816764385549628646289797710931757218692637197625834797524925323 : Int) * 1 * 48450962567246753377726957940601403624335078398180984056061289589268112552608707566522108104836939130263754884227749915745401977897331220190751568691200000000000 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS004G003082P05LogY * q11EdgeS004G003082P05LogP6) / ((1 : Rat) - (q11EdgeS004G003082P05LogY ^ 2)))) = N3.frac (46599044522493540803574385693425321796269581917656044032739266088493111163986325816764385549628646289797710931757218692637197625834797524925323) (24225481283623376688863478970300701812167539199090492028030644794634056276304353783261054052418469565131877442113874957872700988948665610095375784345600000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS004G003082P05LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS004G003082P05LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS004G003082P05LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS004G003082P05LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((298451758695 : Int) * 1099511627776 - (1193807034779 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS004G003082P05LogUp - q11EdgeS004G003082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1193807034779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1193807034779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1193807034779 : Int) = (1 : Int) * 1099511627776 * (1193807034779 : Int) := rfl
  have hBridge76 : ((q11EdgeS004G003082P05LogUp - q11EdgeS004G003082P05LogDown) / q11EdgeS004G003082P05LogDown) = N3.frac (1) (1193807034779) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (33836067941774233391170293398814020983207388718464180353806499804318026612541429338549431525888620924616053660742429822544242500341796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (24225481283623376688863478970300701812167539199090492028030644794634056276304353783261054052418469565131877442113874957872700988948665610095375784345600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (266480294119857143577498268673307719933842931189995412308337092740974619039347891615871594576603165216450651863252624536599710878435321711049133627801600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((2784075082856711239539169777396534909992767327806850090357533659395522515991932807715631114918664304117329439646471759751067482268855048 : Int) * 24225481283623376688863478970300701812167539199090492028030644794634056276304353783261054052418469565131877442113874957872700988948665610095375784345600000000000 - (46599044522493540803574385693425321796269581917656044032739266088493111163986325816764385549628646289797710931757218692637197625834797524925323 : Int) * 33836067941774233391170293398814020983207388718464180353806499804318026612541429338549431525888620924616053660742429822544242500341796875) * (266480294119857143577498268673307719933842931189995412308337092740974619039347891615871594576603165216450651863252624536599710878435321711049133627801600000000000 : Int) = (21926340501742106240540352916856067740954156800482421679671612386128454300458072214186622905937658377895174373558629006585312899785260114408088286360018686734599 : Int) * 33836067941774233391170293398814020983207388718464180353806499804318026612541429338549431525888620924616053660742429822544242500341796875 * 24225481283623376688863478970300701812167539199090492028030644794634056276304353783261054052418469565131877442113874957872700988948665610095375784345600000000000 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS004G003082P05LogY * q11EdgeS004G003082P05LogH0)) - ((2 : Rat) * ((q11EdgeS004G003082P05LogY * q11EdgeS004G003082P05LogP6) / ((1 : Rat) - (q11EdgeS004G003082P05LogY ^ 2))))) = N3.frac (21926340501742106240540352916856067740954156800482421679671612386128454300458072214186622905937658377895174373558629006585312899785260114408088286360018686734599) (266480294119857143577498268673307719933842931189995412308337092740974619039347891615871594576603165216450651863252624536599710878435321711049133627801600000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS004G003082P05LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (266480294119857143577498268673307719933842931189995412308337092740974619039347891615871594576603165216450651863252624536599710878435321711049133627801600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (2602346622264229917749006530012770702478934874902298948323604421298580264056131754061246040787140285316900897102076411490231551547219938584464195584000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((21926340501742106240540352916856067740954156800482421679671612386128454300458072214186622905937658377895174373558629006585312899785260114408088286360018686734599 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 266480294119857143577498268673307719933842931189995412308337092740974619039347891615871594576603165216450651863252624536599710878435321711049133627801600000000000) * (2602346622264229917749006530012770702478934874902298948323604421298580264056131754061246040787140285316900897102076411490231551547219938584464195584000000000000000000000 : Int) = (2017933643024473223228661750458805834535002543407932078214775194030622905690816699402392738257512074805559294703915657888755348654020288278445089748332151593083453373903 : Int) * 266480294119857143577498268673307719933842931189995412308337092740974619039347891615871594576603165216450651863252624536599710878435321711049133627801600000000000 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS004G003082P05LogY * q11EdgeS004G003082P05LogH0)) - ((2 : Rat) * ((q11EdgeS004G003082P05LogY * q11EdgeS004G003082P05LogP6) / ((1 : Rat) - (q11EdgeS004G003082P05LogY ^ 2))))) + ((q11EdgeS004G003082P05LogK : Rat) * L2.lo)) = N3.frac (2017933643024473223228661750458805834535002543407932078214775194030622905690816699402392738257512074805559294703915657888755348654020288278445089748332151593083453373903) (2602346622264229917749006530012770702478934874902298948323604421298580264056131754061246040787140285316900897102076411490231551547219938584464195584000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (33836067941774233391170293398814020983207388718464180353806499804318026612541429338549431525888620924616053660742429822544242500341796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (24225481283623376688863478970300701812167539199090492028030644794634056276304353783261054052418469565131877442113874957872700988948665610095375784345600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (53296058823971428715499653734661543986768586237999082461667418548194923807869578323174318915320633043290130372650524907319942175687064342209826725560320000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((2784075082856711239539169777396534909992767327806850090357533659395522515991932807715631114918664304117329439646471759751067482268855048 : Int) * 24225481283623376688863478970300701812167539199090492028030644794634056276304353783261054052418469565131877442113874957872700988948665610095375784345600000000000 + (46599044522493540803574385693425321796269581917656044032739266088493111163986325816764385549628646289797710931757218692637197625834797524925323 : Int) * 33836067941774233391170293398814020983207388718464180353806499804318026612541429338549431525888620924616053660742429822544242500341796875) * (53296058823971428715499653734661543986768586237999082461667418548194923807869578323174318915320633043290130372650524907319942175687064342209826725560320000000000 : Int) = (4385268100348421453143866482342793083918128411167900239520482914912284604144385232207013702727365269342331293077769476426990679688814270485287210945112847018341 : Int) * 33836067941774233391170293398814020983207388718464180353806499804318026612541429338549431525888620924616053660742429822544242500341796875 * 24225481283623376688863478970300701812167539199090492028030644794634056276304353783261054052418469565131877442113874957872700988948665610095375784345600000000000 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS004G003082P05LogY * q11EdgeS004G003082P05LogH0)) + ((2 : Rat) * ((q11EdgeS004G003082P05LogY * q11EdgeS004G003082P05LogP6) / ((1 : Rat) - (q11EdgeS004G003082P05LogY ^ 2))))) = N3.frac (4385268100348421453143866482342793083918128411167900239520482914912284604144385232207013702727365269342331293077769476426990679688814270485287210945112847018341) (53296058823971428715499653734661543986768586237999082461667418548194923807869578323174318915320633043290130372650524907319942175687064342209826725560320000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (53296058823971428715499653734661543986768586237999082461667418548194923807869578323174318915320633043290130372650524907319942175687064342209826725560320000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1193807034779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (53296058823971428715499653734661543986768586237999082461667418548194923807869578323174318915320633043290130372650524907319942175687064342209826725560320000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((4385268100348421453143866482342793083918128411167900239520482914912284604144385232207013702727365269342331293077769476426990679688814270485287210945112847018341 : Int) * 1193807034779 + (1 : Int) * 53296058823971428715499653734661543986768586237999082461667418548194923807869578323174318915320633043290130372650524907319942175687064342209826725560320000000000) * (53296058823971428715499653734661543986768586237999082461667418548194923807869578323174318915320633043290130372650524907319942175687064342209826725560320000000000 : Int) = (4385268100393065233312105903157297302126783025278866050637957630345360713181474918904216319801284671474734391971009970045003806908240350757280438127192847018341 : Int) * 53296058823971428715499653734661543986768586237999082461667418548194923807869578323174318915320633043290130372650524907319942175687064342209826725560320000000000 * 1193807034779 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS004G003082P05LogY * q11EdgeS004G003082P05LogH0)) + ((2 : Rat) * ((q11EdgeS004G003082P05LogY * q11EdgeS004G003082P05LogP6) / ((1 : Rat) - (q11EdgeS004G003082P05LogY ^ 2))))) + ((q11EdgeS004G003082P05LogUp - q11EdgeS004G003082P05LogDown) / q11EdgeS004G003082P05LogDown)) = N3.frac (4385268100393065233312105903157297302126783025278866050637957630345360713181474918904216319801284671474734391971009970045003806908240350757280438127192847018341) (53296058823971428715499653734661543986768586237999082461667418548194923807869578323174318915320633043290130372650524907319942175687064342209826725560320000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS004G003082P05LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (53296058823971428715499653734661543986768586237999082461667418548194923807869578323174318915320633043290130372650524907319942175687064342209826725560320000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (2602346622264229917749006530012770702478934874902298948323604421298580264056131754061246040787140285316900897102076411490231551547219938584464195584000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((4385268100393065233312105903157297302126783025278866050637957630345360713181474918904216319801284671474734391971009970045003806908240350757280438127192847018341 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 53296058823971428715499653734661543986768586237999082461667418548194923807869578323174318915320633043290130372650524907319942175687064342209826725560320000000000) * (2602346622264229917749006530012770702478934874902298948323604421298580264056131754061246040787140285316900897102076411490231551547219938584464195584000000000000000000000 : Int) = (2017933643026653105321304884179999935250405439839428331080517564116446584184543647381645016696067864562340243735878782975241254773348357261989168021324152277342780850737 : Int) * 53296058823971428715499653734661543986768586237999082461667418548194923807869578323174318915320633043290130372650524907319942175687064342209826725560320000000000 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS004G003082P05LogY * q11EdgeS004G003082P05LogH0)) + ((2 : Rat) * ((q11EdgeS004G003082P05LogY * q11EdgeS004G003082P05LogP6) / ((1 : Rat) - (q11EdgeS004G003082P05LogY ^ 2))))) + ((q11EdgeS004G003082P05LogUp - q11EdgeS004G003082P05LogDown) / q11EdgeS004G003082P05LogDown)) + ((q11EdgeS004G003082P05LogK : Rat) * L2.hi)) = N3.frac (2017933643026653105321304884179999935250405439839428331080517564116446584184543647381645016696067864562340243735878782975241254773348357261989168021324152277342780850737) (2602346622264229917749006530012770702478934874902298948323604421298580264056131754061246040787140285316900897102076411490231551547219938584464195584000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (2602346622264229917749006530012770702478934874902298948323604421298580264056131754061246040787140285316900897102076411490231551547219938584464195584000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (852592612222 : Int) * 2602346622264229917749006530012770702478934874902298948323604421298580264056131754061246040787140285316900897102076411490231551547219938584464195584000000000000000000000 ≤ (2017933643024473223228661750458805834535002543407932078214775194030622905690816699402392738257512074805559294703915657888755348654020288278445089748332151593083453373903 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2434171592241615936147101716281706629587650323588740384971268675788897503087906779795918305928651868234243513575034555919964591871195864230617351579579402151486688329728 rfl
  have hInt114 : (2017933643024473223228661750458805834535002543407932078214775194030622905690816699402392738257512074805559294703915657888755348654020288278445089748332151593083453373903 : Int) * 1099511627776 < ((852592612222 : Int)+1) * 2602346622264229917749006530012770702478934874902298948323604421298580264056131754061246040787140285316900897102076411490231551547219938584464195584000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 168175030022613981601904813731064072891284551313558563352335745509682760968224974265327734858488417082657383527041855570266959676024074353846844004420597848513311670271 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS004G003082P05LogY * q11EdgeS004G003082P05LogH0)) - ((2 : Rat) * ((q11EdgeS004G003082P05LogY * q11EdgeS004G003082P05LogP6) / ((1 : Rat) - (q11EdgeS004G003082P05LogY ^ 2))))) + ((q11EdgeS004G003082P05LogK : Rat) * L2.lo))) = N3.frac (852592612222) 1099511627776 := root129_rdn_cert (852592612222 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (2602346622264229917749006530012770702478934874902298948323604421298580264056131754061246040787140285316900897102076411490231551547219938584464195584000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((852592612224 : Int)-1) * 2602346622264229917749006530012770702478934874902298948323604421298580264056131754061246040787140285316900897102076411490231551547219938584464195584000000000000000000000 < (2017933643026653105321304884179999935250405439839428331080517564116446584184543647381645016696067864562340243735878782975241254773348357261989168021324152277342780850737 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2228630678019191210457857014310060698168302112343339556363865816852117616575921567067936259208959986917209733122977561374457463787343185029142726172458377116280959270911 rfl
  have hInt118 : (2017933643026653105321304884179999935250405439839428331080517564116446584184543647381645016696067864562340243735878782975241254773348357261989168021324152277342780850737 : Int) * 1099511627776 ≤ (852592612224 : Int) * 2602346622264229917749006530012770702478934874902298948323604421298580264056131754061246040787140285316900897102076411490231551547219938584464195584000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 373715944245038707291149515702710004310632762558959391959738604446462647480210186993309781578180298399691163979098850115774087759876753555321469411541622883719040729088 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS004G003082P05LogY * q11EdgeS004G003082P05LogH0)) + ((2 : Rat) * ((q11EdgeS004G003082P05LogY * q11EdgeS004G003082P05LogP6) / ((1 : Rat) - (q11EdgeS004G003082P05LogY ^ 2))))) + ((q11EdgeS004G003082P05LogUp - q11EdgeS004G003082P05LogDown) / q11EdgeS004G003082P05LogDown)) + ((q11EdgeS004G003082P05LogK : Rat) * L2.hi))) = N3.frac (852592612224) 1099511627776 := root129_rup_cert (852592612224 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS004G003082P05LogPositive.lo = N3.frac (426296306111) (549755813888) := rfl
  have hBridge121 : q11EdgeS004G003082P05LogPositive.hi = N3.frac (6660879783) (8589934592) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (852592612222 : Int) * 549755813888 = (426296306111 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS004G003082P05LogY * q11EdgeS004G003082P05LogH0)) - ((2 : Rat) * ((q11EdgeS004G003082P05LogY * q11EdgeS004G003082P05LogP6) / ((1 : Rat) - (q11EdgeS004G003082P05LogY ^ 2))))) + ((q11EdgeS004G003082P05LogK : Rat) * L2.lo))) = q11EdgeS004G003082P05LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (852592612224 : Int) * 8589934592 = (6660879783 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS004G003082P05LogY * q11EdgeS004G003082P05LogH0)) + ((2 : Rat) * ((q11EdgeS004G003082P05LogY * q11EdgeS004G003082P05LogP6) / ((1 : Rat) - (q11EdgeS004G003082P05LogY ^ 2))))) + ((q11EdgeS004G003082P05LogUp - q11EdgeS004G003082P05LogDown) / q11EdgeS004G003082P05LogDown)) + ((q11EdgeS004G003082P05LogK : Rat) * L2.hi))) = q11EdgeS004G003082P05LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS004G003082P05LogValue : QI := ⟨((426296306111 : Rat) / 549755813888), ((6660879783 : Rat) / 8589934592)⟩
theorem q11EdgeS004G003082P05LogValue_exact : logI q11EdgeS004G003082P05LogArgument = q11EdgeS004G003082P05LogValue := by
  refine q11LogI082_exact q11EdgeS004G003082P05LogArgument q11EdgeS004G003082P05LogK q11EdgeS004G003082P05LogPositive q11EdgeS004G003082P05LogValue q11EdgeS004G003082P05LogK_exact q11EdgeS004G003082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G003082P05LogArgument = N3.frac (25083818765619119375341404280129700976889) (11551259792546497113127612072885506250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (11551259792546497113127612072885506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11551259792546497113127612072885506249999 rfl
  have hInt7 : (0 : Int) * 11551259792546497113127612072885506250000 < (25083818765619119375341404280129700976889 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25083818765619119375341404280129700976888 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G003082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G003082P05LogPositive.lo = N3.frac (426296306111) (549755813888) := rfl
  have hBridge10 : q11EdgeS004G003082P05LogPositive.hi = N3.frac (6660879783) (8589934592) := rfl
  have hBridge11 : q11EdgeS004G003082P05LogValue.lo = N3.frac (426296306111) (549755813888) := rfl
  have hBridge12 : q11EdgeS004G003082P05LogValue.hi = N3.frac (6660879783) (8589934592) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (426296306111 : Int) * 549755813888 = (426296306111 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS004G003082P05LogPositive.lo = q11EdgeS004G003082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6660879783 : Int) * 8589934592 = (6660879783 : Int) * 8589934592 := rfl
  have hBridge20 : q11EdgeS004G003082P05LogPositive.hi = q11EdgeS004G003082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G003082P05AtanMagnitude : Rat := ((145474797735315204917 : Rat) / 62617106205000000000)
def q11EdgeS004G003082P05AtanReduced : Rat := ((62617106205000000000 : Rat) / 145474797735315204917)
def q11EdgeS004G003082P05AtanRatio : Rat := ((-20240585325315204917 : Rat) / 353566701675630409834)
def q11EdgeS004G003082P05AtanDown : Rat := ((-62943593989 : Rat) / 1099511627776)
def q11EdgeS004G003082P05AtanUp : Rat := ((-15735898497 : Rat) / 274877906944)
def q11EdgeS004G003082P05AtanIndex : Nat := 2
theorem q11EdgeS004G003082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G003082P05AtanArgument = q11EdgeS004G003082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS004G003082P05AtanArgument = N3.frac (145474797735315204917) (62617106205000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (62617106205000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62617106204999999999 rfl
  have hInt5 : (0 : Int) * 62617106205000000000 ≤ (145474797735315204917 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 145474797735315204917 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G003082P05AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G003082P05AtanMagnitude = N3.frac (145474797735315204917) (62617106205000000000) := rfl
  have hInt8 : (62617106205000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (62617106205000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (145474797735315204917 : Int) * 62617106205000000000 = (145474797735315204917 : Int) * 62617106205000000000 := rfl
  have hBridge11 : q11EdgeS004G003082P05AtanArgument = q11EdgeS004G003082P05AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G003082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS004G003082P05AtanMagnitude = q11EdgeS004G003082P05AtanReduced := by
  have hBridge1 : q11EdgeS004G003082P05AtanMagnitude = N3.frac (145474797735315204917) (62617106205000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (62617106205000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62617106204999999999 rfl
  have hInt5 : (1 : Int) * 62617106205000000000 < (145474797735315204917 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 82857691530315204916 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G003082P05AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (62617106205000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (145474797735315204917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (145474797735315204917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 62617106205000000000 * (145474797735315204917 : Int) = (62617106205000000000 : Int) * 1 * (145474797735315204917 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G003082P05AtanMagnitude) = N3.frac (62617106205000000000) (145474797735315204917) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G003082P05AtanReduced = N3.frac (62617106205000000000) (145474797735315204917) := rfl
  have hInt14 : (145474797735315204917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (145474797735315204917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (62617106205000000000 : Int) * 145474797735315204917 = (62617106205000000000 : Int) * 145474797735315204917 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G003082P05AtanMagnitude) = q11EdgeS004G003082P05AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G003082P05AtanIndex_exact : atIdx q11EdgeS004G003082P05AtanReduced = q11EdgeS004G003082P05AtanIndex := by
  have hBridge1 : q11EdgeS004G003082P05AtanReduced = N3.frac (62617106205000000000) (145474797735315204917) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (145474797735315204917 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 145474797735315204916 rfl
  have hInt12 : (1 : Int) * 145474797735315204917 ≤ (62617106205000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 355462051904684795083 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G003082P05AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (145474797735315204917 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 145474797735315204916 rfl
  have hInt24 : (3 : Int) * 145474797735315204917 ≤ (62617106205000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 64512456434054385249 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G003082P05AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (145474797735315204917 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 145474797735315204916 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (62617106205000000000 : Int) * 8 < (5 : Int) * 145474797735315204917 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 226437139036576024584 rfl
  have hBridge37 : q11EdgeS004G003082P05AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS004G003082P05AtanIndex]
theorem q11EdgeS004G003082P05AtanRatio_exact : (q11EdgeS004G003082P05AtanReduced - (q11EdgeS004G003082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS004G003082P05AtanReduced * ((q11EdgeS004G003082P05AtanIndex : Rat) / 4)) = q11EdgeS004G003082P05AtanRatio := by
  have hBridge1 : q11EdgeS004G003082P05AtanReduced = N3.frac (62617106205000000000) (145474797735315204917) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS004G003082P05AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS004G003082P05AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G003082P05AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G003082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (145474797735315204917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (290949595470630409834 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((62617106205000000000 : Int) * 2 - (1 : Int) * 145474797735315204917) * (290949595470630409834 : Int) = (-20240585325315204917 : Int) * 145474797735315204917 * 2 := rfl
  have hBridge16 : (q11EdgeS004G003082P05AtanReduced - ((q11EdgeS004G003082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (-20240585325315204917) (290949595470630409834) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (145474797735315204917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (145474797735315204917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (62617106205000000000 : Int) * (1 : Int) * (145474797735315204917 : Int) = (31308553102500000000 : Int) * 145474797735315204917 * 2 := rfl
  have hBridge22 : (q11EdgeS004G003082P05AtanReduced * ((q11EdgeS004G003082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (31308553102500000000) (145474797735315204917) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (145474797735315204917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (145474797735315204917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 145474797735315204917 + (31308553102500000000 : Int) * 1) * (145474797735315204917 : Int) = (176783350837815204917 : Int) * 1 * 145474797735315204917 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G003082P05AtanReduced * ((q11EdgeS004G003082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (176783350837815204917) (145474797735315204917) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (290949595470630409834 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (145474797735315204917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (353566701675630409834 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (176783350837815204917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-20240585325315204917 : Int) * 145474797735315204917 * (353566701675630409834 : Int) = (-20240585325315204917 : Int) * 290949595470630409834 * (176783350837815204917 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G003082P05AtanReduced - ((q11EdgeS004G003082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G003082P05AtanReduced * ((q11EdgeS004G003082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-20240585325315204917) (353566701675630409834) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G003082P05AtanRatio = N3.frac (-20240585325315204917) (353566701675630409834) := rfl
  have hInt35 : (353566701675630409834 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (353566701675630409834 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-20240585325315204917 : Int) * 353566701675630409834 = (-20240585325315204917 : Int) * 353566701675630409834 := rfl
  have hBridge38 : ((q11EdgeS004G003082P05AtanReduced - ((q11EdgeS004G003082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G003082P05AtanReduced * ((q11EdgeS004G003082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G003082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G003082P05AtanDown_exact : rdn q11EdgeS004G003082P05AtanRatio = q11EdgeS004G003082P05AtanDown := by
  have hBridge1 : q11EdgeS004G003082P05AtanRatio = N3.frac (-20240585325315204917) (353566701675630409834) := rfl
  have hInt2 : 0 < (353566701675630409834 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-62943593989 : Int) * 353566701675630409834 ≤ (-20240585325315204917 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 124427033639299913234 rfl
  have hInt4 : (-20240585325315204917 : Int) * 1099511627776 < ((-62943593989 : Int)+1) * 353566701675630409834 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 229139668036330496599 rfl
  have hBridge5 : (rdn q11EdgeS004G003082P05AtanRatio) = N3.frac (-62943593989) 1099511627776 := root129_rdn_cert (-62943593989 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G003082P05AtanDown = N3.frac (-62943593989) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-62943593989 : Int) * 1099511627776 = (-62943593989 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G003082P05AtanRatio) = q11EdgeS004G003082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G003082P05AtanUp_exact : rup q11EdgeS004G003082P05AtanRatio = q11EdgeS004G003082P05AtanUp := by
  have hBridge1 : q11EdgeS004G003082P05AtanRatio = N3.frac (-20240585325315204917) (353566701675630409834) := rfl
  have hInt2 : 0 < (353566701675630409834 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-62943593988 : Int)-1) * 353566701675630409834 < (-20240585325315204917 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 124427033639299913233 rfl
  have hInt4 : (-20240585325315204917 : Int) * 1099511627776 ≤ (-62943593988 : Int) * 353566701675630409834 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 229139668036330496600 rfl
  have hBridge5 : (rup q11EdgeS004G003082P05AtanRatio) = N3.frac (-62943593988) 1099511627776 := root129_rup_cert (-62943593988 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G003082P05AtanUp = N3.frac (-15735898497) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-62943593988 : Int) * 274877906944 = (-15735898497 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G003082P05AtanRatio) = q11EdgeS004G003082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G003082P05AtanH0 : Rat := ((8937740746910048835662378530014509040731744303292064766938772327059922946449147324537418664513487131096394413655927155766173 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS004G003082P05AtanH1 : Rat := ((2462225308633883849090707273356567874374000560418695335460036275299516782758088073769972750717246427 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS004G003082P05AtanH2 : Rat := ((1221566094905515229128583679091332014741431981607996814962008251226897459693 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS004G003082P05AtanH3 : Rat := ((144320848826153418940684044258063158563376836043215 : Rat) / (693 * 2 ^ 160))
def q11EdgeS004G003082P05AtanH4 : Rat := ((13262526951542652229378847 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G003082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G003082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G003082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G003082P05AtanP1 : Rat := ((3961896024252076932121 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G003082P05AtanP2 : Rat := ((15696620106984413766288158353515535241558641 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G003082P05AtanP3 : Rat := ((62188376796056759371865353646045183547168294039548744885598007561 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G003082P05AtanP4 : Rat := ((246383882782987389070052853266265249368062072207269599174811778872245472326447041766881 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G003082P05AtanP5 : Rat := ((976147325637707484894778989473682435207376354867316449987866967056252447157882848681251143681715313742884601 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G003082P05AtanP6 : Rat := ((3867394208528330772024537009462395128843596416556113880721113921746123787463303249758900323715134481929056428163937764013013168721 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G003082P05AtanH6_exact : hsum (-q11EdgeS004G003082P05AtanDown ^ 2) 6 0 = q11EdgeS004G003082P05AtanH6 := by
  have hBridge1 : q11EdgeS004G003082P05AtanDown = N3.frac (-62943593989) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-62943593989 : Int) * (-62943593989 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3961896024252076932121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G003082P05AtanDown * q11EdgeS004G003082P05AtanDown) = N3.frac (3961896024252076932121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082P05AtanDown ^ 2) = (q11EdgeS004G003082P05AtanDown * q11EdgeS004G003082P05AtanDown) := pow_two q11EdgeS004G003082P05AtanDown
  have hBridge8 : (q11EdgeS004G003082P05AtanDown ^ 2) = N3.frac (3961896024252076932121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G003082P05AtanDown ^ 2)) = N3.frac (-3961896024252076932121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3961896024252076932121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G003082P05AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G003082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G003082P05AtanH5_exact : hsum (-q11EdgeS004G003082P05AtanDown ^ 2) 5 1 = q11EdgeS004G003082P05AtanH5 := by
  have hBridge1 : q11EdgeS004G003082P05AtanDown = N3.frac (-62943593989) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-62943593989 : Int) * (-62943593989 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3961896024252076932121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G003082P05AtanDown * q11EdgeS004G003082P05AtanDown) = N3.frac (3961896024252076932121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082P05AtanDown ^ 2) = (q11EdgeS004G003082P05AtanDown * q11EdgeS004G003082P05AtanDown) := pow_two q11EdgeS004G003082P05AtanDown
  have hBridge8 : (q11EdgeS004G003082P05AtanDown ^ 2) = N3.frac (3961896024252076932121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G003082P05AtanDown ^ 2)) = N3.frac (-3961896024252076932121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3961896024252076932121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G003082P05AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G003082P05AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-3961896024252076932121 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G003082P05AtanDown ^ 2)) * q11EdgeS004G003082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G003082P05AtanDown ^ 2)) * q11EdgeS004G003082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G003082P05AtanDown ^ 2)) * q11EdgeS004G003082P05AtanH6)) = q11EdgeS004G003082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G003082P05AtanDown ^ 2) 5 0 q11EdgeS004G003082P05AtanH6 q11EdgeS004G003082P05AtanH5 q11EdgeS004G003082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_58cf9ac944cb6c4a : q11EdgeS004G003082P05AtanH4 = N3.frac (13262526951542652229378847) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G003082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G003082P05AtanH4_exact : hsum (-q11EdgeS004G003082P05AtanDown ^ 2) 4 2 = q11EdgeS004G003082P05AtanH4 := by
  have hBridge1 : q11EdgeS004G003082P05AtanDown = N3.frac (-62943593989) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-62943593989 : Int) * (-62943593989 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3961896024252076932121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G003082P05AtanDown * q11EdgeS004G003082P05AtanDown) = N3.frac (3961896024252076932121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082P05AtanDown ^ 2) = (q11EdgeS004G003082P05AtanDown * q11EdgeS004G003082P05AtanDown) := pow_two q11EdgeS004G003082P05AtanDown
  have hBridge8 : (q11EdgeS004G003082P05AtanDown ^ 2) = N3.frac (3961896024252076932121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G003082P05AtanDown ^ 2)) = N3.frac (-3961896024252076932121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3961896024252076932121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G003082P05AtanH4 = N3.frac (13262526951542652229378847) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_58cf9ac944cb6c4a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G003082P05AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3961896024252076932121 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-3961896024252076932121 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G003082P05AtanDown ^ 2)) * q11EdgeS004G003082P05AtanH5) = N3.frac (-3961896024252076932121) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-3961896024252076932121 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13262526951542652229378847 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G003082P05AtanDown ^ 2)) * q11EdgeS004G003082P05AtanH5)) = N3.frac (13262526951542652229378847) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13262526951542652229378847 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13262526951542652229378847 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G003082P05AtanDown ^ 2)) * q11EdgeS004G003082P05AtanH5)) = q11EdgeS004G003082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G003082P05AtanDown ^ 2) 4 1 q11EdgeS004G003082P05AtanH5 q11EdgeS004G003082P05AtanH4 q11EdgeS004G003082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_8c505020c51b93d6 : q11EdgeS004G003082P05AtanH3 = N3.frac (144320848826153418940684044258063158563376836043215) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G003082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G003082P05AtanH3_exact : hsum (-q11EdgeS004G003082P05AtanDown ^ 2) 3 3 = q11EdgeS004G003082P05AtanH3 := by
  have hBridge1 : q11EdgeS004G003082P05AtanDown = N3.frac (-62943593989) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-62943593989 : Int) * (-62943593989 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3961896024252076932121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G003082P05AtanDown * q11EdgeS004G003082P05AtanDown) = N3.frac (3961896024252076932121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082P05AtanDown ^ 2) = (q11EdgeS004G003082P05AtanDown * q11EdgeS004G003082P05AtanDown) := pow_two q11EdgeS004G003082P05AtanDown
  have hBridge8 : (q11EdgeS004G003082P05AtanDown ^ 2) = N3.frac (3961896024252076932121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G003082P05AtanDown ^ 2)) = N3.frac (-3961896024252076932121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3961896024252076932121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G003082P05AtanH3 = N3.frac (144320848826153418940684044258063158563376836043215) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8c505020c51b93d6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G003082P05AtanH4 = N3.frac (13262526951542652229378847) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_58cf9ac944cb6c4a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-3961896024252076932121 : Int) * (13262526951542652229378847 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-52544752800852851640107740121265768937212244487 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G003082P05AtanDown ^ 2)) * q11EdgeS004G003082P05AtanH4) = N3.frac (-52544752800852851640107740121265768937212244487) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-52544752800852851640107740121265768937212244487 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144320848826153418940684044258063158563376836043215 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G003082P05AtanDown ^ 2)) * q11EdgeS004G003082P05AtanH4)) = N3.frac (144320848826153418940684044258063158563376836043215) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144320848826153418940684044258063158563376836043215 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144320848826153418940684044258063158563376836043215 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G003082P05AtanDown ^ 2)) * q11EdgeS004G003082P05AtanH4)) = q11EdgeS004G003082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G003082P05AtanDown ^ 2) 3 2 q11EdgeS004G003082P05AtanH4 q11EdgeS004G003082P05AtanH3 q11EdgeS004G003082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_c078c99069841188 : q11EdgeS004G003082P05AtanH2 = N3.frac (1221566094905515229128583679091332014741431981607996814962008251226897459693) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G003082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G003082P05AtanH2_exact : hsum (-q11EdgeS004G003082P05AtanDown ^ 2) 2 4 = q11EdgeS004G003082P05AtanH2 := by
  have hBridge1 : q11EdgeS004G003082P05AtanDown = N3.frac (-62943593989) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-62943593989 : Int) * (-62943593989 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3961896024252076932121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G003082P05AtanDown * q11EdgeS004G003082P05AtanDown) = N3.frac (3961896024252076932121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082P05AtanDown ^ 2) = (q11EdgeS004G003082P05AtanDown * q11EdgeS004G003082P05AtanDown) := pow_two q11EdgeS004G003082P05AtanDown
  have hBridge8 : (q11EdgeS004G003082P05AtanDown ^ 2) = N3.frac (3961896024252076932121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G003082P05AtanDown ^ 2)) = N3.frac (-3961896024252076932121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3961896024252076932121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G003082P05AtanH2 = N3.frac (1221566094905515229128583679091332014741431981607996814962008251226897459693) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c078c99069841188
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G003082P05AtanH3 = N3.frac (144320848826153418940684044258063158563376836043215) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8c505020c51b93d6
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-3961896024252076932121 : Int) * (144320848826153418940684044258063158563376836043215 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-571784197181022254528297784702103345402871785361424603252969253777609015 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G003082P05AtanDown ^ 2)) * q11EdgeS004G003082P05AtanH3) = N3.frac (-571784197181022254528297784702103345402871785361424603252969253777609015) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-571784197181022254528297784702103345402871785361424603252969253777609015 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1221566094905515229128583679091332014741431981607996814962008251226897459693 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G003082P05AtanDown ^ 2)) * q11EdgeS004G003082P05AtanH3)) = N3.frac (1221566094905515229128583679091332014741431981607996814962008251226897459693) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1221566094905515229128583679091332014741431981607996814962008251226897459693 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1221566094905515229128583679091332014741431981607996814962008251226897459693 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G003082P05AtanDown ^ 2)) * q11EdgeS004G003082P05AtanH3)) = q11EdgeS004G003082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G003082P05AtanDown ^ 2) 2 3 q11EdgeS004G003082P05AtanH3 q11EdgeS004G003082P05AtanH2 q11EdgeS004G003082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_d48fa960f7c633be : q11EdgeS004G003082P05AtanH1 = N3.frac (2462225308633883849090707273356567874374000560418695335460036275299516782758088073769972750717246427) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G003082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G003082P05AtanH1_exact : hsum (-q11EdgeS004G003082P05AtanDown ^ 2) 1 5 = q11EdgeS004G003082P05AtanH1 := by
  have hBridge1 : q11EdgeS004G003082P05AtanDown = N3.frac (-62943593989) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-62943593989 : Int) * (-62943593989 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3961896024252076932121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G003082P05AtanDown * q11EdgeS004G003082P05AtanDown) = N3.frac (3961896024252076932121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082P05AtanDown ^ 2) = (q11EdgeS004G003082P05AtanDown * q11EdgeS004G003082P05AtanDown) := pow_two q11EdgeS004G003082P05AtanDown
  have hBridge8 : (q11EdgeS004G003082P05AtanDown ^ 2) = N3.frac (3961896024252076932121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G003082P05AtanDown ^ 2)) = N3.frac (-3961896024252076932121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3961896024252076932121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G003082P05AtanH1 = N3.frac (2462225308633883849090707273356567874374000560418695335460036275299516782758088073769972750717246427) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d48fa960f7c633be
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G003082P05AtanH2 = N3.frac (1221566094905515229128583679091332014741431981607996814962008251226897459693) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c078c99069841188
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-3961896024252076932121 : Int) * (1221566094905515229128583679091332014741431981607996814962008251226897459693 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-4839717854767296075542797269264817992123162903238613828796781735147000518551761506548459694498853 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G003082P05AtanDown ^ 2)) * q11EdgeS004G003082P05AtanH2) = N3.frac (-4839717854767296075542797269264817992123162903238613828796781735147000518551761506548459694498853) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-4839717854767296075542797269264817992123162903238613828796781735147000518551761506548459694498853 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2462225308633883849090707273356567874374000560418695335460036275299516782758088073769972750717246427 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G003082P05AtanDown ^ 2)) * q11EdgeS004G003082P05AtanH2)) = N3.frac (2462225308633883849090707273356567874374000560418695335460036275299516782758088073769972750717246427) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2462225308633883849090707273356567874374000560418695335460036275299516782758088073769972750717246427 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2462225308633883849090707273356567874374000560418695335460036275299516782758088073769972750717246427 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G003082P05AtanDown ^ 2)) * q11EdgeS004G003082P05AtanH2)) = q11EdgeS004G003082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G003082P05AtanDown ^ 2) 1 4 q11EdgeS004G003082P05AtanH2 q11EdgeS004G003082P05AtanH1 q11EdgeS004G003082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_4ab658f40737ef6f : q11EdgeS004G003082P05AtanH0 = N3.frac (8937740746910048835662378530014509040731744303292064766938772327059922946449147324537418664513487131096394413655927155766173) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G003082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G003082P05AtanH0_exact : hsum (-q11EdgeS004G003082P05AtanDown ^ 2) 0 6 = q11EdgeS004G003082P05AtanH0 := by
  have hBridge1 : q11EdgeS004G003082P05AtanDown = N3.frac (-62943593989) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-62943593989 : Int) * (-62943593989 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3961896024252076932121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G003082P05AtanDown * q11EdgeS004G003082P05AtanDown) = N3.frac (3961896024252076932121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082P05AtanDown ^ 2) = (q11EdgeS004G003082P05AtanDown * q11EdgeS004G003082P05AtanDown) := pow_two q11EdgeS004G003082P05AtanDown
  have hBridge8 : (q11EdgeS004G003082P05AtanDown ^ 2) = N3.frac (3961896024252076932121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G003082P05AtanDown ^ 2)) = N3.frac (-3961896024252076932121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3961896024252076932121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G003082P05AtanH0 = N3.frac (8937740746910048835662378530014509040731744303292064766938772327059922946449147324537418664513487131096394413655927155766173) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_4ab658f40737ef6f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G003082P05AtanH1 = N3.frac (2462225308633883849090707273356567874374000560418695335460036275299516782758088073769972750717246427) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d48fa960f7c633be
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-3961896024252076932121 : Int) * (2462225308633883849090707273356567874374000560418695335460036275299516782758088073769972750717246427 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-9755080661089427495381400975927103820686268861194705019462343353421063839207414854302484602190454829010077229642908781667 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G003082P05AtanDown ^ 2)) * q11EdgeS004G003082P05AtanH1) = N3.frac (-9755080661089427495381400975927103820686268861194705019462343353421063839207414854302484602190454829010077229642908781667) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-9755080661089427495381400975927103820686268861194705019462343353421063839207414854302484602190454829010077229642908781667 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8937740746910048835662378530014509040731744303292064766938772327059922946449147324537418664513487131096394413655927155766173 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G003082P05AtanDown ^ 2)) * q11EdgeS004G003082P05AtanH1)) = N3.frac (8937740746910048835662378530014509040731744303292064766938772327059922946449147324537418664513487131096394413655927155766173) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8937740746910048835662378530014509040731744303292064766938772327059922946449147324537418664513487131096394413655927155766173 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8937740746910048835662378530014509040731744303292064766938772327059922946449147324537418664513487131096394413655927155766173 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G003082P05AtanDown ^ 2)) * q11EdgeS004G003082P05AtanH1)) = q11EdgeS004G003082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G003082P05AtanDown ^ 2) 0 5 q11EdgeS004G003082P05AtanH1 q11EdgeS004G003082P05AtanH0 q11EdgeS004G003082P05AtanH1_exact hBridge33
theorem q11EdgeS004G003082P05AtanP0_exact : (q11EdgeS004G003082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G003082P05AtanP0 := by
  have hBridge1 : q11EdgeS004G003082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G003082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_ac64b9e72b10f2e5 : q11EdgeS004G003082P05AtanP1 = N3.frac (3961896024252076932121) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G003082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G003082P05AtanP1_exact : (q11EdgeS004G003082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G003082P05AtanP1 := by
  have hBridge1 : q11EdgeS004G003082P05AtanP1 = N3.frac (3961896024252076932121) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ac64b9e72b10f2e5
  have hBridge2 : q11EdgeS004G003082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G003082P05AtanDown = N3.frac (-62943593989) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-62943593989 : Int) * (-62943593989 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3961896024252076932121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G003082P05AtanDown * q11EdgeS004G003082P05AtanDown) = N3.frac (3961896024252076932121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G003082P05AtanDown ^ 2) = (q11EdgeS004G003082P05AtanDown * q11EdgeS004G003082P05AtanDown) := pow_two q11EdgeS004G003082P05AtanDown
  have hBridge10 : (q11EdgeS004G003082P05AtanDown ^ 2) = N3.frac (3961896024252076932121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (3961896024252076932121 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3961896024252076932121 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G003082P05AtanP0 * (q11EdgeS004G003082P05AtanDown ^ 2)) = N3.frac (3961896024252076932121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3961896024252076932121 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (3961896024252076932121 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G003082P05AtanP0 * (q11EdgeS004G003082P05AtanDown ^ 2)) = q11EdgeS004G003082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G003082P05AtanDown ^ 2) 0 q11EdgeS004G003082P05AtanP0 q11EdgeS004G003082P05AtanP1 q11EdgeS004G003082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_4ba2d777e5303dfd : q11EdgeS004G003082P05AtanP2 = N3.frac (15696620106984413766288158353515535241558641) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G003082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G003082P05AtanP2_exact : (q11EdgeS004G003082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G003082P05AtanP2 := by
  have hBridge1 : q11EdgeS004G003082P05AtanP2 = N3.frac (15696620106984413766288158353515535241558641) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4ba2d777e5303dfd
  have hBridge2 : q11EdgeS004G003082P05AtanP1 = N3.frac (3961896024252076932121) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ac64b9e72b10f2e5
  have hBridge3 : q11EdgeS004G003082P05AtanDown = N3.frac (-62943593989) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-62943593989 : Int) * (-62943593989 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3961896024252076932121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G003082P05AtanDown * q11EdgeS004G003082P05AtanDown) = N3.frac (3961896024252076932121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G003082P05AtanDown ^ 2) = (q11EdgeS004G003082P05AtanDown * q11EdgeS004G003082P05AtanDown) := pow_two q11EdgeS004G003082P05AtanDown
  have hBridge10 : (q11EdgeS004G003082P05AtanDown ^ 2) = N3.frac (3961896024252076932121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3961896024252076932121 : Int) * (3961896024252076932121 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (15696620106984413766288158353515535241558641 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G003082P05AtanP1 * (q11EdgeS004G003082P05AtanDown ^ 2)) = N3.frac (15696620106984413766288158353515535241558641) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15696620106984413766288158353515535241558641 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (15696620106984413766288158353515535241558641 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G003082P05AtanP1 * (q11EdgeS004G003082P05AtanDown ^ 2)) = q11EdgeS004G003082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G003082P05AtanDown ^ 2) 1 q11EdgeS004G003082P05AtanP1 q11EdgeS004G003082P05AtanP2 q11EdgeS004G003082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_e3ed38d3f34b206d : q11EdgeS004G003082P05AtanP3 = N3.frac (62188376796056759371865353646045183547168294039548744885598007561) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G003082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G003082P05AtanP3_exact : (q11EdgeS004G003082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G003082P05AtanP3 := by
  have hBridge1 : q11EdgeS004G003082P05AtanP3 = N3.frac (62188376796056759371865353646045183547168294039548744885598007561) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e3ed38d3f34b206d
  have hBridge2 : q11EdgeS004G003082P05AtanP2 = N3.frac (15696620106984413766288158353515535241558641) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4ba2d777e5303dfd
  have hBridge3 : q11EdgeS004G003082P05AtanDown = N3.frac (-62943593989) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-62943593989 : Int) * (-62943593989 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3961896024252076932121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G003082P05AtanDown * q11EdgeS004G003082P05AtanDown) = N3.frac (3961896024252076932121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G003082P05AtanDown ^ 2) = (q11EdgeS004G003082P05AtanDown * q11EdgeS004G003082P05AtanDown) := pow_two q11EdgeS004G003082P05AtanDown
  have hBridge10 : (q11EdgeS004G003082P05AtanDown ^ 2) = N3.frac (3961896024252076932121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (15696620106984413766288158353515535241558641 : Int) * (3961896024252076932121 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (62188376796056759371865353646045183547168294039548744885598007561 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G003082P05AtanP2 * (q11EdgeS004G003082P05AtanDown ^ 2)) = N3.frac (62188376796056759371865353646045183547168294039548744885598007561) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (62188376796056759371865353646045183547168294039548744885598007561 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (62188376796056759371865353646045183547168294039548744885598007561 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G003082P05AtanP2 * (q11EdgeS004G003082P05AtanDown ^ 2)) = q11EdgeS004G003082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G003082P05AtanDown ^ 2) 2 q11EdgeS004G003082P05AtanP2 q11EdgeS004G003082P05AtanP3 q11EdgeS004G003082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_b9c13aff50a0c4d6 : q11EdgeS004G003082P05AtanP4 = N3.frac (246383882782987389070052853266265249368062072207269599174811778872245472326447041766881) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G003082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G003082P05AtanP4_exact : (q11EdgeS004G003082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G003082P05AtanP4 := by
  have hBridge1 : q11EdgeS004G003082P05AtanP4 = N3.frac (246383882782987389070052853266265249368062072207269599174811778872245472326447041766881) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b9c13aff50a0c4d6
  have hBridge2 : q11EdgeS004G003082P05AtanP3 = N3.frac (62188376796056759371865353646045183547168294039548744885598007561) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e3ed38d3f34b206d
  have hBridge3 : q11EdgeS004G003082P05AtanDown = N3.frac (-62943593989) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-62943593989 : Int) * (-62943593989 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3961896024252076932121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G003082P05AtanDown * q11EdgeS004G003082P05AtanDown) = N3.frac (3961896024252076932121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G003082P05AtanDown ^ 2) = (q11EdgeS004G003082P05AtanDown * q11EdgeS004G003082P05AtanDown) := pow_two q11EdgeS004G003082P05AtanDown
  have hBridge10 : (q11EdgeS004G003082P05AtanDown ^ 2) = N3.frac (3961896024252076932121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (62188376796056759371865353646045183547168294039548744885598007561 : Int) * (3961896024252076932121 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (246383882782987389070052853266265249368062072207269599174811778872245472326447041766881 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G003082P05AtanP3 * (q11EdgeS004G003082P05AtanDown ^ 2)) = N3.frac (246383882782987389070052853266265249368062072207269599174811778872245472326447041766881) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (246383882782987389070052853266265249368062072207269599174811778872245472326447041766881 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (246383882782987389070052853266265249368062072207269599174811778872245472326447041766881 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G003082P05AtanP3 * (q11EdgeS004G003082P05AtanDown ^ 2)) = q11EdgeS004G003082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G003082P05AtanDown ^ 2) 3 q11EdgeS004G003082P05AtanP3 q11EdgeS004G003082P05AtanP4 q11EdgeS004G003082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_c9b703bbe740b29e : q11EdgeS004G003082P05AtanP5 = N3.frac (976147325637707484894778989473682435207376354867316449987866967056252447157882848681251143681715313742884601) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G003082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G003082P05AtanP5_exact : (q11EdgeS004G003082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G003082P05AtanP5 := by
  have hBridge1 : q11EdgeS004G003082P05AtanP5 = N3.frac (976147325637707484894778989473682435207376354867316449987866967056252447157882848681251143681715313742884601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c9b703bbe740b29e
  have hBridge2 : q11EdgeS004G003082P05AtanP4 = N3.frac (246383882782987389070052853266265249368062072207269599174811778872245472326447041766881) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b9c13aff50a0c4d6
  have hBridge3 : q11EdgeS004G003082P05AtanDown = N3.frac (-62943593989) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-62943593989 : Int) * (-62943593989 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3961896024252076932121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G003082P05AtanDown * q11EdgeS004G003082P05AtanDown) = N3.frac (3961896024252076932121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G003082P05AtanDown ^ 2) = (q11EdgeS004G003082P05AtanDown * q11EdgeS004G003082P05AtanDown) := pow_two q11EdgeS004G003082P05AtanDown
  have hBridge10 : (q11EdgeS004G003082P05AtanDown ^ 2) = N3.frac (3961896024252076932121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (246383882782987389070052853266265249368062072207269599174811778872245472326447041766881 : Int) * (3961896024252076932121 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (976147325637707484894778989473682435207376354867316449987866967056252447157882848681251143681715313742884601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G003082P05AtanP4 * (q11EdgeS004G003082P05AtanDown ^ 2)) = N3.frac (976147325637707484894778989473682435207376354867316449987866967056252447157882848681251143681715313742884601) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (976147325637707484894778989473682435207376354867316449987866967056252447157882848681251143681715313742884601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (976147325637707484894778989473682435207376354867316449987866967056252447157882848681251143681715313742884601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G003082P05AtanP4 * (q11EdgeS004G003082P05AtanDown ^ 2)) = q11EdgeS004G003082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G003082P05AtanDown ^ 2) 4 q11EdgeS004G003082P05AtanP4 q11EdgeS004G003082P05AtanP5 q11EdgeS004G003082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_152ec0d3675494e8 : q11EdgeS004G003082P05AtanP6 = N3.frac (3867394208528330772024537009462395128843596416556113880721113921746123787463303249758900323715134481929056428163937764013013168721) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G003082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G003082P05AtanP6_exact : (q11EdgeS004G003082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G003082P05AtanP6 := by
  have hBridge1 : q11EdgeS004G003082P05AtanP6 = N3.frac (3867394208528330772024537009462395128843596416556113880721113921746123787463303249758900323715134481929056428163937764013013168721) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_152ec0d3675494e8
  have hBridge2 : q11EdgeS004G003082P05AtanP5 = N3.frac (976147325637707484894778989473682435207376354867316449987866967056252447157882848681251143681715313742884601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c9b703bbe740b29e
  have hBridge3 : q11EdgeS004G003082P05AtanDown = N3.frac (-62943593989) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-62943593989 : Int) * (-62943593989 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3961896024252076932121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G003082P05AtanDown * q11EdgeS004G003082P05AtanDown) = N3.frac (3961896024252076932121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G003082P05AtanDown ^ 2) = (q11EdgeS004G003082P05AtanDown * q11EdgeS004G003082P05AtanDown) := pow_two q11EdgeS004G003082P05AtanDown
  have hBridge10 : (q11EdgeS004G003082P05AtanDown ^ 2) = N3.frac (3961896024252076932121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (976147325637707484894778989473682435207376354867316449987866967056252447157882848681251143681715313742884601 : Int) * (3961896024252076932121 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (3867394208528330772024537009462395128843596416556113880721113921746123787463303249758900323715134481929056428163937764013013168721 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G003082P05AtanP5 * (q11EdgeS004G003082P05AtanDown ^ 2)) = N3.frac (3867394208528330772024537009462395128843596416556113880721113921746123787463303249758900323715134481929056428163937764013013168721) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3867394208528330772024537009462395128843596416556113880721113921746123787463303249758900323715134481929056428163937764013013168721 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (3867394208528330772024537009462395128843596416556113880721113921746123787463303249758900323715134481929056428163937764013013168721 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G003082P05AtanP5 * (q11EdgeS004G003082P05AtanDown ^ 2)) = q11EdgeS004G003082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G003082P05AtanDown ^ 2) 5 q11EdgeS004G003082P05AtanP5 q11EdgeS004G003082P05AtanP6 q11EdgeS004G003082P05AtanP5_exact hBridge19
def q11EdgeS004G003082P05AtanSeries : QI := ⟨((-8841425573562969380888817845704306593619935710151847122961239545232113209483960002417700306758605520258357641106928032923783664911015468738014678071590955289021 : Rat) / (45045 * 2 ^ 520)), ((-8841425573422348530485936336512157051226779443624017956405751750598048760001838367132076028908426563859067727996609658032069662168087602641339440179068677092931 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS004G003082P05AtanShifted : QI := ⟨((5993294378831941613992227206527927672625779205762150792331679523133826555326811106154454547752202559002075749680645934792130610322892097713686101142781974650805030908235850963 : Rat) / (4295825958251953125 * 2 ^ 520)), ((1198658875769070452669003110267919999546267064893487360715699587396188644148805070171647338730552447698875924598473470731966431186973791813737439914439838692107850254984470281 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS004G003082P05AtanPositive : QI := ⟨((3433615719923028933325590615305159691839619497892897950861856877938334786688135260350073850809425022598459440601097148150079411904972627267683314481283150136589133691444732151 : Rat) / (859165191650390625 * 2 ^ 520)), ((17168078599628555316054466361303811639571025673116575367461902124020795525579027976292096573377209075146959526971617335997529450480102969392722766496387673257723480586541882157 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS004G003082P05AtanValue : QI := ⟨((640098929055 : Rat) / 549755813888), ((20003091533 : Rat) / 17179869184)⟩
private theorem root158SharedFracBridge_6a97351a1d9759eb : q11EdgeS004G003082P05AtanSeries.lo = N3.frac (-8841425573562969380888817845704306593619935710151847122961239545232113209483960002417700306758605520258357641106928032923783664911015468738014678071590955289021) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G003082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_51e9317d8f7558a9 : q11EdgeS004G003082P05AtanSeries.hi = N3.frac (-8841425573422348530485936336512157051226779443624017956405751750598048760001838367132076028908426563859067727996609658032069662168087602641339440179068677092931) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G003082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G003082P05AtanSeries_exact : atser q11EdgeS004G003082P05AtanRatio = q11EdgeS004G003082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G003082P05AtanRatio q11EdgeS004G003082P05AtanDown q11EdgeS004G003082P05AtanUp q11EdgeS004G003082P05AtanH0 q11EdgeS004G003082P05AtanP6 q11EdgeS004G003082P05AtanSeries
    q11EdgeS004G003082P05AtanDown_exact q11EdgeS004G003082P05AtanUp_exact q11EdgeS004G003082P05AtanH0_exact q11EdgeS004G003082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G003082P05AtanDown = N3.frac (-62943593989) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G003082P05AtanUp = N3.frac (-15735898497) (274877906944) := rfl
  have hBridge6 : q11EdgeS004G003082P05AtanH0 = N3.frac (8937740746910048835662378530014509040731744303292064766938772327059922946449147324537418664513487131096394413655927155766173) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_4ab658f40737ef6f
  have hBridge7 : q11EdgeS004G003082P05AtanP6 = N3.frac (3867394208528330772024537009462395128843596416556113880721113921746123787463303249758900323715134481929056428163937764013013168721) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_152ec0d3675494e8
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-62943593989 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62943593988 rfl
  have hBridge11 : q11EdgeS004G003082P05AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-62943593989 : Int) * (8937740746910048835662378530014509040731744303292064766938772327059922946449147324537418664513487131096394413655927155766173 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (-562573524752447720216094938075263907338988776890179400775685995776568508014919718430928897657247536194307866394966396035905553532334097 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G003082P05AtanDown * q11EdgeS004G003082P05AtanH0) = N3.frac (-562573524752447720216094938075263907338988776890179400775685995776568508014919718430928897657247536194307866394966396035905553532334097) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G003082P05AtanDown) = N3.frac (62943593989) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-62943593989) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (62943593989 : Int) * (3867394208528330772024537009462395128843596416556113880721113921746123787463303249758900323715134481929056428163937764013013168721 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (243427690857017253318207377069305250153422675926283349743756969230203533612625087989608484115046092925076385316221443349499596204484978418069 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G003082P05AtanDown) * q11EdgeS004G003082P05AtanP6) = N3.frac (243427690857017253318207377069305250153422675926283349743756969230203533612625087989608484115046092925076385316221443349499596204484978418069) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (243427690857017253318207377069305250153422675926283349743756969230203533612625087989608484115046092925076385316221443349499596204484978418069 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (243427690857017253318207377069305250153422675926283349743756969230203533612625087989608484115046092925076385316221443349499596204484978418069 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G003082P05AtanDown) * q11EdgeS004G003082P05AtanP6) / (13 : Rat)) = N3.frac (243427690857017253318207377069305250153422675926283349743756969230203533612625087989608484115046092925076385316221443349499596204484978418069) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-562573524752447720216094938075263907338988776890179400775685995776568508014919718430928897657247536194307866394966396035905553532334097 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (243427690857017253318207377069305250153422675926283349743756969230203533612625087989608484115046092925076385316221443349499596204484978418069 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-8841425573562969380888817845704306593619935710151847122961239545232113209483960002417700306758605520258357641106928032923783664911015468738014678071590955289021 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G003082P05AtanDown * q11EdgeS004G003082P05AtanH0) - (((-q11EdgeS004G003082P05AtanDown) * q11EdgeS004G003082P05AtanP6) / (13 : Rat))) = N3.frac (-8841425573562969380888817845704306593619935710151847122961239545232113209483960002417700306758605520258357641106928032923783664911015468738014678071590955289021) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-562573524752447720216094938075263907338988776890179400775685995776568508014919718430928897657247536194307866394966396035905553532334097 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (243427690857017253318207377069305250153422675926283349743756969230203533612625087989608484115046092925076385316221443349499596204484978418069 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-8841425573562967693934920206574741098442812619866463559742095376088499485248163237107212371266745752271562723837504062144433423496413056705812980990690518070851 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G003082P05AtanDown * q11EdgeS004G003082P05AtanH0) + (((-q11EdgeS004G003082P05AtanDown) * q11EdgeS004G003082P05AtanP6) / (13 : Rat))) = N3.frac (-8841425573562967693934920206574741098442812619866463559742095376088499485248163237107212371266745752271562723837504062144433423496413056705812980990690518070851) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-15735898497 : Int) * 1099511627776 - (-62943593989 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS004G003082P05AtanUp - q11EdgeS004G003082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-8841425573562967693934920206574741098442812619866463559742095376088499485248163237107212371266745752271562723837504062144433423496413056705812980990690518070851 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-8841425573422348530485936336512157051226779443624017956405751750598048760001838367132076028908426563859067727996609658032069662168087602641339440179068677092931 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G003082P05AtanDown * q11EdgeS004G003082P05AtanH0) + (((-q11EdgeS004G003082P05AtanDown) * q11EdgeS004G003082P05AtanP6) / (13 : Rat))) + (q11EdgeS004G003082P05AtanUp - q11EdgeS004G003082P05AtanDown)) = N3.frac (-8841425573422348530485936336512157051226779443624017956405751750598048760001838367132076028908426563859067727996609658032069662168087602641339440179068677092931) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G003082P05AtanSeries.lo = N3.frac (-8841425573562969380888817845704306593619935710151847122961239545232113209483960002417700306758605520258357641106928032923783664911015468738014678071590955289021) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6a97351a1d9759eb
  have hBridge53 : q11EdgeS004G003082P05AtanSeries.hi = N3.frac (-8841425573422348530485936336512157051226779443624017956405751750598048760001838367132076028908426563859067727996609658032069662168087602641339440179068677092931) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_51e9317d8f7558a9
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-8841425573562969380888817845704306593619935710151847122961239545232113209483960002417700306758605520258357641106928032923783664911015468738014678071590955289021 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-8841425573562969380888817845704306593619935710151847122961239545232113209483960002417700306758605520258357641106928032923783664911015468738014678071590955289021 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G003082P05AtanDown * q11EdgeS004G003082P05AtanH0) - (((-q11EdgeS004G003082P05AtanDown) * q11EdgeS004G003082P05AtanP6) / (13 : Rat))) = q11EdgeS004G003082P05AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-8841425573422348530485936336512157051226779443624017956405751750598048760001838367132076028908426563859067727996609658032069662168087602641339440179068677092931 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-8841425573422348530485936336512157051226779443624017956405751750598048760001838367132076028908426563859067727996609658032069662168087602641339440179068677092931 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G003082P05AtanDown * q11EdgeS004G003082P05AtanH0) + (((-q11EdgeS004G003082P05AtanDown) * q11EdgeS004G003082P05AtanP6) / (13 : Rat))) + (q11EdgeS004G003082P05AtanUp - q11EdgeS004G003082P05AtanDown)) = q11EdgeS004G003082P05AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_dad4b2ef254b124f : q11EdgeS004G003082P05AtanShifted.lo = N3.frac (5993294378831941613992227206527927672625779205762150792331679523133826555326811106154454547752202559002075749680645934792130610322892097713686101142781974650805030908235850963) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G003082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e76547c711ddfa1b : q11EdgeS004G003082P05AtanShifted.hi = N3.frac (1198658875769070452669003110267919999546267064893487360715699587396188644148805070171647338730552447698875924598473470731966431186973791813737439914439838692107850254984470281) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G003082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G003082P05AtanShifted_exact : atanS q11EdgeS004G003082P05AtanReduced = q11EdgeS004G003082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G003082P05AtanReduced q11EdgeS004G003082P05AtanRatio q11EdgeS004G003082P05AtanIndex q11EdgeS004G003082P05AtanSeries q11EdgeS004G003082P05AtanShifted
    q11EdgeS004G003082P05AtanIndex_exact q11EdgeS004G003082P05AtanRatio_exact q11EdgeS004G003082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G003082P05AtanSeries.lo = N3.frac (-8841425573562969380888817845704306593619935710151847122961239545232113209483960002417700306758605520258357641106928032923783664911015468738014678071590955289021) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6a97351a1d9759eb
  have hBridge9 : q11EdgeS004G003082P05AtanSeries.hi = N3.frac (-8841425573422348530485936336512157051226779443624017956405751750598048760001838367132076028908426563859067727996609658032069662168087602641339440179068677092931) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_51e9317d8f7558a9
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((463647609000806116214 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-8841425573562969380888817845704306593619935710151847122961239545232113209483960002417700306758605520258357641106928032923783664911015468738014678071590955289021 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (5993294378831941613992227206527927672625779205762150792331679523133826555326811106154454547752202559002075749680645934792130610322892097713686101142781974650805030908235850963 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS004G003082P05AtanSeries.lo) = N3.frac (5993294378831941613992227206527927672625779205762150792331679523133826555326811106154454547752202559002075749680645934792130610322892097713686101142781974650805030908235850963) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : ((463647609000806116215 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-8841425573422348530485936336512157051226779443624017956405751750598048760001838367132076028908426563859067727996609658032069662168087602641339440179068677092931 : Int) * 1000000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (1198658875769070452669003110267919999546267064893487360715699587396188644148805070171647338730552447698875924598473470731966431186973791813737439914439838692107850254984470281 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS004G003082P05AtanSeries.hi) = N3.frac (1198658875769070452669003110267919999546267064893487360715699587396188644148805070171647338730552447698875924598473470731966431186973791813737439914439838692107850254984470281) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G003082P05AtanShifted.lo = N3.frac (5993294378831941613992227206527927672625779205762150792331679523133826555326811106154454547752202559002075749680645934792130610322892097713686101142781974650805030908235850963) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_dad4b2ef254b124f
  have hBridge21 : q11EdgeS004G003082P05AtanShifted.hi = N3.frac (1198658875769070452669003110267919999546267064893487360715699587396188644148805070171647338730552447698875924598473470731966431186973791813737439914439838692107850254984470281) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e76547c711ddfa1b
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (5993294378831941613992227206527927672625779205762150792331679523133826555326811106154454547752202559002075749680645934792130610322892097713686101142781974650805030908235850963 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (5993294378831941613992227206527927672625779205762150792331679523133826555326811106154454547752202559002075749680645934792130610322892097713686101142781974650805030908235850963 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS004G003082P05AtanSeries.lo) = q11EdgeS004G003082P05AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt27 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt28 : (1198658875769070452669003110267919999546267064893487360715699587396188644148805070171647338730552447698875924598473470731966431186973791813737439914439838692107850254984470281 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (1198658875769070452669003110267919999546267064893487360715699587396188644148805070171647338730552447698875924598473470731966431186973791813737439914439838692107850254984470281 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS004G003082P05AtanSeries.hi) = q11EdgeS004G003082P05AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G003082P05AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_836d658b988acd8b : q11EdgeS004G003082P05AtanPositive.lo = N3.frac (3433615719923028933325590615305159691839619497892897950861856877938334786688135260350073850809425022598459440601097148150079411904972627267683314481283150136589133691444732151) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G003082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0099933d5f923fcf : q11EdgeS004G003082P05AtanPositive.hi = N3.frac (17168078599628555316054466361303811639571025673116575367461902124020795525579027976292096573377209075146959526971617335997529450480102969392722766496387673257723480586541882157) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G003082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G003082P05AtanPositive_exact : atanP q11EdgeS004G003082P05AtanMagnitude = q11EdgeS004G003082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G003082P05AtanMagnitude q11EdgeS004G003082P05AtanReduced q11EdgeS004G003082P05AtanShifted q11EdgeS004G003082P05AtanPositive
    q11EdgeS004G003082P05AtanReduced_exact q11EdgeS004G003082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G003082P05AtanMagnitude = N3.frac (145474797735315204917) (62617106205000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (62617106205000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62617106204999999999 rfl
  have hInt7 : (1 : Int) * 62617106205000000000 < (145474797735315204917 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 82857691530315204916 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G003082P05AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G003082P05AtanShifted.lo = N3.frac (5993294378831941613992227206527927672625779205762150792331679523133826555326811106154454547752202559002075749680645934792130610322892097713686101142781974650805030908235850963) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_dad4b2ef254b124f
  have hBridge24 : q11EdgeS004G003082P05AtanShifted.hi = N3.frac (1198658875769070452669003110267919999546267064893487360715699587396188644148805070171647338730552447698875924598473470731966431186973791813737439914439838692107850254984470281) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e76547c711ddfa1b
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) - (1198658875769070452669003110267919999546267064893487360715699587396188644148805070171647338730552447698875924598473470731966431186973791813737439914439838692107850254984470281 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (3433615719923028933325590615305159691839619497892897950861856877938334786688135260350073850809425022598459440601097148150079411904972627267683314481283150136589133691444732151 : Int) * 100000000000000000000 * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G003082P05AtanShifted.hi) = N3.frac (3433615719923028933325590615305159691839619497892897950861856877938334786688135260350073850809425022598459440601097148150079411904972627267683314481283150136589133691444732151) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (5993294378831941613992227206527927672625779205762150792331679523133826555326811106154454547752202559002075749680645934792130610322892097713686101142781974650805030908235850963 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (17168078599628555316054466361303811639571025673116575367461902124020795525579027976292096573377209075146959526971617335997529450480102969392722766496387673257723480586541882157 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G003082P05AtanShifted.lo) = N3.frac (17168078599628555316054466361303811639571025673116575367461902124020795525579027976292096573377209075146959526971617335997529450480102969392722766496387673257723480586541882157) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G003082P05AtanPositive.lo = N3.frac (3433615719923028933325590615305159691839619497892897950861856877938334786688135260350073850809425022598459440601097148150079411904972627267683314481283150136589133691444732151) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_836d658b988acd8b
  have hBridge46 : q11EdgeS004G003082P05AtanPositive.hi = N3.frac (17168078599628555316054466361303811639571025673116575367461902124020795525579027976292096573377209075146959526971617335997529450480102969392722766496387673257723480586541882157) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0099933d5f923fcf
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (3433615719923028933325590615305159691839619497892897950861856877938334786688135260350073850809425022598459440601097148150079411904972627267683314481283150136589133691444732151 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (3433615719923028933325590615305159691839619497892897950861856877938334786688135260350073850809425022598459440601097148150079411904972627267683314481283150136589133691444732151 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G003082P05AtanShifted.hi) = q11EdgeS004G003082P05AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (17168078599628555316054466361303811639571025673116575367461902124020795525579027976292096573377209075146959526971617335997529450480102969392722766496387673257723480586541882157 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (17168078599628555316054466361303811639571025673116575367461902124020795525579027976292096573377209075146959526971617335997529450480102969392722766496387673257723480586541882157 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G003082P05AtanShifted.lo) = q11EdgeS004G003082P05AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G003082P05AtanValue_exact : atanI q11EdgeS004G003082P05AtanArgument = q11EdgeS004G003082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G003082P05AtanArgument q11EdgeS004G003082P05AtanMagnitude q11EdgeS004G003082P05AtanPositive q11EdgeS004G003082P05AtanValue
    q11EdgeS004G003082P05AtanMagnitude_exact q11EdgeS004G003082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G003082P05AtanArgument = N3.frac (145474797735315204917) (62617106205000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (62617106205000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62617106204999999999 rfl
  have hInt7 : (0 : Int) * 62617106205000000000 ≤ (145474797735315204917 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 145474797735315204917 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G003082P05AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G003082P05AtanPositive.lo = N3.frac (3433615719923028933325590615305159691839619497892897950861856877938334786688135260350073850809425022598459440601097148150079411904972627267683314481283150136589133691444732151) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_836d658b988acd8b
  have hBridge10 : q11EdgeS004G003082P05AtanPositive.hi = N3.frac (17168078599628555316054466361303811639571025673116575367461902124020795525579027976292096573377209075146959526971617335997529450480102969392722766496387673257723480586541882157) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0099933d5f923fcf
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1280197858110 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (3433615719923028933325590615305159691839619497892897950861856877938334786688135260350073850809425022598459440601097148150079411904972627267683314481283150136589133691444732151 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1915719610155953897139093378004015314441628587269400312407207138738548150151377351922056706470409992749745737048023725269751456039449773695801102434395697594081172486331826176 rfl
  have hInt13 : (3433615719923028933325590615305159691839619497892897950861856877938334786688135260350073850809425022598459440601097148150079411904972627267683314481283150136589133691444732151 : Int) * 1099511627776 < ((1280197858110 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1033277988497680313555789219867968761790344232010796756438290054779258787029593954572281319705997062427488076682495142702452370382738376905942568070873140805918827513668173823 rfl
  have hBridge14 : (rdn q11EdgeS004G003082P05AtanPositive.lo) = N3.frac (1280197858110) 1099511627776 := root129_rdn_cert (1280197858110 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1280197858112 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (17168078599628555316054466361303811639571025673116575367461902124020795525579027976292096573377209075146959526971617335997529450480102969392722766496387673257723480586541882157 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 9578775037990501070582968667681118121900003814691776405506146818371520337762013938488160476894366779482966200585644461858306546101001385654706747975827591805000089241839992831 rfl
  have hInt17 : (17168078599628555316054466361303811639571025673116575367461902124020795525579027976292096573377209075146959526971617335997529450480102969392722766496387673257723480586541882157 : Int) * 1099511627776 ≤ (1280197858112 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 5166212955277669982891444321678802259259860281709208938721339149217514348142842593983529653987668496403202868066949878002712586009939367354011604550516600194999910758160007168 rfl
  have hBridge18 : (rup q11EdgeS004G003082P05AtanPositive.hi) = N3.frac (1280197858112) 1099511627776 := root129_rup_cert (1280197858112 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G003082P05AtanValue.lo = N3.frac (640098929055) (549755813888) := rfl
  have hBridge20 : q11EdgeS004G003082P05AtanValue.hi = N3.frac (20003091533) (17179869184) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1280197858110 : Int) * 549755813888 = (640098929055 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G003082P05AtanPositive.lo) = q11EdgeS004G003082P05AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1280197858112 : Int) * 17179869184 = (20003091533 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G003082P05AtanPositive.hi) = q11EdgeS004G003082P05AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G003082P05 : EV := ⟨⟨((-82685656901 : Rat) / 549755813888), ((-165371313799 : Rat) / 1099511627776)⟩, ⟨((426296306111 : Rat) / 1099511627776), ((6660879783 : Rat) / 17179869184)⟩, ⟨((640098929055 : Rat) / 549755813888), ((20003091533 : Rat) / 17179869184)⟩⟩
theorem q11EdgeS004G003082P05AtU_exact : edge q11EdgeS004G003082P05U q11EdgeS004G003082Y = q11EdgeS004G003082P05 := by
  refine q11Edge082_exact q11EdgeS004G003082P05U q11EdgeS004G003082Y q11EdgeS004G003082P05LogArgument q11EdgeS004G003082P05AtanArgument q11EdgeS004G003082P05LogValue q11EdgeS004G003082P05AtanValue q11EdgeS004G003082P05
    q11EdgeS004G003082P05LogArgument_exact q11EdgeS004G003082P05AtanArgument_exact q11EdgeS004G003082P05LogValue_exact q11EdgeS004G003082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G003082P05U = N3.frac (145474797735315204917) (107476787226575102500) := rfl
  have hBridge5 : q11EdgeS004G003082Y = N3.frac (25046842482000000) (42990714890630041) := rfl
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
  have hInt17 : 0 < (107476787226575102500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 107476787226575102499 rfl
  have hInt18 : (0 : Int) * 107476787226575102500 ≤ (145474797735315204917 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 145474797735315204917 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G003082P05U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (42990714890630041 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42990714890630040 rfl
  have hInt22 : (0 : Int) * 42990714890630041 ≤ (25046842482000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25046842482000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G003082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G003082P05LogValue.lo = N3.frac (426296306111) (549755813888) := rfl
  have hBridge25 : q11EdgeS004G003082P05LogValue.hi = N3.frac (6660879783) (8589934592) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (426296306111 : Int) * (1099511627776 : Int) = (426296306111 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G003082P05LogValue.lo) = N3.frac (426296306111) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (6660879783 : Int) * (17179869184 : Int) = (6660879783 : Int) * 2 * 8589934592 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G003082P05LogValue.hi) = N3.frac (6660879783) (17179869184) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G003082P05AtanValue.lo = N3.frac (640098929055) (549755813888) := rfl
  have hBridge37 : q11EdgeS004G003082P05AtanValue.hi = N3.frac (20003091533) (17179869184) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((426296306111 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-673215321665 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G003082P05LogValue.lo) - (1 : Rat)) = N3.frac (-673215321665) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (107476787226575102500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (23634395454325279095057809408000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (145474797735315204917 : Int) * (-673215321665 : Int) * (23634395454325279095057809408000 : Int) = (-19587172550306207841672708925361 : Int) * 107476787226575102500 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS004G003082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G003082P05LogValue.lo) - (1 : Rat))) = N3.frac (-19587172550306207841672708925361) (23634395454325279095057809408000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (42990714890630041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (184643714486916242930139136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (25046842482000000 : Int) * (640098929055 : Int) * (184643714486916242930139136 : Int) = (125253570694824047769609375 : Int) * 42990714890630041 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS004G003082Y * q11EdgeS004G003082P05AtanValue.lo) = N3.frac (125253570694824047769609375) (184643714486916242930139136) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (23634395454325279095057809408000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (184643714486916242930139136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (23634395454325279095057809408000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-19587172550306207841672708925361 : Int) * 184643714486916242930139136 + (125253570694824047769609375 : Int) * 23634395454325279095057809408000) * (23634395454325279095057809408000 : Int) = (-3554715501368729727162708925361 : Int) * 23634395454325279095057809408000 * 184643714486916242930139136 := rfl
  have hBridge57 : ((q11EdgeS004G003082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G003082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS004G003082Y * q11EdgeS004G003082P05AtanValue.lo)) = N3.frac (-3554715501368729727162708925361) (23634395454325279095057809408000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((6660879783 : Int) * 1 - (1 : Int) * 17179869184) * (17179869184 : Int) = (-10518989401 : Int) * 17179869184 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G003082P05LogValue.hi) - (1 : Rat)) = N3.frac (-10518989401) (17179869184) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (107476787226575102500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1846437144869162429301391360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (145474797735315204917 : Int) * (-10518989401 : Int) * (1846437144869162429301391360000 : Int) = (-1530247855490399443916066084717 : Int) * 107476787226575102500 * 17179869184 := rfl
  have hBridge67 : (q11EdgeS004G003082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G003082P05LogValue.hi) - (1 : Rat))) = N3.frac (-1530247855490399443916066084717) (1846437144869162429301391360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (42990714890630041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (5770116077716132591566848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (25046842482000000 : Int) * (20003091533 : Int) * (5770116077716132591566848 : Int) = (3914174084219366444578125 : Int) * 42990714890630041 * 17179869184 := rfl
  have hBridge72 : (q11EdgeS004G003082Y * q11EdgeS004G003082P05AtanValue.hi) = N3.frac (3914174084219366444578125) (5770116077716132591566848) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1846437144869162429301391360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (5770116077716132591566848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1846437144869162429301391360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1530247855490399443916066084717 : Int) * 5770116077716132591566848 + (3914174084219366444578125 : Int) * 1846437144869162429301391360000) * (1846437144869162429301391360000 : Int) = (-277712148540202181651066084717 : Int) * 1846437144869162429301391360000 * 5770116077716132591566848 := rfl
  have hBridge77 : ((q11EdgeS004G003082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G003082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS004G003082Y * q11EdgeS004G003082P05AtanValue.hi)) = N3.frac (-277712148540202181651066084717) (1846437144869162429301391360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (23634395454325279095057809408000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-165371313802 : Int) * 23634395454325279095057809408000 ≤ (-3554715501368729727162708925361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7276109111965134411719050788864 rfl
  have hInt80 : (-3554715501368729727162708925361 : Int) * 1099511627776 < ((-165371313802 : Int)+1) * 23634395454325279095057809408000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16358286342360144683338758619135 rfl
  have hBridge81 : (rdn ((q11EdgeS004G003082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G003082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS004G003082Y * q11EdgeS004G003082P05AtanValue.lo))) = N3.frac (-165371313802) 1099511627776 := root129_rdn_cert (-165371313802 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1846437144869162429301391360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-165371313799 : Int)-1) * 1846437144869162429301391360000 < (-277712148540202181651066084717 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1526317115860595318232981700607 rfl
  have hInt84 : (-277712148540202181651066084717 : Int) * 1099511627776 ≤ (-165371313799 : Int) * 1846437144869162429301391360000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 320120029008567111068409659392 rfl
  have hBridge85 : (rup ((q11EdgeS004G003082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G003082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS004G003082Y * q11EdgeS004G003082P05AtanValue.hi))) = N3.frac (-165371313799) 1099511627776 := root129_rup_cert (-165371313799 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G003082P05.g.lo = N3.frac (-82685656901) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-165371313802 : Int) * 549755813888 = (-82685656901 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G003082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G003082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS004G003082Y * q11EdgeS004G003082P05AtanValue.lo))) = q11EdgeS004G003082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G003082P05.g.hi = N3.frac (-165371313799) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-165371313799 : Int) * 1099511627776 = (-165371313799 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G003082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G003082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS004G003082Y * q11EdgeS004G003082P05AtanValue.hi))) = q11EdgeS004G003082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G003082P05.l.lo = N3.frac (426296306111) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (426296306111 : Int) * 1099511627776 = (426296306111 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G003082P05LogValue.lo) = q11EdgeS004G003082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G003082P05.l.hi = N3.frac (6660879783) (17179869184) := rfl
  have hInt102 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (6660879783 : Int) * 17179869184 = (6660879783 : Int) * 17179869184 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G003082P05LogValue.hi) = q11EdgeS004G003082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G003082P05.a.lo = N3.frac (640098929055) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (640098929055 : Int) * 549755813888 = (640098929055 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS004G003082P05AtanValue.lo = q11EdgeS004G003082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G003082P05.a.hi = N3.frac (20003091533) (17179869184) := rfl
  have hInt112 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (20003091533 : Int) * 17179869184 = (20003091533 : Int) * 17179869184 := rfl
  have hBridge115 : q11EdgeS004G003082P05AtanValue.hi = q11EdgeS004G003082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G003082P05_exact : edge (q11EdgeS004G003082X - pinnedEdge 5) q11EdgeS004G003082Y = q11EdgeS004G003082P05 := by
  rw [q11EdgeS004G003082P05U_exact]
  exact q11EdgeS004G003082P05AtU_exact

end Li2Lean.P0.Q11Data
end
