/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G013.Coordinates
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
def q11EdgeS001G013082P06U : Rat := ((109723525859834241609 : Rat) / 78256693740363205000)
def q11EdgeS001G013082P06LogArgument : Rat := ((12093206435226110685373788993324186908881 : Rat) / 6124110115173001632499805317872025000000)
def q11EdgeS001G013082P06AtanArgument : Rat := ((109723525859834241609 : Rat) / 7345359631250000000)
theorem q11EdgeS001G013082P06U_exact : q11EdgeS001G013082X - pinnedEdge 6 = q11EdgeS001G013082P06U := by
  have hBridge1 : q11EdgeS001G013082X = N3.frac (187980219600197446609) (78256693740363205000) := rfl
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (78256693740363205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (78256693740363205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((187980219600197446609 : Int) * 32 - (32 : Int) * 78256693740363205000) * (78256693740363205000 : Int) = (109723525859834241609 : Int) * 78256693740363205000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G013082X - pinnedEdge 6) = N3.frac (109723525859834241609) (78256693740363205000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G013082P06U = N3.frac (109723525859834241609) (78256693740363205000) := rfl
  have hInt9 : (78256693740363205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (78256693740363205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (109723525859834241609 : Int) * 78256693740363205000 = (109723525859834241609 : Int) * 78256693740363205000 := rfl
  have hBridge12 : (q11EdgeS001G013082X - pinnedEdge 6) = q11EdgeS001G013082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G013082P06LogArgument_exact : q11EdgeS001G013082P06U ^ 2 + q11EdgeS001G013082Y ^ 2 = q11EdgeS001G013082P06LogArgument := by
  have hBridge1 : q11EdgeS001G013082P06U = N3.frac (109723525859834241609) (78256693740363205000) := rfl
  have hInt2 : (78256693740363205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (78256693740363205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6124110115173001632499805317872025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (109723525859834241609 : Int) * (109723525859834241609 : Int) * (6124110115173001632499805317872025000000 : Int) = (12039252127113713549397226493324186908881 : Int) * 78256693740363205000 * 78256693740363205000 := rfl
  have hBridge6 : (q11EdgeS001G013082P06U * q11EdgeS001G013082P06U) = N3.frac (12039252127113713549397226493324186908881) (6124110115173001632499805317872025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082P06U ^ 2) = (q11EdgeS001G013082P06U * q11EdgeS001G013082P06U) := pow_two q11EdgeS001G013082P06U
  have hBridge8 : (q11EdgeS001G013082P06U ^ 2) = N3.frac (12039252127113713549397226493324186908881) (6124110115173001632499805317872025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G013082Y = N3.frac (1469071926250000) (15651338748072641) := rfl
  have hInt10 : (15651338748072641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (15651338748072641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (244964404606920065299992212714881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1469071926250000 : Int) * (1469071926250000 : Int) * (244964404606920065299992212714881 : Int) = (2158172324495885439062500000000 : Int) * 15651338748072641 * 15651338748072641 := rfl
  have hBridge14 : (q11EdgeS001G013082Y * q11EdgeS001G013082Y) = N3.frac (2158172324495885439062500000000) (244964404606920065299992212714881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G013082Y ^ 2) = (q11EdgeS001G013082Y * q11EdgeS001G013082Y) := pow_two q11EdgeS001G013082Y
  have hBridge16 : (q11EdgeS001G013082Y ^ 2) = N3.frac (2158172324495885439062500000000) (244964404606920065299992212714881) := hBridge15.trans hBridge14
  have hInt17 : (6124110115173001632499805317872025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (244964404606920065299992212714881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6124110115173001632499805317872025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((12039252127113713549397226493324186908881 : Int) * 244964404606920065299992212714881 + (2158172324495885439062500000000 : Int) * 6124110115173001632499805317872025000000) * (6124110115173001632499805317872025000000 : Int) = (12093206435226110685373788993324186908881 : Int) * 6124110115173001632499805317872025000000 * 244964404606920065299992212714881 := rfl
  have hBridge21 : ((q11EdgeS001G013082P06U ^ 2) + (q11EdgeS001G013082Y ^ 2)) = N3.frac (12093206435226110685373788993324186908881) (6124110115173001632499805317872025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G013082P06LogArgument = N3.frac (12093206435226110685373788993324186908881) (6124110115173001632499805317872025000000) := rfl
  have hInt23 : (6124110115173001632499805317872025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6124110115173001632499805317872025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12093206435226110685373788993324186908881 : Int) * 6124110115173001632499805317872025000000 = (12093206435226110685373788993324186908881 : Int) * 6124110115173001632499805317872025000000 := rfl
  have hBridge26 : ((q11EdgeS001G013082P06U ^ 2) + (q11EdgeS001G013082Y ^ 2)) = q11EdgeS001G013082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G013082P06AtanArgument_exact : q11EdgeS001G013082P06U / q11EdgeS001G013082Y = q11EdgeS001G013082P06AtanArgument := by
  have hBridge1 : q11EdgeS001G013082P06U = N3.frac (109723525859834241609) (78256693740363205000) := rfl
  have hBridge2 : q11EdgeS001G013082Y = N3.frac (1469071926250000) (15651338748072641) := rfl
  have hInt3 : (78256693740363205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15651338748072641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7345359631250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1469071926250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (109723525859834241609 : Int) * 15651338748072641 * (7345359631250000000 : Int) = (109723525859834241609 : Int) * 78256693740363205000 * (1469071926250000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G013082P06U / q11EdgeS001G013082Y) = N3.frac (109723525859834241609) (7345359631250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G013082P06AtanArgument = N3.frac (109723525859834241609) (7345359631250000000) := rfl
  have hInt10 : (7345359631250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (7345359631250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (109723525859834241609 : Int) * 7345359631250000000 = (109723525859834241609 : Int) * 7345359631250000000 := rfl
  have hBridge13 : (q11EdgeS001G013082P06U / q11EdgeS001G013082Y) = q11EdgeS001G013082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G013082P06LogK : Int := 1
def q11EdgeS001G013082P06LogDown : Rat := ((1085596179899 : Rat) / 1099511627776)
def q11EdgeS001G013082P06LogUp : Rat := ((271399044975 : Rat) / 274877906944)
def q11EdgeS001G013082P06LogY : Rat := ((-13915447877 : Rat) / 2185107807675)
theorem q11EdgeS001G013082P06LogK_exact : logRed q11EdgeS001G013082P06LogArgument = q11EdgeS001G013082P06LogK := by
  have hBridge1 : q11EdgeS001G013082P06LogArgument = N3.frac (12093206435226110685373788993324186908881) (6124110115173001632499805317872025000000) := rfl
  have hInt2 : (6124110115173001632499805317872025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-1762780313510456616319272141783549566479 : Int) * 12093206435226110685373788993324186908881 + (3480941039648883970894601293724722782185 : Int) * 6124110115173001632499805317872025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G013082P06LogArgument.num = (12093206435226110685373788993324186908881 : Int) ∧ q11EdgeS001G013082P06LogArgument.den = (6124110115173001632499805317872025000000 : Nat) := N3.canonical hInt2 (-1762780313510456616319272141783549566479) (3480941039648883970894601293724722782185) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 133 ≤ 12093206435226110685373788993324186908881 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (12093206435226110685373788993324186908881 : Nat) < 2 ^ (133 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 12093206435226110685373788993324186908881 = 133 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 132 ≤ 6124110115173001632499805317872025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6124110115173001632499805317872025000000 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6124110115173001632499805317872025000000 = 132 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (6124110115173001632499805317872025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (12248220230346003264999610635744050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12093206435226110685373788993324186908881 : Int) * 1 * (12248220230346003264999610635744050000000 : Int) = (12093206435226110685373788993324186908881 : Int) * 6124110115173001632499805317872025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS001G013082P06LogArgument / pow2z (1 : Int)) = N3.frac (12093206435226110685373788993324186908881) (12248220230346003264999610635744050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (12248220230346003264999610635744050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12248220230346003264999610635744049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (12093206435226110685373788993324186908881 : Int) * 3 ≤ (4 : Int) * 12248220230346003264999610635744050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12713261615705681003877075563003639273357 rfl
  have hBridge42 : (q11EdgeS001G013082P06LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (12248220230346003264999610635744050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12248220230346003264999610635744049999999 rfl
  have hInt45 : (2 : Int) * 12248220230346003264999610635744050000000 ≤ (12093206435226110685373788993324186908881 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11783178844986325526122145708484460726643 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G013082P06LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (133 : Int) - 132 = 1 := rfl
  have he : (Nat.log2 q11EdgeS001G013082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G013082P06LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 12093206435226110685373788993324186908881 : Int) - (Nat.log2 6124110115173001632499805317872025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G013082P06LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS001G013082P06LogDown_exact : rdn (q11EdgeS001G013082P06LogArgument / pow2z q11EdgeS001G013082P06LogK) = q11EdgeS001G013082P06LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G013082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G013082P06LogK]
  have hBridge8 : pow2z q11EdgeS001G013082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G013082P06LogArgument = N3.frac (12093206435226110685373788993324186908881) (6124110115173001632499805317872025000000) := rfl
  have hInt10 : (6124110115173001632499805317872025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12248220230346003264999610635744050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12093206435226110685373788993324186908881 : Int) * 1 * (12248220230346003264999610635744050000000 : Int) = (12093206435226110685373788993324186908881 : Int) * 6124110115173001632499805317872025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G013082P06LogArgument / pow2z q11EdgeS001G013082P06LogK) = N3.frac (12093206435226110685373788993324186908881) (12248220230346003264999610635744050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12248220230346003264999610635744050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1085596179899 : Int) * 12248220230346003264999610635744050000000 ≤ (12093206435226110685373788993324186908881 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1388286806723053168477681936567150678656 rfl
  have hInt18 : (12093206435226110685373788993324186908881 : Int) * 1099511627776 < ((1085596179899 : Int)+1) * 12248220230346003264999610635744050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10859933423622950096521928699176899321343 rfl
  have hBridge19 : (rdn (q11EdgeS001G013082P06LogArgument / pow2z q11EdgeS001G013082P06LogK)) = N3.frac (1085596179899) 1099511627776 := root129_rdn_cert (1085596179899 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G013082P06LogDown = N3.frac (1085596179899) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1085596179899 : Int) * 1099511627776 = (1085596179899 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G013082P06LogArgument / pow2z q11EdgeS001G013082P06LogK)) = q11EdgeS001G013082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G013082P06LogUp_exact : rup (q11EdgeS001G013082P06LogArgument / pow2z q11EdgeS001G013082P06LogK) = q11EdgeS001G013082P06LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G013082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G013082P06LogK]
  have hBridge8 : pow2z q11EdgeS001G013082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G013082P06LogArgument = N3.frac (12093206435226110685373788993324186908881) (6124110115173001632499805317872025000000) := rfl
  have hInt10 : (6124110115173001632499805317872025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12248220230346003264999610635744050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12093206435226110685373788993324186908881 : Int) * 1 * (12248220230346003264999610635744050000000 : Int) = (12093206435226110685373788993324186908881 : Int) * 6124110115173001632499805317872025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G013082P06LogArgument / pow2z q11EdgeS001G013082P06LogK) = N3.frac (12093206435226110685373788993324186908881) (12248220230346003264999610635744050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12248220230346003264999610635744050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1085596179900 : Int)-1) * 12248220230346003264999610635744050000000 < (12093206435226110685373788993324186908881 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1388286806723053168477681936567150678655 rfl
  have hInt18 : (12093206435226110685373788993324186908881 : Int) * 1099511627776 ≤ (1085596179900 : Int) * 12248220230346003264999610635744050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10859933423622950096521928699176899321344 rfl
  have hBridge19 : (rup (q11EdgeS001G013082P06LogArgument / pow2z q11EdgeS001G013082P06LogK)) = N3.frac (1085596179900) 1099511627776 := root129_rup_cert (1085596179900 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G013082P06LogUp = N3.frac (271399044975) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1085596179900 : Int) * 274877906944 = (271399044975 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G013082P06LogArgument / pow2z q11EdgeS001G013082P06LogK)) = q11EdgeS001G013082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G013082P06LogY_exact : logCoordinate q11EdgeS001G013082P06LogDown = q11EdgeS001G013082P06LogY := by
  have hBridge1 : q11EdgeS001G013082P06LogDown = N3.frac (1085596179899) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1085596179899 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-13915447877 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G013082P06LogDown - (1 : Rat)) = N3.frac (-13915447877) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1085596179899 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2185107807675 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G013082P06LogDown + (1 : Rat)) = N3.frac (2185107807675) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2185107807675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2185107807675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-13915447877 : Int) * 1099511627776 * (2185107807675 : Int) = (-13915447877 : Int) * 1099511627776 * (2185107807675 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G013082P06LogDown - (1 : Rat)) / (q11EdgeS001G013082P06LogDown + (1 : Rat))) = N3.frac (-13915447877) (2185107807675) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G013082P06LogDown = ((q11EdgeS001G013082P06LogDown - (1 : Rat)) / (q11EdgeS001G013082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G013082P06LogDown = N3.frac (-13915447877) (2185107807675) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G013082P06LogY = N3.frac (-13915447877) (2185107807675) := rfl
  have hInt23 : (2185107807675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2185107807675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-13915447877 : Int) * 2185107807675 = (-13915447877 : Int) * 2185107807675 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G013082P06LogDown = q11EdgeS001G013082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G013082P06LogH0 : Rat := ((63694807553393955579130375480842215204809728239660383968077049469043403812155180106182804215200182302856260829288330187601556 : Rat) / 63693946488046088371567227740299269057692861268405000950073099991800886166590909319729871832679616156011560477352142333984375)
def q11EdgeS001G013082P06LogH1 : Rat := ((4446739971377090476062924709025968669454695584992748608632123855710651602835389909886723687704036389 : Rat) / 13339895301890523569800103172625006302871668815229239123050250891052633694106989487490441741943359375)
def q11EdgeS001G013082P06LogH2 : Rat := ((558790816402471463583773000923765446879884486523577632428636798699362054816 : Rat) / 2793873146152100587146989947185954502330058260099311285038953667575927734375)
def q11EdgeS001G013082P06LogH3 : Rat := ((83594288357519325803109829498501046909799769662829 : Rat) / 585141560720016512847289069666553374305185687109375)
def q11EdgeS001G013082P06LogH4 : Rat := ((1945311118518194452304668 : Rat) / 17507219147594897559320625)
def q11EdgeS001G013082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G013082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G013082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G013082P06LogP1 : Rat := ((193639689617503807129 : Rat) / 4774696131162244788905625)
def q11EdgeS001G013082P06LogP2 : Rat := ((37496329395163211718862037580809231222641 : Rat) / 22797723144935708292751522194800780817085156640625)
def q11EdgeS001G013082P06LogP3 : Rat := ((7260777585875088576357917505774588127941266267297472922007689 : Rat) / 108852200499432490408324283656595629960911360783090050066452740295166015625)
def q11EdgeS001G013082P06LogP4 : Rat := ((1405974718110580746768176829446957629955563021371330388064782632869257047711014881 : Rat) / 519736180593137281940263759972402842969026057736204121677282502248803910160012577434692535400390625)
def q11EdgeS001G013082P06LogP5 : Rat := ((272252508024990264573983713097631972426553159342159710650600325923096370864425603294478493005872886649 : Rat) / 2481582330703094352138982898972698794455566023444350686366484415264969590906139324145319681792712317766684174442291259765625)
def q11EdgeS001G013082P06LogP6 : Rat := ((52718891151546079265984036742886601900961733764893379183398829258949769938096275266326313546969015279981718622594575120721 : Rat) / 11848801553568650914282805654349885258150672665131245746623801272526422490132812618820964154722607746030420695173106560900843573451101779937744140625)
theorem q11EdgeS001G013082P06LogH6_exact : hsum (q11EdgeS001G013082P06LogY ^ 2) 6 0 = q11EdgeS001G013082P06LogH6 := by
  have hBridge1 : q11EdgeS001G013082P06LogY = N3.frac (-13915447877) (2185107807675) := rfl
  have hInt2 : (2185107807675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2185107807675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4774696131162244788905625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-13915447877 : Int) * (-13915447877 : Int) * (4774696131162244788905625 : Int) = (193639689617503807129 : Int) * 2185107807675 * 2185107807675 := rfl
  have hBridge6 : (q11EdgeS001G013082P06LogY * q11EdgeS001G013082P06LogY) = N3.frac (193639689617503807129) (4774696131162244788905625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082P06LogY ^ 2) = (q11EdgeS001G013082P06LogY * q11EdgeS001G013082P06LogY) := pow_two q11EdgeS001G013082P06LogY
  have hBridge8 : (q11EdgeS001G013082P06LogY ^ 2) = N3.frac (193639689617503807129) (4774696131162244788905625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G013082P06LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G013082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G013082P06LogH5_exact : hsum (q11EdgeS001G013082P06LogY ^ 2) 5 1 = q11EdgeS001G013082P06LogH5 := by
  have hBridge1 : q11EdgeS001G013082P06LogY = N3.frac (-13915447877) (2185107807675) := rfl
  have hInt2 : (2185107807675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2185107807675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4774696131162244788905625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-13915447877 : Int) * (-13915447877 : Int) * (4774696131162244788905625 : Int) = (193639689617503807129 : Int) * 2185107807675 * 2185107807675 := rfl
  have hBridge6 : (q11EdgeS001G013082P06LogY * q11EdgeS001G013082P06LogY) = N3.frac (193639689617503807129) (4774696131162244788905625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082P06LogY ^ 2) = (q11EdgeS001G013082P06LogY * q11EdgeS001G013082P06LogY) := pow_two q11EdgeS001G013082P06LogY
  have hBridge8 : (q11EdgeS001G013082P06LogY ^ 2) = N3.frac (193639689617503807129) (4774696131162244788905625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G013082P06LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G013082P06LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4774696131162244788905625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (193639689617503807129 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4774696131162244788905625 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G013082P06LogY ^ 2) * q11EdgeS001G013082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G013082P06LogY ^ 2) * q11EdgeS001G013082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G013082P06LogY ^ 2) * q11EdgeS001G013082P06LogH6)) = q11EdgeS001G013082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G013082P06LogY ^ 2) 5 0 q11EdgeS001G013082P06LogH6 q11EdgeS001G013082P06LogH5 q11EdgeS001G013082P06LogH6_exact hBridge32
theorem q11EdgeS001G013082P06LogH4_exact : hsum (q11EdgeS001G013082P06LogY ^ 2) 4 2 = q11EdgeS001G013082P06LogH4 := by
  have hBridge1 : q11EdgeS001G013082P06LogY = N3.frac (-13915447877) (2185107807675) := rfl
  have hInt2 : (2185107807675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2185107807675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4774696131162244788905625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-13915447877 : Int) * (-13915447877 : Int) * (4774696131162244788905625 : Int) = (193639689617503807129 : Int) * 2185107807675 * 2185107807675 := rfl
  have hBridge6 : (q11EdgeS001G013082P06LogY * q11EdgeS001G013082P06LogY) = N3.frac (193639689617503807129) (4774696131162244788905625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082P06LogY ^ 2) = (q11EdgeS001G013082P06LogY * q11EdgeS001G013082P06LogY) := pow_two q11EdgeS001G013082P06LogY
  have hBridge8 : (q11EdgeS001G013082P06LogY ^ 2) = N3.frac (193639689617503807129) (4774696131162244788905625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G013082P06LogH4 = N3.frac (1945311118518194452304668) (17507219147594897559320625) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G013082P06LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4774696131162244788905625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (52521657442784692677961875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (193639689617503807129 : Int) * (1 : Int) * (52521657442784692677961875 : Int) = (193639689617503807129 : Int) * 4774696131162244788905625 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G013082P06LogY ^ 2) * q11EdgeS001G013082P06LogH5) = N3.frac (193639689617503807129) (52521657442784692677961875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (52521657442784692677961875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (17507219147594897559320625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 52521657442784692677961875 + (193639689617503807129 : Int) * 9) * (17507219147594897559320625 : Int) = (1945311118518194452304668 : Int) * 9 * 52521657442784692677961875 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G013082P06LogY ^ 2) * q11EdgeS001G013082P06LogH5)) = N3.frac (1945311118518194452304668) (17507219147594897559320625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (17507219147594897559320625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (17507219147594897559320625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1945311118518194452304668 : Int) * 17507219147594897559320625 = (1945311118518194452304668 : Int) * 17507219147594897559320625 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G013082P06LogY ^ 2) * q11EdgeS001G013082P06LogH5)) = q11EdgeS001G013082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G013082P06LogY ^ 2) 4 1 q11EdgeS001G013082P06LogH5 q11EdgeS001G013082P06LogH4 q11EdgeS001G013082P06LogH5_exact hBridge32
theorem q11EdgeS001G013082P06LogH3_exact : hsum (q11EdgeS001G013082P06LogY ^ 2) 3 3 = q11EdgeS001G013082P06LogH3 := by
  have hBridge1 : q11EdgeS001G013082P06LogY = N3.frac (-13915447877) (2185107807675) := rfl
  have hInt2 : (2185107807675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2185107807675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4774696131162244788905625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-13915447877 : Int) * (-13915447877 : Int) * (4774696131162244788905625 : Int) = (193639689617503807129 : Int) * 2185107807675 * 2185107807675 := rfl
  have hBridge6 : (q11EdgeS001G013082P06LogY * q11EdgeS001G013082P06LogY) = N3.frac (193639689617503807129) (4774696131162244788905625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082P06LogY ^ 2) = (q11EdgeS001G013082P06LogY * q11EdgeS001G013082P06LogY) := pow_two q11EdgeS001G013082P06LogY
  have hBridge8 : (q11EdgeS001G013082P06LogY ^ 2) = N3.frac (193639689617503807129) (4774696131162244788905625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G013082P06LogH3 = N3.frac (83594288357519325803109829498501046909799769662829) (585141560720016512847289069666553374305185687109375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G013082P06LogH4 = N3.frac (1945311118518194452304668) (17507219147594897559320625) := rfl
  have hInt19 : (4774696131162244788905625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (17507219147594897559320625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (83591651531430930406755581380936196329312241015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (193639689617503807129 : Int) * (1945311118518194452304668 : Int) * (83591651531430930406755581380936196329312241015625 : Int) = (376689441199342336321159652121511498218378172 : Int) * 4774696131162244788905625 * 17507219147594897559320625 := rfl
  have hBridge23 : ((q11EdgeS001G013082P06LogY ^ 2) * q11EdgeS001G013082P06LogH4) = N3.frac (376689441199342336321159652121511498218378172) (83591651531430930406755581380936196329312241015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (83591651531430930406755581380936196329312241015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (585141560720016512847289069666553374305185687109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 83591651531430930406755581380936196329312241015625 + (376689441199342336321159652121511498218378172 : Int) * 7) * (585141560720016512847289069666553374305185687109375 : Int) = (83594288357519325803109829498501046909799769662829 : Int) * 7 * 83591651531430930406755581380936196329312241015625 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G013082P06LogY ^ 2) * q11EdgeS001G013082P06LogH4)) = N3.frac (83594288357519325803109829498501046909799769662829) (585141560720016512847289069666553374305185687109375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (585141560720016512847289069666553374305185687109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (585141560720016512847289069666553374305185687109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (83594288357519325803109829498501046909799769662829 : Int) * 585141560720016512847289069666553374305185687109375 = (83594288357519325803109829498501046909799769662829 : Int) * 585141560720016512847289069666553374305185687109375 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G013082P06LogY ^ 2) * q11EdgeS001G013082P06LogH4)) = q11EdgeS001G013082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G013082P06LogY ^ 2) 3 2 q11EdgeS001G013082P06LogH4 q11EdgeS001G013082P06LogH3 q11EdgeS001G013082P06LogH4_exact hBridge32
theorem q11EdgeS001G013082P06LogH2_exact : hsum (q11EdgeS001G013082P06LogY ^ 2) 2 4 = q11EdgeS001G013082P06LogH2 := by
  have hBridge1 : q11EdgeS001G013082P06LogY = N3.frac (-13915447877) (2185107807675) := rfl
  have hInt2 : (2185107807675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2185107807675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4774696131162244788905625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-13915447877 : Int) * (-13915447877 : Int) * (4774696131162244788905625 : Int) = (193639689617503807129 : Int) * 2185107807675 * 2185107807675 := rfl
  have hBridge6 : (q11EdgeS001G013082P06LogY * q11EdgeS001G013082P06LogY) = N3.frac (193639689617503807129) (4774696131162244788905625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082P06LogY ^ 2) = (q11EdgeS001G013082P06LogY * q11EdgeS001G013082P06LogY) := pow_two q11EdgeS001G013082P06LogY
  have hBridge8 : (q11EdgeS001G013082P06LogY ^ 2) = N3.frac (193639689617503807129) (4774696131162244788905625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G013082P06LogH2 = N3.frac (558790816402471463583773000923765446879884486523577632428636798699362054816) (2793873146152100587146989947185954502330058260099311285038953667575927734375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G013082P06LogH3 = N3.frac (83594288357519325803109829498501046909799769662829) (585141560720016512847289069666553374305185687109375) := rfl
  have hInt19 : (4774696131162244788905625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (585141560720016512847289069666553374305185687109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2793873146152100587146989947185954502330058260099311285038953667575927734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (193639689617503807129 : Int) * (83594288357519325803109829498501046909799769662829 : Int) * (2793873146152100587146989947185954502330058260099311285038953667575927734375 : Int) = (16187172051346154375011486574546413872834503715375420846065184176507941 : Int) * 4774696131162244788905625 * 585141560720016512847289069666553374305185687109375 := rfl
  have hBridge23 : ((q11EdgeS001G013082P06LogY ^ 2) * q11EdgeS001G013082P06LogH3) = N3.frac (16187172051346154375011486574546413872834503715375420846065184176507941) (2793873146152100587146989947185954502330058260099311285038953667575927734375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2793873146152100587146989947185954502330058260099311285038953667575927734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2793873146152100587146989947185954502330058260099311285038953667575927734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2793873146152100587146989947185954502330058260099311285038953667575927734375 + (16187172051346154375011486574546413872834503715375420846065184176507941 : Int) * 5) * (2793873146152100587146989947185954502330058260099311285038953667575927734375 : Int) = (558790816402471463583773000923765446879884486523577632428636798699362054816 : Int) * 5 * 2793873146152100587146989947185954502330058260099311285038953667575927734375 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G013082P06LogY ^ 2) * q11EdgeS001G013082P06LogH3)) = N3.frac (558790816402471463583773000923765446879884486523577632428636798699362054816) (2793873146152100587146989947185954502330058260099311285038953667575927734375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2793873146152100587146989947185954502330058260099311285038953667575927734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2793873146152100587146989947185954502330058260099311285038953667575927734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (558790816402471463583773000923765446879884486523577632428636798699362054816 : Int) * 2793873146152100587146989947185954502330058260099311285038953667575927734375 = (558790816402471463583773000923765446879884486523577632428636798699362054816 : Int) * 2793873146152100587146989947185954502330058260099311285038953667575927734375 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G013082P06LogY ^ 2) * q11EdgeS001G013082P06LogH3)) = q11EdgeS001G013082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G013082P06LogY ^ 2) 2 3 q11EdgeS001G013082P06LogH3 q11EdgeS001G013082P06LogH2 q11EdgeS001G013082P06LogH3_exact hBridge32
theorem q11EdgeS001G013082P06LogH1_exact : hsum (q11EdgeS001G013082P06LogY ^ 2) 1 5 = q11EdgeS001G013082P06LogH1 := by
  have hBridge1 : q11EdgeS001G013082P06LogY = N3.frac (-13915447877) (2185107807675) := rfl
  have hInt2 : (2185107807675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2185107807675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4774696131162244788905625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-13915447877 : Int) * (-13915447877 : Int) * (4774696131162244788905625 : Int) = (193639689617503807129 : Int) * 2185107807675 * 2185107807675 := rfl
  have hBridge6 : (q11EdgeS001G013082P06LogY * q11EdgeS001G013082P06LogY) = N3.frac (193639689617503807129) (4774696131162244788905625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082P06LogY ^ 2) = (q11EdgeS001G013082P06LogY * q11EdgeS001G013082P06LogY) := pow_two q11EdgeS001G013082P06LogY
  have hBridge8 : (q11EdgeS001G013082P06LogY ^ 2) = N3.frac (193639689617503807129) (4774696131162244788905625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G013082P06LogH1 = N3.frac (4446739971377090476062924709025968669454695584992748608632123855710651602835389909886723687704036389) (13339895301890523569800103172625006302871668815229239123050250891052633694106989487490441741943359375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G013082P06LogH2 = N3.frac (558790816402471463583773000923765446879884486523577632428636798699362054816) (2793873146152100587146989947185954502330058260099311285038953667575927734375) := rfl
  have hInt19 : (4774696131162244788905625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2793873146152100587146989947185954502330058260099311285038953667575927734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13339895301890523569800103172625006302871668815229239123050250891052633694106989487490441741943359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (193639689617503807129 : Int) * (558790816402471463583773000923765446879884486523577632428636798699362054816 : Int) * (13339895301890523569800103172625006302871668815229239123050250891052633694106989487490441741943359375 : Int) = (108204080249286129556984817633235164139313249668900948706892026440371466393414056576440389583264 : Int) * 4774696131162244788905625 * 2793873146152100587146989947185954502330058260099311285038953667575927734375 := rfl
  have hBridge23 : ((q11EdgeS001G013082P06LogY ^ 2) * q11EdgeS001G013082P06LogH2) = N3.frac (108204080249286129556984817633235164139313249668900948706892026440371466393414056576440389583264) (13339895301890523569800103172625006302871668815229239123050250891052633694106989487490441741943359375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13339895301890523569800103172625006302871668815229239123050250891052633694106989487490441741943359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (13339895301890523569800103172625006302871668815229239123050250891052633694106989487490441741943359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13339895301890523569800103172625006302871668815229239123050250891052633694106989487490441741943359375 + (108204080249286129556984817633235164139313249668900948706892026440371466393414056576440389583264 : Int) * 3) * (13339895301890523569800103172625006302871668815229239123050250891052633694106989487490441741943359375 : Int) = (4446739971377090476062924709025968669454695584992748608632123855710651602835389909886723687704036389 : Int) * 3 * 13339895301890523569800103172625006302871668815229239123050250891052633694106989487490441741943359375 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G013082P06LogY ^ 2) * q11EdgeS001G013082P06LogH2)) = N3.frac (4446739971377090476062924709025968669454695584992748608632123855710651602835389909886723687704036389) (13339895301890523569800103172625006302871668815229239123050250891052633694106989487490441741943359375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (13339895301890523569800103172625006302871668815229239123050250891052633694106989487490441741943359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13339895301890523569800103172625006302871668815229239123050250891052633694106989487490441741943359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4446739971377090476062924709025968669454695584992748608632123855710651602835389909886723687704036389 : Int) * 13339895301890523569800103172625006302871668815229239123050250891052633694106989487490441741943359375 = (4446739971377090476062924709025968669454695584992748608632123855710651602835389909886723687704036389 : Int) * 13339895301890523569800103172625006302871668815229239123050250891052633694106989487490441741943359375 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G013082P06LogY ^ 2) * q11EdgeS001G013082P06LogH2)) = q11EdgeS001G013082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G013082P06LogY ^ 2) 1 4 q11EdgeS001G013082P06LogH2 q11EdgeS001G013082P06LogH1 q11EdgeS001G013082P06LogH2_exact hBridge32
theorem q11EdgeS001G013082P06LogH0_exact : hsum (q11EdgeS001G013082P06LogY ^ 2) 0 6 = q11EdgeS001G013082P06LogH0 := by
  have hBridge1 : q11EdgeS001G013082P06LogY = N3.frac (-13915447877) (2185107807675) := rfl
  have hInt2 : (2185107807675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2185107807675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4774696131162244788905625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-13915447877 : Int) * (-13915447877 : Int) * (4774696131162244788905625 : Int) = (193639689617503807129 : Int) * 2185107807675 * 2185107807675 := rfl
  have hBridge6 : (q11EdgeS001G013082P06LogY * q11EdgeS001G013082P06LogY) = N3.frac (193639689617503807129) (4774696131162244788905625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082P06LogY ^ 2) = (q11EdgeS001G013082P06LogY * q11EdgeS001G013082P06LogY) := pow_two q11EdgeS001G013082P06LogY
  have hBridge8 : (q11EdgeS001G013082P06LogY ^ 2) = N3.frac (193639689617503807129) (4774696131162244788905625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G013082P06LogH0 = N3.frac (63694807553393955579130375480842215204809728239660383968077049469043403812155180106182804215200182302856260829288330187601556) (63693946488046088371567227740299269057692861268405000950073099991800886166590909319729871832679616156011560477352142333984375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G013082P06LogH1 = N3.frac (4446739971377090476062924709025968669454695584992748608632123855710651602835389909886723687704036389) (13339895301890523569800103172625006302871668815229239123050250891052633694106989487490441741943359375) := rfl
  have hInt19 : (4774696131162244788905625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (13339895301890523569800103172625006302871668815229239123050250891052633694106989487490441741943359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (63693946488046088371567227740299269057692861268405000950073099991800886166590909319729871832679616156011560477352142333984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (193639689617503807129 : Int) * (4446739971377090476062924709025968669454695584992748608632123855710651602835389909886723687704036389 : Int) * (63693946488046088371567227740299269057692861268405000950073099991800886166590909319729871832679616156011560477352142333984375 : Int) = (861065347867207563147740542946147116866971255383018003949477242517645564270786452932382520566146844700351936187853617181 : Int) * 4774696131162244788905625 * 13339895301890523569800103172625006302871668815229239123050250891052633694106989487490441741943359375 := rfl
  have hBridge23 : ((q11EdgeS001G013082P06LogY ^ 2) * q11EdgeS001G013082P06LogH1) = N3.frac (861065347867207563147740542946147116866971255383018003949477242517645564270786452932382520566146844700351936187853617181) (63693946488046088371567227740299269057692861268405000950073099991800886166590909319729871832679616156011560477352142333984375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (63693946488046088371567227740299269057692861268405000950073099991800886166590909319729871832679616156011560477352142333984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (63693946488046088371567227740299269057692861268405000950073099991800886166590909319729871832679616156011560477352142333984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 63693946488046088371567227740299269057692861268405000950073099991800886166590909319729871832679616156011560477352142333984375 + (861065347867207563147740542946147116866971255383018003949477242517645564270786452932382520566146844700351936187853617181 : Int) * 1) * (63693946488046088371567227740299269057692861268405000950073099991800886166590909319729871832679616156011560477352142333984375 : Int) = (63694807553393955579130375480842215204809728239660383968077049469043403812155180106182804215200182302856260829288330187601556 : Int) * 1 * 63693946488046088371567227740299269057692861268405000950073099991800886166590909319729871832679616156011560477352142333984375 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G013082P06LogY ^ 2) * q11EdgeS001G013082P06LogH1)) = N3.frac (63694807553393955579130375480842215204809728239660383968077049469043403812155180106182804215200182302856260829288330187601556) (63693946488046088371567227740299269057692861268405000950073099991800886166590909319729871832679616156011560477352142333984375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (63693946488046088371567227740299269057692861268405000950073099991800886166590909319729871832679616156011560477352142333984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (63693946488046088371567227740299269057692861268405000950073099991800886166590909319729871832679616156011560477352142333984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (63694807553393955579130375480842215204809728239660383968077049469043403812155180106182804215200182302856260829288330187601556 : Int) * 63693946488046088371567227740299269057692861268405000950073099991800886166590909319729871832679616156011560477352142333984375 = (63694807553393955579130375480842215204809728239660383968077049469043403812155180106182804215200182302856260829288330187601556 : Int) * 63693946488046088371567227740299269057692861268405000950073099991800886166590909319729871832679616156011560477352142333984375 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G013082P06LogY ^ 2) * q11EdgeS001G013082P06LogH1)) = q11EdgeS001G013082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G013082P06LogY ^ 2) 0 5 q11EdgeS001G013082P06LogH1 q11EdgeS001G013082P06LogH0 q11EdgeS001G013082P06LogH1_exact hBridge32
theorem q11EdgeS001G013082P06LogP0_exact : (q11EdgeS001G013082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G013082P06LogP0 := by
  have hBridge1 : q11EdgeS001G013082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G013082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G013082P06LogP1_exact : (q11EdgeS001G013082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G013082P06LogP1 := by
  have hBridge1 : q11EdgeS001G013082P06LogP1 = N3.frac (193639689617503807129) (4774696131162244788905625) := rfl
  have hBridge2 : q11EdgeS001G013082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G013082P06LogY = N3.frac (-13915447877) (2185107807675) := rfl
  have hInt4 : (2185107807675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2185107807675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4774696131162244788905625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-13915447877 : Int) * (-13915447877 : Int) * (4774696131162244788905625 : Int) = (193639689617503807129 : Int) * 2185107807675 * 2185107807675 := rfl
  have hBridge8 : (q11EdgeS001G013082P06LogY * q11EdgeS001G013082P06LogY) = N3.frac (193639689617503807129) (4774696131162244788905625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G013082P06LogY ^ 2) = (q11EdgeS001G013082P06LogY * q11EdgeS001G013082P06LogY) := pow_two q11EdgeS001G013082P06LogY
  have hBridge10 : (q11EdgeS001G013082P06LogY ^ 2) = N3.frac (193639689617503807129) (4774696131162244788905625) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4774696131162244788905625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4774696131162244788905625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (193639689617503807129 : Int) * (4774696131162244788905625 : Int) = (193639689617503807129 : Int) * 1 * 4774696131162244788905625 := rfl
  have hBridge15 : (q11EdgeS001G013082P06LogP0 * (q11EdgeS001G013082P06LogY ^ 2)) = N3.frac (193639689617503807129) (4774696131162244788905625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4774696131162244788905625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4774696131162244788905625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (193639689617503807129 : Int) * 4774696131162244788905625 = (193639689617503807129 : Int) * 4774696131162244788905625 := rfl
  have hBridge19 : (q11EdgeS001G013082P06LogP0 * (q11EdgeS001G013082P06LogY ^ 2)) = q11EdgeS001G013082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G013082P06LogY ^ 2) 0 q11EdgeS001G013082P06LogP0 q11EdgeS001G013082P06LogP1 q11EdgeS001G013082P06LogP0_exact hBridge19
theorem q11EdgeS001G013082P06LogP2_exact : (q11EdgeS001G013082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G013082P06LogP2 := by
  have hBridge1 : q11EdgeS001G013082P06LogP2 = N3.frac (37496329395163211718862037580809231222641) (22797723144935708292751522194800780817085156640625) := rfl
  have hBridge2 : q11EdgeS001G013082P06LogP1 = N3.frac (193639689617503807129) (4774696131162244788905625) := rfl
  have hBridge3 : q11EdgeS001G013082P06LogY = N3.frac (-13915447877) (2185107807675) := rfl
  have hInt4 : (2185107807675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2185107807675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4774696131162244788905625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-13915447877 : Int) * (-13915447877 : Int) * (4774696131162244788905625 : Int) = (193639689617503807129 : Int) * 2185107807675 * 2185107807675 := rfl
  have hBridge8 : (q11EdgeS001G013082P06LogY * q11EdgeS001G013082P06LogY) = N3.frac (193639689617503807129) (4774696131162244788905625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G013082P06LogY ^ 2) = (q11EdgeS001G013082P06LogY * q11EdgeS001G013082P06LogY) := pow_two q11EdgeS001G013082P06LogY
  have hBridge10 : (q11EdgeS001G013082P06LogY ^ 2) = N3.frac (193639689617503807129) (4774696131162244788905625) := hBridge9.trans hBridge8
  have hInt11 : (4774696131162244788905625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4774696131162244788905625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (22797723144935708292751522194800780817085156640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (193639689617503807129 : Int) * (193639689617503807129 : Int) * (22797723144935708292751522194800780817085156640625 : Int) = (37496329395163211718862037580809231222641 : Int) * 4774696131162244788905625 * 4774696131162244788905625 := rfl
  have hBridge15 : (q11EdgeS001G013082P06LogP1 * (q11EdgeS001G013082P06LogY ^ 2)) = N3.frac (37496329395163211718862037580809231222641) (22797723144935708292751522194800780817085156640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (22797723144935708292751522194800780817085156640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (22797723144935708292751522194800780817085156640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (37496329395163211718862037580809231222641 : Int) * 22797723144935708292751522194800780817085156640625 = (37496329395163211718862037580809231222641 : Int) * 22797723144935708292751522194800780817085156640625 := rfl
  have hBridge19 : (q11EdgeS001G013082P06LogP1 * (q11EdgeS001G013082P06LogY ^ 2)) = q11EdgeS001G013082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G013082P06LogY ^ 2) 1 q11EdgeS001G013082P06LogP1 q11EdgeS001G013082P06LogP2 q11EdgeS001G013082P06LogP1_exact hBridge19
theorem q11EdgeS001G013082P06LogP3_exact : (q11EdgeS001G013082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G013082P06LogP3 := by
  have hBridge1 : q11EdgeS001G013082P06LogP3 = N3.frac (7260777585875088576357917505774588127941266267297472922007689) (108852200499432490408324283656595629960911360783090050066452740295166015625) := rfl
  have hBridge2 : q11EdgeS001G013082P06LogP2 = N3.frac (37496329395163211718862037580809231222641) (22797723144935708292751522194800780817085156640625) := rfl
  have hBridge3 : q11EdgeS001G013082P06LogY = N3.frac (-13915447877) (2185107807675) := rfl
  have hInt4 : (2185107807675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2185107807675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4774696131162244788905625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-13915447877 : Int) * (-13915447877 : Int) * (4774696131162244788905625 : Int) = (193639689617503807129 : Int) * 2185107807675 * 2185107807675 := rfl
  have hBridge8 : (q11EdgeS001G013082P06LogY * q11EdgeS001G013082P06LogY) = N3.frac (193639689617503807129) (4774696131162244788905625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G013082P06LogY ^ 2) = (q11EdgeS001G013082P06LogY * q11EdgeS001G013082P06LogY) := pow_two q11EdgeS001G013082P06LogY
  have hBridge10 : (q11EdgeS001G013082P06LogY ^ 2) = N3.frac (193639689617503807129) (4774696131162244788905625) := hBridge9.trans hBridge8
  have hInt11 : (22797723144935708292751522194800780817085156640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4774696131162244788905625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (108852200499432490408324283656595629960911360783090050066452740295166015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (37496329395163211718862037580809231222641 : Int) * (193639689617503807129 : Int) * (108852200499432490408324283656595629960911360783090050066452740295166015625 : Int) = (7260777585875088576357917505774588127941266267297472922007689 : Int) * 22797723144935708292751522194800780817085156640625 * 4774696131162244788905625 := rfl
  have hBridge15 : (q11EdgeS001G013082P06LogP2 * (q11EdgeS001G013082P06LogY ^ 2)) = N3.frac (7260777585875088576357917505774588127941266267297472922007689) (108852200499432490408324283656595629960911360783090050066452740295166015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (108852200499432490408324283656595629960911360783090050066452740295166015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (108852200499432490408324283656595629960911360783090050066452740295166015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7260777585875088576357917505774588127941266267297472922007689 : Int) * 108852200499432490408324283656595629960911360783090050066452740295166015625 = (7260777585875088576357917505774588127941266267297472922007689 : Int) * 108852200499432490408324283656595629960911360783090050066452740295166015625 := rfl
  have hBridge19 : (q11EdgeS001G013082P06LogP2 * (q11EdgeS001G013082P06LogY ^ 2)) = q11EdgeS001G013082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G013082P06LogY ^ 2) 2 q11EdgeS001G013082P06LogP2 q11EdgeS001G013082P06LogP3 q11EdgeS001G013082P06LogP2_exact hBridge19
theorem q11EdgeS001G013082P06LogP4_exact : (q11EdgeS001G013082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G013082P06LogP4 := by
  have hBridge1 : q11EdgeS001G013082P06LogP4 = N3.frac (1405974718110580746768176829446957629955563021371330388064782632869257047711014881) (519736180593137281940263759972402842969026057736204121677282502248803910160012577434692535400390625) := rfl
  have hBridge2 : q11EdgeS001G013082P06LogP3 = N3.frac (7260777585875088576357917505774588127941266267297472922007689) (108852200499432490408324283656595629960911360783090050066452740295166015625) := rfl
  have hBridge3 : q11EdgeS001G013082P06LogY = N3.frac (-13915447877) (2185107807675) := rfl
  have hInt4 : (2185107807675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2185107807675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4774696131162244788905625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-13915447877 : Int) * (-13915447877 : Int) * (4774696131162244788905625 : Int) = (193639689617503807129 : Int) * 2185107807675 * 2185107807675 := rfl
  have hBridge8 : (q11EdgeS001G013082P06LogY * q11EdgeS001G013082P06LogY) = N3.frac (193639689617503807129) (4774696131162244788905625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G013082P06LogY ^ 2) = (q11EdgeS001G013082P06LogY * q11EdgeS001G013082P06LogY) := pow_two q11EdgeS001G013082P06LogY
  have hBridge10 : (q11EdgeS001G013082P06LogY ^ 2) = N3.frac (193639689617503807129) (4774696131162244788905625) := hBridge9.trans hBridge8
  have hInt11 : (108852200499432490408324283656595629960911360783090050066452740295166015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4774696131162244788905625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (519736180593137281940263759972402842969026057736204121677282502248803910160012577434692535400390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7260777585875088576357917505774588127941266267297472922007689 : Int) * (193639689617503807129 : Int) * (519736180593137281940263759972402842969026057736204121677282502248803910160012577434692535400390625 : Int) = (1405974718110580746768176829446957629955563021371330388064782632869257047711014881 : Int) * 108852200499432490408324283656595629960911360783090050066452740295166015625 * 4774696131162244788905625 := rfl
  have hBridge15 : (q11EdgeS001G013082P06LogP3 * (q11EdgeS001G013082P06LogY ^ 2)) = N3.frac (1405974718110580746768176829446957629955563021371330388064782632869257047711014881) (519736180593137281940263759972402842969026057736204121677282502248803910160012577434692535400390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (519736180593137281940263759972402842969026057736204121677282502248803910160012577434692535400390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (519736180593137281940263759972402842969026057736204121677282502248803910160012577434692535400390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1405974718110580746768176829446957629955563021371330388064782632869257047711014881 : Int) * 519736180593137281940263759972402842969026057736204121677282502248803910160012577434692535400390625 = (1405974718110580746768176829446957629955563021371330388064782632869257047711014881 : Int) * 519736180593137281940263759972402842969026057736204121677282502248803910160012577434692535400390625 := rfl
  have hBridge19 : (q11EdgeS001G013082P06LogP3 * (q11EdgeS001G013082P06LogY ^ 2)) = q11EdgeS001G013082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G013082P06LogY ^ 2) 3 q11EdgeS001G013082P06LogP3 q11EdgeS001G013082P06LogP4 q11EdgeS001G013082P06LogP3_exact hBridge19
theorem q11EdgeS001G013082P06LogP5_exact : (q11EdgeS001G013082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G013082P06LogP5 := by
  have hBridge1 : q11EdgeS001G013082P06LogP5 = N3.frac (272252508024990264573983713097631972426553159342159710650600325923096370864425603294478493005872886649) (2481582330703094352138982898972698794455566023444350686366484415264969590906139324145319681792712317766684174442291259765625) := rfl
  have hBridge2 : q11EdgeS001G013082P06LogP4 = N3.frac (1405974718110580746768176829446957629955563021371330388064782632869257047711014881) (519736180593137281940263759972402842969026057736204121677282502248803910160012577434692535400390625) := rfl
  have hBridge3 : q11EdgeS001G013082P06LogY = N3.frac (-13915447877) (2185107807675) := rfl
  have hInt4 : (2185107807675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2185107807675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4774696131162244788905625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-13915447877 : Int) * (-13915447877 : Int) * (4774696131162244788905625 : Int) = (193639689617503807129 : Int) * 2185107807675 * 2185107807675 := rfl
  have hBridge8 : (q11EdgeS001G013082P06LogY * q11EdgeS001G013082P06LogY) = N3.frac (193639689617503807129) (4774696131162244788905625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G013082P06LogY ^ 2) = (q11EdgeS001G013082P06LogY * q11EdgeS001G013082P06LogY) := pow_two q11EdgeS001G013082P06LogY
  have hBridge10 : (q11EdgeS001G013082P06LogY ^ 2) = N3.frac (193639689617503807129) (4774696131162244788905625) := hBridge9.trans hBridge8
  have hInt11 : (519736180593137281940263759972402842969026057736204121677282502248803910160012577434692535400390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4774696131162244788905625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2481582330703094352138982898972698794455566023444350686366484415264969590906139324145319681792712317766684174442291259765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1405974718110580746768176829446957629955563021371330388064782632869257047711014881 : Int) * (193639689617503807129 : Int) * (2481582330703094352138982898972698794455566023444350686366484415264969590906139324145319681792712317766684174442291259765625 : Int) = (272252508024990264573983713097631972426553159342159710650600325923096370864425603294478493005872886649 : Int) * 519736180593137281940263759972402842969026057736204121677282502248803910160012577434692535400390625 * 4774696131162244788905625 := rfl
  have hBridge15 : (q11EdgeS001G013082P06LogP4 * (q11EdgeS001G013082P06LogY ^ 2)) = N3.frac (272252508024990264573983713097631972426553159342159710650600325923096370864425603294478493005872886649) (2481582330703094352138982898972698794455566023444350686366484415264969590906139324145319681792712317766684174442291259765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2481582330703094352138982898972698794455566023444350686366484415264969590906139324145319681792712317766684174442291259765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2481582330703094352138982898972698794455566023444350686366484415264969590906139324145319681792712317766684174442291259765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (272252508024990264573983713097631972426553159342159710650600325923096370864425603294478493005872886649 : Int) * 2481582330703094352138982898972698794455566023444350686366484415264969590906139324145319681792712317766684174442291259765625 = (272252508024990264573983713097631972426553159342159710650600325923096370864425603294478493005872886649 : Int) * 2481582330703094352138982898972698794455566023444350686366484415264969590906139324145319681792712317766684174442291259765625 := rfl
  have hBridge19 : (q11EdgeS001G013082P06LogP4 * (q11EdgeS001G013082P06LogY ^ 2)) = q11EdgeS001G013082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G013082P06LogY ^ 2) 4 q11EdgeS001G013082P06LogP4 q11EdgeS001G013082P06LogP5 q11EdgeS001G013082P06LogP4_exact hBridge19
theorem q11EdgeS001G013082P06LogP6_exact : (q11EdgeS001G013082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G013082P06LogP6 := by
  have hBridge1 : q11EdgeS001G013082P06LogP6 = N3.frac (52718891151546079265984036742886601900961733764893379183398829258949769938096275266326313546969015279981718622594575120721) (11848801553568650914282805654349885258150672665131245746623801272526422490132812618820964154722607746030420695173106560900843573451101779937744140625) := rfl
  have hBridge2 : q11EdgeS001G013082P06LogP5 = N3.frac (272252508024990264573983713097631972426553159342159710650600325923096370864425603294478493005872886649) (2481582330703094352138982898972698794455566023444350686366484415264969590906139324145319681792712317766684174442291259765625) := rfl
  have hBridge3 : q11EdgeS001G013082P06LogY = N3.frac (-13915447877) (2185107807675) := rfl
  have hInt4 : (2185107807675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2185107807675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4774696131162244788905625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-13915447877 : Int) * (-13915447877 : Int) * (4774696131162244788905625 : Int) = (193639689617503807129 : Int) * 2185107807675 * 2185107807675 := rfl
  have hBridge8 : (q11EdgeS001G013082P06LogY * q11EdgeS001G013082P06LogY) = N3.frac (193639689617503807129) (4774696131162244788905625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G013082P06LogY ^ 2) = (q11EdgeS001G013082P06LogY * q11EdgeS001G013082P06LogY) := pow_two q11EdgeS001G013082P06LogY
  have hBridge10 : (q11EdgeS001G013082P06LogY ^ 2) = N3.frac (193639689617503807129) (4774696131162244788905625) := hBridge9.trans hBridge8
  have hInt11 : (2481582330703094352138982898972698794455566023444350686366484415264969590906139324145319681792712317766684174442291259765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4774696131162244788905625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11848801553568650914282805654349885258150672665131245746623801272526422490132812618820964154722607746030420695173106560900843573451101779937744140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (272252508024990264573983713097631972426553159342159710650600325923096370864425603294478493005872886649 : Int) * (193639689617503807129 : Int) * (11848801553568650914282805654349885258150672665131245746623801272526422490132812618820964154722607746030420695173106560900843573451101779937744140625 : Int) = (52718891151546079265984036742886601900961733764893379183398829258949769938096275266326313546969015279981718622594575120721 : Int) * 2481582330703094352138982898972698794455566023444350686366484415264969590906139324145319681792712317766684174442291259765625 * 4774696131162244788905625 := rfl
  have hBridge15 : (q11EdgeS001G013082P06LogP5 * (q11EdgeS001G013082P06LogY ^ 2)) = N3.frac (52718891151546079265984036742886601900961733764893379183398829258949769938096275266326313546969015279981718622594575120721) (11848801553568650914282805654349885258150672665131245746623801272526422490132812618820964154722607746030420695173106560900843573451101779937744140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11848801553568650914282805654349885258150672665131245746623801272526422490132812618820964154722607746030420695173106560900843573451101779937744140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11848801553568650914282805654349885258150672665131245746623801272526422490132812618820964154722607746030420695173106560900843573451101779937744140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (52718891151546079265984036742886601900961733764893379183398829258949769938096275266326313546969015279981718622594575120721 : Int) * 11848801553568650914282805654349885258150672665131245746623801272526422490132812618820964154722607746030420695173106560900843573451101779937744140625 = (52718891151546079265984036742886601900961733764893379183398829258949769938096275266326313546969015279981718622594575120721 : Int) * 11848801553568650914282805654349885258150672665131245746623801272526422490132812618820964154722607746030420695173106560900843573451101779937744140625 := rfl
  have hBridge19 : (q11EdgeS001G013082P06LogP5 * (q11EdgeS001G013082P06LogY ^ 2)) = q11EdgeS001G013082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G013082P06LogY ^ 2) 5 q11EdgeS001G013082P06LogP5 q11EdgeS001G013082P06LogP6 q11EdgeS001G013082P06LogP5_exact hBridge19
def q11EdgeS001G013082P06LogPositive : QI := ⟨((748119129679 : Rat) / 1099511627776), ((748119129681 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G013082P06LogPositive_exact : logPos q11EdgeS001G013082P06LogArgument q11EdgeS001G013082P06LogK = q11EdgeS001G013082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G013082P06LogArgument q11EdgeS001G013082P06LogK q11EdgeS001G013082P06LogDown q11EdgeS001G013082P06LogUp q11EdgeS001G013082P06LogY q11EdgeS001G013082P06LogH0 q11EdgeS001G013082P06LogP6 q11EdgeS001G013082P06LogPositive
    q11EdgeS001G013082P06LogDown_exact q11EdgeS001G013082P06LogUp_exact q11EdgeS001G013082P06LogY_exact q11EdgeS001G013082P06LogH0_exact q11EdgeS001G013082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G013082P06LogDown = N3.frac (1085596179899) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G013082P06LogUp = N3.frac (271399044975) (274877906944) := rfl
  have hBridge6 : q11EdgeS001G013082P06LogY = N3.frac (-13915447877) (2185107807675) := rfl
  have hBridge7 : q11EdgeS001G013082P06LogH0 = N3.frac (63694807553393955579130375480842215204809728239660383968077049469043403812155180106182804215200182302856260829288330187601556) (63693946488046088371567227740299269057692861268405000950073099991800886166590909319729871832679616156011560477352142333984375) := rfl
  have hBridge8 : q11EdgeS001G013082P06LogP6 = N3.frac (52718891151546079265984036742886601900961733764893379183398829258949769938096275266326313546969015279981718622594575120721) (11848801553568650914282805654349885258150672665131245746623801272526422490132812618820964154722607746030420695173106560900843573451101779937744140625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1085596179899 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1085596179898 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G013082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2185107807675 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2185107807674 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-13915447877 : Int) * 1 < (0 : Int) * 2185107807675 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13915447876 rfl
  have hBridge16 : q11EdgeS001G013082P06LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G013082P06LogY) = N3.frac (13915447877) (2185107807675) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-13915447877) (2185107807675))
  have hInt18 : (2185107807675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (63693946488046088371567227740299269057692861268405000950073099991800886166590909319729871832679616156011560477352142333984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (139178139772663153755954575811482780059060211179702371370020523654075094846601696692219665863515290479322931686622616224377155303955078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-13915447877 : Int) * (63694807553393955579130375480842215204809728239660383968077049469043403812155180106182804215200182302856260829288330187601556 : Int) * (139178139772663153755954575811482780059060211179702371370020523654075094846601696692219665863515290479322931686622616224377155303955078125 : Int) = (-886341774544799483308242088991098657743746653021529037289582613806424010798708507803134137490314027956294125793078553729935084162096612 : Int) * 2185107807675 * 63693946488046088371567227740299269057692861268405000950073099991800886166590909319729871832679616156011560477352142333984375 := rfl
  have hBridge22 : (q11EdgeS001G013082P06LogY * q11EdgeS001G013082P06LogH0) = N3.frac (-886341774544799483308242088991098657743746653021529037289582613806424010798708507803134137490314027956294125793078553729935084162096612) (139178139772663153755954575811482780059060211179702371370020523654075094846601696692219665863515290479322931686622616224377155303955078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (139178139772663153755954575811482780059060211179702371370020523654075094846601696692219665863515290479322931686622616224377155303955078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (139178139772663153755954575811482780059060211179702371370020523654075094846601696692219665863515290479322931686622616224377155303955078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-886341774544799483308242088991098657743746653021529037289582613806424010798708507803134137490314027956294125793078553729935084162096612 : Int) * (139178139772663153755954575811482780059060211179702371370020523654075094846601696692219665863515290479322931686622616224377155303955078125 : Int) = (-1772683549089598966616484177982197315487493306043058074579165227612848021597417015606268274980628055912588251586157107459870168324193224 : Int) * 1 * 139178139772663153755954575811482780059060211179702371370020523654075094846601696692219665863515290479322931686622616224377155303955078125 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G013082P06LogY * q11EdgeS001G013082P06LogH0)) = N3.frac (-1772683549089598966616484177982197315487493306043058074579165227612848021597417015606268274980628055912588251586157107459870168324193224) (139178139772663153755954575811482780059060211179702371370020523654075094846601696692219665863515290479322931686622616224377155303955078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2185107807675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (11848801553568650914282805654349885258150672665131245746623801272526422490132812618820964154722607746030420695173106560900843573451101779937744140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (25890908786294528871915885808324571603825417772131485809546802931585086255924924501093452427455676909687505749087656331909201173841849844173054397106170654296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (13915447877 : Int) * (52718891151546079265984036742886601900961733764893379183398829258949769938096275266326313546969015279981718622594575120721 : Int) * (25890908786294528871915885808324571603825417772131485809546802931585086255924924501093452427455676909687505749087656331909201173841849844173054397106170654296875 : Int) = (733606981952575973989511282409691359274482122376924790488983232255738059334720235076408109436406323462602167005595044595354058159317 : Int) * 2185107807675 * 11848801553568650914282805654349885258150672665131245746623801272526422490132812618820964154722607746030420695173106560900843573451101779937744140625 := rfl
  have hBridge32 : ((-q11EdgeS001G013082P06LogY) * q11EdgeS001G013082P06LogP6) = N3.frac (733606981952575973989511282409691359274482122376924790488983232255738059334720235076408109436406323462602167005595044595354058159317) (25890908786294528871915885808324571603825417772131485809546802931585086255924924501093452427455676909687505749087656331909201173841849844173054397106170654296875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2185107807675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2185107807675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4774696131162244788905625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-13915447877 : Int) * (-13915447877 : Int) * (4774696131162244788905625 : Int) = (193639689617503807129 : Int) * 2185107807675 * 2185107807675 := rfl
  have hBridge37 : (q11EdgeS001G013082P06LogY * q11EdgeS001G013082P06LogY) = N3.frac (193639689617503807129) (4774696131162244788905625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G013082P06LogY ^ 2) = (q11EdgeS001G013082P06LogY * q11EdgeS001G013082P06LogY) := pow_two q11EdgeS001G013082P06LogY
  have hBridge39 : (q11EdgeS001G013082P06LogY ^ 2) = N3.frac (193639689617503807129) (4774696131162244788905625) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4774696131162244788905625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4774696131162244788905625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4774696131162244788905625 - (193639689617503807129 : Int) * 1) * (4774696131162244788905625 : Int) = (4774502491472627285098496 : Int) * 1 * 4774696131162244788905625 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G013082P06LogY ^ 2)) = N3.frac (4774502491472627285098496) (4774696131162244788905625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (25890908786294528871915885808324571603825417772131485809546802931585086255924924501093452427455676909687505749087656331909201173841849844173054397106170654296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4774696131162244788905625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (25889858770250874843800022932300083384560092939967607632890518689215706152163366097524463126386606328371163707869768588281794246520413880320000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4774502491472627285098496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (733606981952575973989511282409691359274482122376924790488983232255738059334720235076408109436406323462602167005595044595354058159317 : Int) * 4774696131162244788905625 * (25889858770250874843800022932300083384560092939967607632890518689215706152163366097524463126386606328371163707869768588281794246520413880320000000000000000000000 : Int) = (733606981952575973989511282409691359274482122376924790488983232255738059334720235076408109436406323462602167005595044595354058159317 : Int) * 25890908786294528871915885808324571603825417772131485809546802931585086255924924501093452427455676909687505749087656331909201173841849844173054397106170654296875 * (4774502491472627285098496 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G013082P06LogY) * q11EdgeS001G013082P06LogP6) / ((1 : Rat) - (q11EdgeS001G013082P06LogY ^ 2))) = N3.frac (733606981952575973989511282409691359274482122376924790488983232255738059334720235076408109436406323462602167005595044595354058159317) (25889858770250874843800022932300083384560092939967607632890518689215706152163366097524463126386606328371163707869768588281794246520413880320000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (25889858770250874843800022932300083384560092939967607632890518689215706152163366097524463126386606328371163707869768588281794246520413880320000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (12944929385125437421900011466150041692280046469983803816445259344607853076081683048762231563193303164185581853934884294140897123260206940160000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (733606981952575973989511282409691359274482122376924790488983232255738059334720235076408109436406323462602167005595044595354058159317 : Int) * (12944929385125437421900011466150041692280046469983803816445259344607853076081683048762231563193303164185581853934884294140897123260206940160000000000000000000000 : Int) = (733606981952575973989511282409691359274482122376924790488983232255738059334720235076408109436406323462602167005595044595354058159317 : Int) * 1 * 25889858770250874843800022932300083384560092939967607632890518689215706152163366097524463126386606328371163707869768588281794246520413880320000000000000000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G013082P06LogY) * q11EdgeS001G013082P06LogP6) / ((1 : Rat) - (q11EdgeS001G013082P06LogY ^ 2)))) = N3.frac (733606981952575973989511282409691359274482122376924790488983232255738059334720235076408109436406323462602167005595044595354058159317) (12944929385125437421900011466150041692280046469983803816445259344607853076081683048762231563193303164185581853934884294140897123260206940160000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS001G013082P06LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS001G013082P06LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS001G013082P06LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G013082P06LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((271399044975 : Int) * 1099511627776 - (1085596179899 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS001G013082P06LogUp - q11EdgeS001G013082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1085596179899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1085596179899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (1085596179899 : Int) = (1 : Int) * 1099511627776 * (1085596179899 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G013082P06LogUp - q11EdgeS001G013082P06LogDown) / q11EdgeS001G013082P06LogDown) = N3.frac (1) (1085596179899) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (139178139772663153755954575811482780059060211179702371370020523654075094846601696692219665863515290479322931686622616224377155303955078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (12944929385125437421900011466150041692280046469983803816445259344607853076081683048762231563193303164185581853934884294140897123260206940160000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (2588985877025087484380002293230008338456009293996760763289051868921570615216336609752446312638660632837116370786976858828179424652041388032000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-1772683549089598966616484177982197315487493306043058074579165227612848021597417015606268274980628055912588251586157107459870168324193224 : Int) * 12944929385125437421900011466150041692280046469983803816445259344607853076081683048762231563193303164185581853934884294140897123260206940160000000000000000000000 - (733606981952575973989511282409691359274482122376924790488983232255738059334720235076408109436406323462602167005595044595354058159317 : Int) * 139178139772663153755954575811482780059060211179702371370020523654075094846601696692219665863515290479322931686622616224377155303955078125) * (2588985877025087484380002293230008338456009293996760763289051868921570615216336609752446312638660632837116370786976858828179424652041388032000000000000000000000 : Int) = (-32975384500211024654986025482903105986162946448016865766923787156828191838741215980921623334043718437803875136562382410721784709056374926251131514033577511569 : Int) * 139178139772663153755954575811482780059060211179702371370020523654075094846601696692219665863515290479322931686622616224377155303955078125 * 12944929385125437421900011466150041692280046469983803816445259344607853076081683048762231563193303164185581853934884294140897123260206940160000000000000000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G013082P06LogY * q11EdgeS001G013082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS001G013082P06LogY) * q11EdgeS001G013082P06LogP6) / ((1 : Rat) - (q11EdgeS001G013082P06LogY ^ 2))))) = N3.frac (-32975384500211024654986025482903105986162946448016865766923787156828191838741215980921623334043718437803875136562382410721784709056374926251131514033577511569) (2588985877025087484380002293230008338456009293996760763289051868921570615216336609752446312638660632837116370786976858828179424652041388032000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G013082P06LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (2588985877025087484380002293230008338456009293996760763289051868921570615216336609752446312638660632837116370786976858828179424652041388032000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (103559435081003499375200091729200333538240371759870430531562074756862824608653464390097852505546425313484654831479074353127176986081655521280000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-32975384500211024654986025482903105986162946448016865766923787156828191838741215980921623334043718437803875136562382410721784709056374926251131514033577511569 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 2588985877025087484380002293230008338456009293996760763289051868921570615216336609752446312638660632837116370786976858828179424652041388032000000000000000000000) * (103559435081003499375200091729200333538240371759870430531562074756862824608653464390097852505546425313484654831479074353127176986081655521280000000000000000000 : Int) = (70462915066769826095334493415026592147238081326634758824462958674220054584847143169706947508556023539735771295068046592545549801323690016279830833129392927431 : Int) * 2588985877025087484380002293230008338456009293996760763289051868921570615216336609752446312638660632837116370786976858828179424652041388032000000000000000000000 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G013082P06LogY * q11EdgeS001G013082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS001G013082P06LogY) * q11EdgeS001G013082P06LogP6) / ((1 : Rat) - (q11EdgeS001G013082P06LogY ^ 2))))) + ((q11EdgeS001G013082P06LogK : Rat) * L2.lo)) = N3.frac (70462915066769826095334493415026592147238081326634758824462958674220054584847143169706947508556023539735771295068046592545549801323690016279830833129392927431) (103559435081003499375200091729200333538240371759870430531562074756862824608653464390097852505546425313484654831479074353127176986081655521280000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (139178139772663153755954575811482780059060211179702371370020523654075094846601696692219665863515290479322931686622616224377155303955078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (12944929385125437421900011466150041692280046469983803816445259344607853076081683048762231563193303164185581853934884294140897123260206940160000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (1849275626446491060271430209450005956040006638569114830920751334943979010868811864108890223313329023455083121990697756305842446180029562880000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-1772683549089598966616484177982197315487493306043058074579165227612848021597417015606268274980628055912588251586157107459870168324193224 : Int) * 12944929385125437421900011466150041692280046469983803816445259344607853076081683048762231563193303164185581853934884294140897123260206940160000000000000000000000 + (733606981952575973989511282409691359274482122376924790488983232255738059334720235076408109436406323462602167005595044595354058159317 : Int) * 139178139772663153755954575811482780059060211179702371370020523654075094846601696692219665863515290479322931686622616224377155303955078125) * (1849275626446491060271430209450005956040006638569114830920751334943979010868811864108890223313329023455083121990697756305842446180029562880000000000000000000000 : Int) = (-23553846071579303324990017992471652289380397751580252002176602462168102062836642703805950308391781931368415075713670454399468088582505802866509768494253034173 : Int) * 139178139772663153755954575811482780059060211179702371370020523654075094846601696692219665863515290479322931686622616224377155303955078125 * 12944929385125437421900011466150041692280046469983803816445259344607853076081683048762231563193303164185581853934884294140897123260206940160000000000000000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G013082P06LogY * q11EdgeS001G013082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS001G013082P06LogY) * q11EdgeS001G013082P06LogP6) / ((1 : Rat) - (q11EdgeS001G013082P06LogY ^ 2))))) = N3.frac (-23553846071579303324990017992471652289380397751580252002176602462168102062836642703805950308391781931368415075713670454399468088582505802866509768494253034173) (1849275626446491060271430209450005956040006638569114830920751334943979010868811864108890223313329023455083121990697756305842446180029562880000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (1849275626446491060271430209450005956040006638569114830920751334943979010868811864108890223313329023455083121990697756305842446180029562880000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1085596179899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (12944929385125437421900011466150041692280046469983803816445259344607853076081683048762231563193303164185581853934884294140897123260206940160000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-23553846071579303324990017992471652289380397751580252002176602462168102062836642703805950308391781931368415075713670454399468088582505802866509768494253034173 : Int) * 1085596179899 + (1 : Int) * 1849275626446491060271430209450005956040006638569114830920751334943979010868811864108890223313329023455083121990697756305842446180029562880000000000000000000000) * (12944929385125437421900011466150041692280046469983803816445259344607853076081683048762231563193303164185581853934884294140897123260206940160000000000000000000000 : Int) = (-164876922489130864858389099133840730916322600291067133920873448331572154037044549388678383024821495881541047009134459527098389719660864780065568379459771239211 : Int) * 1849275626446491060271430209450005956040006638569114830920751334943979010868811864108890223313329023455083121990697756305842446180029562880000000000000000000000 * 1085596179899 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G013082P06LogY * q11EdgeS001G013082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS001G013082P06LogY) * q11EdgeS001G013082P06LogP6) / ((1 : Rat) - (q11EdgeS001G013082P06LogY ^ 2))))) + ((q11EdgeS001G013082P06LogUp - q11EdgeS001G013082P06LogDown) / q11EdgeS001G013082P06LogDown)) = N3.frac (-164876922489130864858389099133840730916322600291067133920873448331572154037044549388678383024821495881541047009134459527098389719660864780065568379459771239211) (12944929385125437421900011466150041692280046469983803816445259344607853076081683048762231563193303164185581853934884294140897123260206940160000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G013082P06LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (12944929385125437421900011466150041692280046469983803816445259344607853076081683048762231563193303164185581853934884294140897123260206940160000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (12944929385125437421900011466150041692280046469983803816445259344607853076081683048762231563193303164185581853934884294140897123260206940160000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-164876922489130864858389099133840730916322600291067133920873448331572154037044549388678383024821495881541047009134459527098389719660864780065568379459771239211 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 12944929385125437421900011466150041692280046469983803816445259344607853076081683048762231563193303164185581853934884294140897123260206940160000000000000000000000) * (12944929385125437421900011466150041692280046469983803816445259344607853076081683048762231563193303164185581853934884294140897123260206940160000000000000000000000 : Int) = (8807864383358152520346297634544124254841152309244512089663895368200059432078999686073906025290981721823211972120376579758889840845017146180309840455142439187669 : Int) * 12944929385125437421900011466150041692280046469983803816445259344607853076081683048762231563193303164185581853934884294140897123260206940160000000000000000000000 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G013082P06LogY * q11EdgeS001G013082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS001G013082P06LogY) * q11EdgeS001G013082P06LogP6) / ((1 : Rat) - (q11EdgeS001G013082P06LogY ^ 2))))) + ((q11EdgeS001G013082P06LogUp - q11EdgeS001G013082P06LogDown) / q11EdgeS001G013082P06LogDown)) + ((q11EdgeS001G013082P06LogK : Rat) * L2.hi)) = N3.frac (8807864383358152520346297634544124254841152309244512089663895368200059432078999686073906025290981721823211972120376579758889840845017146180309840455142439187669) (12944929385125437421900011466150041692280046469983803816445259344607853076081683048762231563193303164185581853934884294140897123260206940160000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (103559435081003499375200091729200333538240371759870430531562074756862824608653464390097852505546425313484654831479074353127176986081655521280000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (748119129679 : Int) * 103559435081003499375200091729200333538240371759870430531562074756862824608653464390097852505546425313484654831479074353127176986081655521280000000000000000000 ≤ (70462915066769826095334493415026592147238081326634758824462958674220054584847143169706947508556023539735771295068046592545549801323690016279830833129392927431 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 56888397873558113025921792870900275967577152227199233440959225193400739039582105932319903610936598327275992292334130648677384263198075182893045670360651923456 rfl
  have hInt115 : (70462915066769826095334493415026592147238081326634758824462958674220054584847143169706947508556023539735771295068046592545549801323690016279830833129392927431 : Int) * 1099511627776 < ((748119129679 : Int)+1) * 103559435081003499375200091729200333538240371759870430531562074756862824608653464390097852505546425313484654831479074353127176986081655521280000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 46671037207445386349278298858300057570663219532671197090602849563462085569071358457777948894609826986208662539144943704449792722883580338386954329639348076543 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G013082P06LogY * q11EdgeS001G013082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS001G013082P06LogY) * q11EdgeS001G013082P06LogP6) / ((1 : Rat) - (q11EdgeS001G013082P06LogY ^ 2))))) + ((q11EdgeS001G013082P06LogK : Rat) * L2.lo))) = N3.frac (748119129679) 1099511627776 := root129_rdn_cert (748119129679 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (12944929385125437421900011466150041692280046469983803816445259344607853076081683048762231563193303164185581853934884294140897123260206940160000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((748119129681 : Int)-1) * 12944929385125437421900011466150041692280046469983803816445259344607853076081683048762231563193303164185581853934884294140897123260206940160000000000000000000000 < (8807864383358152520346297634544124254841152309244512089663895368200059432078999686073906025290981721823211972120376579758889840845017146180309840455142439187669 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7276981144895121334398456012535683894735265646370968776679969213583509631303734195341652219995375396599861904615383366332673486147573530064520021173033337094143 rfl
  have hInt119 : (8807864383358152520346297634544124254841152309244512089663895368200059432078999686073906025290981721823211972120376579758889840845017146180309840455142439187669 : Int) * 1099511627776 ≤ (748119129681 : Int) * 12944929385125437421900011466150041692280046469983803816445259344607853076081683048762231563193303164185581853934884294140897123260206940160000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5667948240230316087501555453614357797544780823612835039765290131024343444777948853420579343197927767585719949319500927808223637112633410095479978826966662905856 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G013082P06LogY * q11EdgeS001G013082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS001G013082P06LogY) * q11EdgeS001G013082P06LogP6) / ((1 : Rat) - (q11EdgeS001G013082P06LogY ^ 2))))) + ((q11EdgeS001G013082P06LogUp - q11EdgeS001G013082P06LogDown) / q11EdgeS001G013082P06LogDown)) + ((q11EdgeS001G013082P06LogK : Rat) * L2.hi))) = N3.frac (748119129681) 1099511627776 := root129_rup_cert (748119129681 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G013082P06LogPositive.lo = N3.frac (748119129679) (1099511627776) := rfl
  have hBridge122 : q11EdgeS001G013082P06LogPositive.hi = N3.frac (748119129681) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (748119129679 : Int) * 1099511627776 = (748119129679 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G013082P06LogY * q11EdgeS001G013082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS001G013082P06LogY) * q11EdgeS001G013082P06LogP6) / ((1 : Rat) - (q11EdgeS001G013082P06LogY ^ 2))))) + ((q11EdgeS001G013082P06LogK : Rat) * L2.lo))) = q11EdgeS001G013082P06LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (748119129681 : Int) * 1099511627776 = (748119129681 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G013082P06LogY * q11EdgeS001G013082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS001G013082P06LogY) * q11EdgeS001G013082P06LogP6) / ((1 : Rat) - (q11EdgeS001G013082P06LogY ^ 2))))) + ((q11EdgeS001G013082P06LogUp - q11EdgeS001G013082P06LogDown) / q11EdgeS001G013082P06LogDown)) + ((q11EdgeS001G013082P06LogK : Rat) * L2.hi))) = q11EdgeS001G013082P06LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G013082P06LogValue : QI := ⟨((748119129679 : Rat) / 1099511627776), ((748119129681 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G013082P06LogValue_exact : logI q11EdgeS001G013082P06LogArgument = q11EdgeS001G013082P06LogValue := by
  refine q11LogI082_exact q11EdgeS001G013082P06LogArgument q11EdgeS001G013082P06LogK q11EdgeS001G013082P06LogPositive q11EdgeS001G013082P06LogValue q11EdgeS001G013082P06LogK_exact q11EdgeS001G013082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G013082P06LogArgument = N3.frac (12093206435226110685373788993324186908881) (6124110115173001632499805317872025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6124110115173001632499805317872025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6124110115173001632499805317872024999999 rfl
  have hInt7 : (0 : Int) * 6124110115173001632499805317872025000000 < (12093206435226110685373788993324186908881 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12093206435226110685373788993324186908880 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G013082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G013082P06LogPositive.lo = N3.frac (748119129679) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G013082P06LogPositive.hi = N3.frac (748119129681) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G013082P06LogValue.lo = N3.frac (748119129679) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G013082P06LogValue.hi = N3.frac (748119129681) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (748119129679 : Int) * 1099511627776 = (748119129679 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G013082P06LogPositive.lo = q11EdgeS001G013082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (748119129681 : Int) * 1099511627776 = (748119129681 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G013082P06LogPositive.hi = q11EdgeS001G013082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G013082P06AtanMagnitude : Rat := ((109723525859834241609 : Rat) / 7345359631250000000)
def q11EdgeS001G013082P06AtanReduced : Rat := ((7345359631250000000 : Rat) / 109723525859834241609)
def q11EdgeS001G013082P06AtanRatio : Rat := ((7345359631250000000 : Rat) / 109723525859834241609)
def q11EdgeS001G013082P06AtanDown : Rat := ((73605986149 : Rat) / 1099511627776)
def q11EdgeS001G013082P06AtanUp : Rat := ((36802993075 : Rat) / 549755813888)
def q11EdgeS001G013082P06AtanIndex : Nat := 0
theorem q11EdgeS001G013082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G013082P06AtanArgument = q11EdgeS001G013082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS001G013082P06AtanArgument = N3.frac (109723525859834241609) (7345359631250000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (7345359631250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7345359631249999999 rfl
  have hInt5 : (0 : Int) * 7345359631250000000 ≤ (109723525859834241609 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 109723525859834241609 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G013082P06AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G013082P06AtanMagnitude = N3.frac (109723525859834241609) (7345359631250000000) := rfl
  have hInt8 : (7345359631250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (7345359631250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (109723525859834241609 : Int) * 7345359631250000000 = (109723525859834241609 : Int) * 7345359631250000000 := rfl
  have hBridge11 : q11EdgeS001G013082P06AtanArgument = q11EdgeS001G013082P06AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G013082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS001G013082P06AtanMagnitude = q11EdgeS001G013082P06AtanReduced := by
  have hBridge1 : q11EdgeS001G013082P06AtanMagnitude = N3.frac (109723525859834241609) (7345359631250000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (7345359631250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7345359631249999999 rfl
  have hInt5 : (1 : Int) * 7345359631250000000 < (109723525859834241609 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 102378166228584241608 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G013082P06AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (7345359631250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (109723525859834241609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (109723525859834241609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 7345359631250000000 * (109723525859834241609 : Int) = (7345359631250000000 : Int) * 1 * (109723525859834241609 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G013082P06AtanMagnitude) = N3.frac (7345359631250000000) (109723525859834241609) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G013082P06AtanReduced = N3.frac (7345359631250000000) (109723525859834241609) := rfl
  have hInt14 : (109723525859834241609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (109723525859834241609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7345359631250000000 : Int) * 109723525859834241609 = (7345359631250000000 : Int) * 109723525859834241609 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G013082P06AtanMagnitude) = q11EdgeS001G013082P06AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G013082P06AtanIndex_exact : atIdx q11EdgeS001G013082P06AtanReduced = q11EdgeS001G013082P06AtanIndex := by
  have hBridge1 : q11EdgeS001G013082P06AtanReduced = N3.frac (7345359631250000000) (109723525859834241609) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (109723525859834241609 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 109723525859834241608 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (7345359631250000000 : Int) * 8 < (1 : Int) * 109723525859834241609 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50960648809834241608 rfl
  have hBridge13 : q11EdgeS001G013082P06AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G013082P06AtanIndex]
theorem q11EdgeS001G013082P06AtanRatio_exact : (q11EdgeS001G013082P06AtanReduced - (q11EdgeS001G013082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS001G013082P06AtanReduced * ((q11EdgeS001G013082P06AtanIndex : Rat) / 4)) = q11EdgeS001G013082P06AtanRatio := by
  have hBridge1 : q11EdgeS001G013082P06AtanReduced = N3.frac (7345359631250000000) (109723525859834241609) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G013082P06AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G013082P06AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G013082P06AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G013082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (109723525859834241609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (109723525859834241609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((7345359631250000000 : Int) * 1 - (0 : Int) * 109723525859834241609) * (109723525859834241609 : Int) = (7345359631250000000 : Int) * 109723525859834241609 * 1 := rfl
  have hBridge16 : (q11EdgeS001G013082P06AtanReduced - ((q11EdgeS001G013082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (7345359631250000000) (109723525859834241609) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (109723525859834241609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7345359631250000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 109723525859834241609 * 1 := rfl
  have hBridge22 : (q11EdgeS001G013082P06AtanReduced * ((q11EdgeS001G013082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G013082P06AtanReduced * ((q11EdgeS001G013082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (109723525859834241609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (109723525859834241609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (7345359631250000000 : Int) * 1 * (109723525859834241609 : Int) = (7345359631250000000 : Int) * 109723525859834241609 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G013082P06AtanReduced - ((q11EdgeS001G013082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G013082P06AtanReduced * ((q11EdgeS001G013082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (7345359631250000000) (109723525859834241609) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G013082P06AtanRatio = N3.frac (7345359631250000000) (109723525859834241609) := rfl
  have hInt35 : (109723525859834241609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (109723525859834241609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (7345359631250000000 : Int) * 109723525859834241609 = (7345359631250000000 : Int) * 109723525859834241609 := rfl
  have hBridge38 : ((q11EdgeS001G013082P06AtanReduced - ((q11EdgeS001G013082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G013082P06AtanReduced * ((q11EdgeS001G013082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G013082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G013082P06AtanDown_exact : rdn q11EdgeS001G013082P06AtanRatio = q11EdgeS001G013082P06AtanDown := by
  have hBridge1 : q11EdgeS001G013082P06AtanRatio = N3.frac (7345359631250000000) (109723525859834241609) := rfl
  have hInt2 : 0 < (109723525859834241609 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (73605986149 : Int) * 109723525859834241609 ≤ (7345359631250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 97404114292026526259 rfl
  have hInt4 : (7345359631250000000 : Int) * 1099511627776 < ((73605986149 : Int)+1) * 109723525859834241609 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12319411567807715349 rfl
  have hBridge5 : (rdn q11EdgeS001G013082P06AtanRatio) = N3.frac (73605986149) 1099511627776 := root129_rdn_cert (73605986149 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G013082P06AtanDown = N3.frac (73605986149) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (73605986149 : Int) * 1099511627776 = (73605986149 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G013082P06AtanRatio) = q11EdgeS001G013082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G013082P06AtanUp_exact : rup q11EdgeS001G013082P06AtanRatio = q11EdgeS001G013082P06AtanUp := by
  have hBridge1 : q11EdgeS001G013082P06AtanRatio = N3.frac (7345359631250000000) (109723525859834241609) := rfl
  have hInt2 : 0 < (109723525859834241609 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((73605986150 : Int)-1) * 109723525859834241609 < (7345359631250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 97404114292026526258 rfl
  have hInt4 : (7345359631250000000 : Int) * 1099511627776 ≤ (73605986150 : Int) * 109723525859834241609 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12319411567807715350 rfl
  have hBridge5 : (rup q11EdgeS001G013082P06AtanRatio) = N3.frac (73605986150) 1099511627776 := root129_rup_cert (73605986150 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G013082P06AtanUp = N3.frac (36802993075) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (73605986150 : Int) * 549755813888 = (36802993075 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G013082P06AtanRatio) = q11EdgeS001G013082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G013082P06AtanH0 : Rat := ((8934165486936909626340663799002598905827402834031032469040435382192118429785366112599204923205267577613295088921760640853853 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS001G013082P06AtanH1 : Rat := ((2460452447681879409648824417568772523430538946606913746161038237356465369727036591445467940266426587 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS001G013082P06AtanH2 : Rat := ((1220519126783162032508339386229334930746964627060064895377609792093269250093 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS001G013082P06AtanH3 : Rat := ((144186179190525186050190363367269033909978150713935 : Rat) / (693 * 2 ^ 160))
def q11EdgeS001G013082P06AtanH4 : Rat := ((13249423444988219903116127 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G013082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G013082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G013082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G013082P06AtanP1 : Rat := ((5417841196966779850201 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G013082P06AtanP2 : Rat := ((29353003235550429816698036639546667999740401 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G013082P06AtanP3 : Rat := ((159029910184264302467428264454021832404360198964697301185667670601 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G013082P06AtanP4 : Rat := ((861598798946234001605658825980633983674323056157564468848066562675044649067803391640801 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G013082P06AtanP5 : Rat := ((4668005468188004320733670158844285528203809750726746170153004376056906783350364856126811269500609326379651001 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G013082P06AtanP6 : Rat := ((25290512333215170909169122818966472278473642589875607691095279545034057639101847430213337592522433071749080453955979708401439701201 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G013082P06AtanH6_exact : hsum (-q11EdgeS001G013082P06AtanDown ^ 2) 6 0 = q11EdgeS001G013082P06AtanH6 := by
  have hBridge1 : q11EdgeS001G013082P06AtanDown = N3.frac (73605986149) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (73605986149 : Int) * (73605986149 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5417841196966779850201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G013082P06AtanDown * q11EdgeS001G013082P06AtanDown) = N3.frac (5417841196966779850201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082P06AtanDown ^ 2) = (q11EdgeS001G013082P06AtanDown * q11EdgeS001G013082P06AtanDown) := pow_two q11EdgeS001G013082P06AtanDown
  have hBridge8 : (q11EdgeS001G013082P06AtanDown ^ 2) = N3.frac (5417841196966779850201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G013082P06AtanDown ^ 2)) = N3.frac (-5417841196966779850201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5417841196966779850201) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G013082P06AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G013082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G013082P06AtanH5_exact : hsum (-q11EdgeS001G013082P06AtanDown ^ 2) 5 1 = q11EdgeS001G013082P06AtanH5 := by
  have hBridge1 : q11EdgeS001G013082P06AtanDown = N3.frac (73605986149) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (73605986149 : Int) * (73605986149 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5417841196966779850201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G013082P06AtanDown * q11EdgeS001G013082P06AtanDown) = N3.frac (5417841196966779850201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082P06AtanDown ^ 2) = (q11EdgeS001G013082P06AtanDown * q11EdgeS001G013082P06AtanDown) := pow_two q11EdgeS001G013082P06AtanDown
  have hBridge8 : (q11EdgeS001G013082P06AtanDown ^ 2) = N3.frac (5417841196966779850201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G013082P06AtanDown ^ 2)) = N3.frac (-5417841196966779850201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5417841196966779850201) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G013082P06AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G013082P06AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-5417841196966779850201 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G013082P06AtanDown ^ 2)) * q11EdgeS001G013082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G013082P06AtanDown ^ 2)) * q11EdgeS001G013082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G013082P06AtanDown ^ 2)) * q11EdgeS001G013082P06AtanH6)) = q11EdgeS001G013082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G013082P06AtanDown ^ 2) 5 0 q11EdgeS001G013082P06AtanH6 q11EdgeS001G013082P06AtanH5 q11EdgeS001G013082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_d1398c493c24169b : q11EdgeS001G013082P06AtanH4 = N3.frac (13249423444988219903116127) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G013082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G013082P06AtanH4_exact : hsum (-q11EdgeS001G013082P06AtanDown ^ 2) 4 2 = q11EdgeS001G013082P06AtanH4 := by
  have hBridge1 : q11EdgeS001G013082P06AtanDown = N3.frac (73605986149) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (73605986149 : Int) * (73605986149 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5417841196966779850201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G013082P06AtanDown * q11EdgeS001G013082P06AtanDown) = N3.frac (5417841196966779850201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082P06AtanDown ^ 2) = (q11EdgeS001G013082P06AtanDown * q11EdgeS001G013082P06AtanDown) := pow_two q11EdgeS001G013082P06AtanDown
  have hBridge8 : (q11EdgeS001G013082P06AtanDown ^ 2) = N3.frac (5417841196966779850201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G013082P06AtanDown ^ 2)) = N3.frac (-5417841196966779850201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5417841196966779850201) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G013082P06AtanH4 = N3.frac (13249423444988219903116127) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d1398c493c24169b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G013082P06AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-5417841196966779850201 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-5417841196966779850201 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G013082P06AtanDown ^ 2)) * q11EdgeS001G013082P06AtanH5) = N3.frac (-5417841196966779850201) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-5417841196966779850201 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13249423444988219903116127 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G013082P06AtanDown ^ 2)) * q11EdgeS001G013082P06AtanH5)) = N3.frac (13249423444988219903116127) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13249423444988219903116127 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13249423444988219903116127 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G013082P06AtanDown ^ 2)) * q11EdgeS001G013082P06AtanH5)) = q11EdgeS001G013082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G013082P06AtanDown ^ 2) 4 1 q11EdgeS001G013082P06AtanH5 q11EdgeS001G013082P06AtanH4 q11EdgeS001G013082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_27f433eb6a78cfe9 : q11EdgeS001G013082P06AtanH3 = N3.frac (144186179190525186050190363367269033909978150713935) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G013082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G013082P06AtanH3_exact : hsum (-q11EdgeS001G013082P06AtanDown ^ 2) 3 3 = q11EdgeS001G013082P06AtanH3 := by
  have hBridge1 : q11EdgeS001G013082P06AtanDown = N3.frac (73605986149) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (73605986149 : Int) * (73605986149 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5417841196966779850201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G013082P06AtanDown * q11EdgeS001G013082P06AtanDown) = N3.frac (5417841196966779850201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082P06AtanDown ^ 2) = (q11EdgeS001G013082P06AtanDown * q11EdgeS001G013082P06AtanDown) := pow_two q11EdgeS001G013082P06AtanDown
  have hBridge8 : (q11EdgeS001G013082P06AtanDown ^ 2) = N3.frac (5417841196966779850201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G013082P06AtanDown ^ 2)) = N3.frac (-5417841196966779850201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5417841196966779850201) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G013082P06AtanH3 = N3.frac (144186179190525186050190363367269033909978150713935) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_27f433eb6a78cfe9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G013082P06AtanH4 = N3.frac (13249423444988219903116127) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d1398c493c24169b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-5417841196966779850201 : Int) * (13249423444988219903116127 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-71783272176314693139205010234712147994167291527 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G013082P06AtanDown ^ 2)) * q11EdgeS001G013082P06AtanH4) = N3.frac (-71783272176314693139205010234712147994167291527) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-71783272176314693139205010234712147994167291527 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144186179190525186050190363367269033909978150713935 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G013082P06AtanDown ^ 2)) * q11EdgeS001G013082P06AtanH4)) = N3.frac (144186179190525186050190363367269033909978150713935) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144186179190525186050190363367269033909978150713935 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144186179190525186050190363367269033909978150713935 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G013082P06AtanDown ^ 2)) * q11EdgeS001G013082P06AtanH4)) = q11EdgeS001G013082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G013082P06AtanDown ^ 2) 3 2 q11EdgeS001G013082P06AtanH4 q11EdgeS001G013082P06AtanH3 q11EdgeS001G013082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_a5f34e09b09366b1 : q11EdgeS001G013082P06AtanH2 = N3.frac (1220519126783162032508339386229334930746964627060064895377609792093269250093) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G013082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G013082P06AtanH2_exact : hsum (-q11EdgeS001G013082P06AtanDown ^ 2) 2 4 = q11EdgeS001G013082P06AtanH2 := by
  have hBridge1 : q11EdgeS001G013082P06AtanDown = N3.frac (73605986149) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (73605986149 : Int) * (73605986149 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5417841196966779850201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G013082P06AtanDown * q11EdgeS001G013082P06AtanDown) = N3.frac (5417841196966779850201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082P06AtanDown ^ 2) = (q11EdgeS001G013082P06AtanDown * q11EdgeS001G013082P06AtanDown) := pow_two q11EdgeS001G013082P06AtanDown
  have hBridge8 : (q11EdgeS001G013082P06AtanDown ^ 2) = N3.frac (5417841196966779850201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G013082P06AtanDown ^ 2)) = N3.frac (-5417841196966779850201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5417841196966779850201) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G013082P06AtanH2 = N3.frac (1220519126783162032508339386229334930746964627060064895377609792093269250093) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a5f34e09b09366b1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G013082P06AtanH3 = N3.frac (144186179190525186050190363367269033909978150713935) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_27f433eb6a78cfe9
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-5417841196966779850201 : Int) * (144186179190525186050190363367269033909978150713935 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-781177821651661578577156357101520144296342694947808520132661080503250935 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G013082P06AtanDown ^ 2)) * q11EdgeS001G013082P06AtanH3) = N3.frac (-781177821651661578577156357101520144296342694947808520132661080503250935) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-781177821651661578577156357101520144296342694947808520132661080503250935 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1220519126783162032508339386229334930746964627060064895377609792093269250093 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G013082P06AtanDown ^ 2)) * q11EdgeS001G013082P06AtanH3)) = N3.frac (1220519126783162032508339386229334930746964627060064895377609792093269250093) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1220519126783162032508339386229334930746964627060064895377609792093269250093 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1220519126783162032508339386229334930746964627060064895377609792093269250093 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G013082P06AtanDown ^ 2)) * q11EdgeS001G013082P06AtanH3)) = q11EdgeS001G013082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G013082P06AtanDown ^ 2) 2 3 q11EdgeS001G013082P06AtanH3 q11EdgeS001G013082P06AtanH2 q11EdgeS001G013082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_1e30455248ece7ae : q11EdgeS001G013082P06AtanH1 = N3.frac (2460452447681879409648824417568772523430538946606913746161038237356465369727036591445467940266426587) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G013082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G013082P06AtanH1_exact : hsum (-q11EdgeS001G013082P06AtanDown ^ 2) 1 5 = q11EdgeS001G013082P06AtanH1 := by
  have hBridge1 : q11EdgeS001G013082P06AtanDown = N3.frac (73605986149) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (73605986149 : Int) * (73605986149 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5417841196966779850201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G013082P06AtanDown * q11EdgeS001G013082P06AtanDown) = N3.frac (5417841196966779850201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082P06AtanDown ^ 2) = (q11EdgeS001G013082P06AtanDown * q11EdgeS001G013082P06AtanDown) := pow_two q11EdgeS001G013082P06AtanDown
  have hBridge8 : (q11EdgeS001G013082P06AtanDown ^ 2) = N3.frac (5417841196966779850201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G013082P06AtanDown ^ 2)) = N3.frac (-5417841196966779850201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5417841196966779850201) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G013082P06AtanH1 = N3.frac (2460452447681879409648824417568772523430538946606913746161038237356465369727036591445467940266426587) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_1e30455248ece7ae
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G013082P06AtanH2 = N3.frac (1220519126783162032508339386229334930746964627060064895377609792093269250093) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a5f34e09b09366b1
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-5417841196966779850201 : Int) * (1220519126783162032508339386229334930746964627060064895377609792093269250093 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-6612578806771735517425653057060168935584776715020203127794819678198413549603243831053270145318693 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G013082P06AtanDown ^ 2)) * q11EdgeS001G013082P06AtanH2) = N3.frac (-6612578806771735517425653057060168935584776715020203127794819678198413549603243831053270145318693) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-6612578806771735517425653057060168935584776715020203127794819678198413549603243831053270145318693 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2460452447681879409648824417568772523430538946606913746161038237356465369727036591445467940266426587 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G013082P06AtanDown ^ 2)) * q11EdgeS001G013082P06AtanH2)) = N3.frac (2460452447681879409648824417568772523430538946606913746161038237356465369727036591445467940266426587) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2460452447681879409648824417568772523430538946606913746161038237356465369727036591445467940266426587 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2460452447681879409648824417568772523430538946606913746161038237356465369727036591445467940266426587 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G013082P06AtanDown ^ 2)) * q11EdgeS001G013082P06AtanH2)) = q11EdgeS001G013082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G013082P06AtanDown ^ 2) 1 4 q11EdgeS001G013082P06AtanH2 q11EdgeS001G013082P06AtanH1 q11EdgeS001G013082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_33cf35df6b2f81d0 : q11EdgeS001G013082P06AtanH0 = N3.frac (8934165486936909626340663799002598905827402834031032469040435382192118429785366112599204923205267577613295088921760640853853) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G013082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G013082P06AtanH0_exact : hsum (-q11EdgeS001G013082P06AtanDown ^ 2) 0 6 = q11EdgeS001G013082P06AtanH0 := by
  have hBridge1 : q11EdgeS001G013082P06AtanDown = N3.frac (73605986149) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (73605986149 : Int) * (73605986149 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5417841196966779850201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G013082P06AtanDown * q11EdgeS001G013082P06AtanDown) = N3.frac (5417841196966779850201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082P06AtanDown ^ 2) = (q11EdgeS001G013082P06AtanDown * q11EdgeS001G013082P06AtanDown) := pow_two q11EdgeS001G013082P06AtanDown
  have hBridge8 : (q11EdgeS001G013082P06AtanDown ^ 2) = N3.frac (5417841196966779850201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G013082P06AtanDown ^ 2)) = N3.frac (-5417841196966779850201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5417841196966779850201) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G013082P06AtanH0 = N3.frac (8934165486936909626340663799002598905827402834031032469040435382192118429785366112599204923205267577613295088921760640853853) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_33cf35df6b2f81d0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G013082P06AtanH1 = N3.frac (2460452447681879409648824417568772523430538946606913746161038237356465369727036591445467940266426587) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_1e30455248ece7ae
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-5417841196966779850201 : Int) * (2460452447681879409648824417568772523430538946606913746161038237356465369727036591445467940266426587 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-13330340634228636817096131987837238725027738122227002917799288221225580502988626792516225910410008312109401963809423693987 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G013082P06AtanDown ^ 2)) * q11EdgeS001G013082P06AtanH1) = N3.frac (-13330340634228636817096131987837238725027738122227002917799288221225580502988626792516225910410008312109401963809423693987) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-13330340634228636817096131987837238725027738122227002917799288221225580502988626792516225910410008312109401963809423693987 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8934165486936909626340663799002598905827402834031032469040435382192118429785366112599204923205267577613295088921760640853853 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G013082P06AtanDown ^ 2)) * q11EdgeS001G013082P06AtanH1)) = N3.frac (8934165486936909626340663799002598905827402834031032469040435382192118429785366112599204923205267577613295088921760640853853) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8934165486936909626340663799002598905827402834031032469040435382192118429785366112599204923205267577613295088921760640853853 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8934165486936909626340663799002598905827402834031032469040435382192118429785366112599204923205267577613295088921760640853853 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G013082P06AtanDown ^ 2)) * q11EdgeS001G013082P06AtanH1)) = q11EdgeS001G013082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G013082P06AtanDown ^ 2) 0 5 q11EdgeS001G013082P06AtanH1 q11EdgeS001G013082P06AtanH0 q11EdgeS001G013082P06AtanH1_exact hBridge33
theorem q11EdgeS001G013082P06AtanP0_exact : (q11EdgeS001G013082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G013082P06AtanP0 := by
  have hBridge1 : q11EdgeS001G013082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G013082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_0b1b0dc5b89fa144 : q11EdgeS001G013082P06AtanP1 = N3.frac (5417841196966779850201) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G013082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G013082P06AtanP1_exact : (q11EdgeS001G013082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G013082P06AtanP1 := by
  have hBridge1 : q11EdgeS001G013082P06AtanP1 = N3.frac (5417841196966779850201) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0b1b0dc5b89fa144
  have hBridge2 : q11EdgeS001G013082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G013082P06AtanDown = N3.frac (73605986149) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (73605986149 : Int) * (73605986149 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5417841196966779850201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G013082P06AtanDown * q11EdgeS001G013082P06AtanDown) = N3.frac (5417841196966779850201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G013082P06AtanDown ^ 2) = (q11EdgeS001G013082P06AtanDown * q11EdgeS001G013082P06AtanDown) := pow_two q11EdgeS001G013082P06AtanDown
  have hBridge10 : (q11EdgeS001G013082P06AtanDown ^ 2) = N3.frac (5417841196966779850201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (5417841196966779850201 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5417841196966779850201 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G013082P06AtanP0 * (q11EdgeS001G013082P06AtanDown ^ 2)) = N3.frac (5417841196966779850201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5417841196966779850201 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (5417841196966779850201 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G013082P06AtanP0 * (q11EdgeS001G013082P06AtanDown ^ 2)) = q11EdgeS001G013082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G013082P06AtanDown ^ 2) 0 q11EdgeS001G013082P06AtanP0 q11EdgeS001G013082P06AtanP1 q11EdgeS001G013082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_f8d5994caa3d2664 : q11EdgeS001G013082P06AtanP2 = N3.frac (29353003235550429816698036639546667999740401) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G013082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G013082P06AtanP2_exact : (q11EdgeS001G013082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G013082P06AtanP2 := by
  have hBridge1 : q11EdgeS001G013082P06AtanP2 = N3.frac (29353003235550429816698036639546667999740401) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f8d5994caa3d2664
  have hBridge2 : q11EdgeS001G013082P06AtanP1 = N3.frac (5417841196966779850201) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0b1b0dc5b89fa144
  have hBridge3 : q11EdgeS001G013082P06AtanDown = N3.frac (73605986149) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (73605986149 : Int) * (73605986149 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5417841196966779850201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G013082P06AtanDown * q11EdgeS001G013082P06AtanDown) = N3.frac (5417841196966779850201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G013082P06AtanDown ^ 2) = (q11EdgeS001G013082P06AtanDown * q11EdgeS001G013082P06AtanDown) := pow_two q11EdgeS001G013082P06AtanDown
  have hBridge10 : (q11EdgeS001G013082P06AtanDown ^ 2) = N3.frac (5417841196966779850201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5417841196966779850201 : Int) * (5417841196966779850201 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (29353003235550429816698036639546667999740401 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G013082P06AtanP1 * (q11EdgeS001G013082P06AtanDown ^ 2)) = N3.frac (29353003235550429816698036639546667999740401) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (29353003235550429816698036639546667999740401 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (29353003235550429816698036639546667999740401 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G013082P06AtanP1 * (q11EdgeS001G013082P06AtanDown ^ 2)) = q11EdgeS001G013082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G013082P06AtanDown ^ 2) 1 q11EdgeS001G013082P06AtanP1 q11EdgeS001G013082P06AtanP2 q11EdgeS001G013082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_4663184e681a16c3 : q11EdgeS001G013082P06AtanP3 = N3.frac (159029910184264302467428264454021832404360198964697301185667670601) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G013082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G013082P06AtanP3_exact : (q11EdgeS001G013082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G013082P06AtanP3 := by
  have hBridge1 : q11EdgeS001G013082P06AtanP3 = N3.frac (159029910184264302467428264454021832404360198964697301185667670601) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4663184e681a16c3
  have hBridge2 : q11EdgeS001G013082P06AtanP2 = N3.frac (29353003235550429816698036639546667999740401) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f8d5994caa3d2664
  have hBridge3 : q11EdgeS001G013082P06AtanDown = N3.frac (73605986149) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (73605986149 : Int) * (73605986149 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5417841196966779850201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G013082P06AtanDown * q11EdgeS001G013082P06AtanDown) = N3.frac (5417841196966779850201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G013082P06AtanDown ^ 2) = (q11EdgeS001G013082P06AtanDown * q11EdgeS001G013082P06AtanDown) := pow_two q11EdgeS001G013082P06AtanDown
  have hBridge10 : (q11EdgeS001G013082P06AtanDown ^ 2) = N3.frac (5417841196966779850201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (29353003235550429816698036639546667999740401 : Int) * (5417841196966779850201 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (159029910184264302467428264454021832404360198964697301185667670601 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G013082P06AtanP2 * (q11EdgeS001G013082P06AtanDown ^ 2)) = N3.frac (159029910184264302467428264454021832404360198964697301185667670601) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (159029910184264302467428264454021832404360198964697301185667670601 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (159029910184264302467428264454021832404360198964697301185667670601 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G013082P06AtanP2 * (q11EdgeS001G013082P06AtanDown ^ 2)) = q11EdgeS001G013082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G013082P06AtanDown ^ 2) 2 q11EdgeS001G013082P06AtanP2 q11EdgeS001G013082P06AtanP3 q11EdgeS001G013082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_e997bee473696a52 : q11EdgeS001G013082P06AtanP4 = N3.frac (861598798946234001605658825980633983674323056157564468848066562675044649067803391640801) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G013082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G013082P06AtanP4_exact : (q11EdgeS001G013082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G013082P06AtanP4 := by
  have hBridge1 : q11EdgeS001G013082P06AtanP4 = N3.frac (861598798946234001605658825980633983674323056157564468848066562675044649067803391640801) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e997bee473696a52
  have hBridge2 : q11EdgeS001G013082P06AtanP3 = N3.frac (159029910184264302467428264454021832404360198964697301185667670601) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4663184e681a16c3
  have hBridge3 : q11EdgeS001G013082P06AtanDown = N3.frac (73605986149) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (73605986149 : Int) * (73605986149 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5417841196966779850201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G013082P06AtanDown * q11EdgeS001G013082P06AtanDown) = N3.frac (5417841196966779850201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G013082P06AtanDown ^ 2) = (q11EdgeS001G013082P06AtanDown * q11EdgeS001G013082P06AtanDown) := pow_two q11EdgeS001G013082P06AtanDown
  have hBridge10 : (q11EdgeS001G013082P06AtanDown ^ 2) = N3.frac (5417841196966779850201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (159029910184264302467428264454021832404360198964697301185667670601 : Int) * (5417841196966779850201 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (861598798946234001605658825980633983674323056157564468848066562675044649067803391640801 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G013082P06AtanP3 * (q11EdgeS001G013082P06AtanDown ^ 2)) = N3.frac (861598798946234001605658825980633983674323056157564468848066562675044649067803391640801) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (861598798946234001605658825980633983674323056157564468848066562675044649067803391640801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (861598798946234001605658825980633983674323056157564468848066562675044649067803391640801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G013082P06AtanP3 * (q11EdgeS001G013082P06AtanDown ^ 2)) = q11EdgeS001G013082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G013082P06AtanDown ^ 2) 3 q11EdgeS001G013082P06AtanP3 q11EdgeS001G013082P06AtanP4 q11EdgeS001G013082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_0e49539e9e8afca1 : q11EdgeS001G013082P06AtanP5 = N3.frac (4668005468188004320733670158844285528203809750726746170153004376056906783350364856126811269500609326379651001) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G013082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G013082P06AtanP5_exact : (q11EdgeS001G013082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G013082P06AtanP5 := by
  have hBridge1 : q11EdgeS001G013082P06AtanP5 = N3.frac (4668005468188004320733670158844285528203809750726746170153004376056906783350364856126811269500609326379651001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0e49539e9e8afca1
  have hBridge2 : q11EdgeS001G013082P06AtanP4 = N3.frac (861598798946234001605658825980633983674323056157564468848066562675044649067803391640801) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e997bee473696a52
  have hBridge3 : q11EdgeS001G013082P06AtanDown = N3.frac (73605986149) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (73605986149 : Int) * (73605986149 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5417841196966779850201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G013082P06AtanDown * q11EdgeS001G013082P06AtanDown) = N3.frac (5417841196966779850201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G013082P06AtanDown ^ 2) = (q11EdgeS001G013082P06AtanDown * q11EdgeS001G013082P06AtanDown) := pow_two q11EdgeS001G013082P06AtanDown
  have hBridge10 : (q11EdgeS001G013082P06AtanDown ^ 2) = N3.frac (5417841196966779850201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (861598798946234001605658825980633983674323056157564468848066562675044649067803391640801 : Int) * (5417841196966779850201 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (4668005468188004320733670158844285528203809750726746170153004376056906783350364856126811269500609326379651001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G013082P06AtanP4 * (q11EdgeS001G013082P06AtanDown ^ 2)) = N3.frac (4668005468188004320733670158844285528203809750726746170153004376056906783350364856126811269500609326379651001) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4668005468188004320733670158844285528203809750726746170153004376056906783350364856126811269500609326379651001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (4668005468188004320733670158844285528203809750726746170153004376056906783350364856126811269500609326379651001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G013082P06AtanP4 * (q11EdgeS001G013082P06AtanDown ^ 2)) = q11EdgeS001G013082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G013082P06AtanDown ^ 2) 4 q11EdgeS001G013082P06AtanP4 q11EdgeS001G013082P06AtanP5 q11EdgeS001G013082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_0952263ae473309c : q11EdgeS001G013082P06AtanP6 = N3.frac (25290512333215170909169122818966472278473642589875607691095279545034057639101847430213337592522433071749080453955979708401439701201) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G013082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G013082P06AtanP6_exact : (q11EdgeS001G013082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G013082P06AtanP6 := by
  have hBridge1 : q11EdgeS001G013082P06AtanP6 = N3.frac (25290512333215170909169122818966472278473642589875607691095279545034057639101847430213337592522433071749080453955979708401439701201) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_0952263ae473309c
  have hBridge2 : q11EdgeS001G013082P06AtanP5 = N3.frac (4668005468188004320733670158844285528203809750726746170153004376056906783350364856126811269500609326379651001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0e49539e9e8afca1
  have hBridge3 : q11EdgeS001G013082P06AtanDown = N3.frac (73605986149) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (73605986149 : Int) * (73605986149 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5417841196966779850201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G013082P06AtanDown * q11EdgeS001G013082P06AtanDown) = N3.frac (5417841196966779850201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G013082P06AtanDown ^ 2) = (q11EdgeS001G013082P06AtanDown * q11EdgeS001G013082P06AtanDown) := pow_two q11EdgeS001G013082P06AtanDown
  have hBridge10 : (q11EdgeS001G013082P06AtanDown ^ 2) = N3.frac (5417841196966779850201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4668005468188004320733670158844285528203809750726746170153004376056906783350364856126811269500609326379651001 : Int) * (5417841196966779850201 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (25290512333215170909169122818966472278473642589875607691095279545034057639101847430213337592522433071749080453955979708401439701201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G013082P06AtanP5 * (q11EdgeS001G013082P06AtanDown ^ 2)) = N3.frac (25290512333215170909169122818966472278473642589875607691095279545034057639101847430213337592522433071749080453955979708401439701201) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (25290512333215170909169122818966472278473642589875607691095279545034057639101847430213337592522433071749080453955979708401439701201 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (25290512333215170909169122818966472278473642589875607691095279545034057639101847430213337592522433071749080453955979708401439701201 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G013082P06AtanP5 * (q11EdgeS001G013082P06AtanDown ^ 2)) = q11EdgeS001G013082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G013082P06AtanDown ^ 2) 5 q11EdgeS001G013082P06AtanP5 q11EdgeS001G013082P06AtanP6 q11EdgeS001G013082P06AtanP5_exact hBridge19
def q11EdgeS001G013082P06AtanSeries : QI := ⟨((10334991735010629517262205989623352178522140783485110664775838619076604454475554387682423587765138265470931276535370625921029301837768169492162766330284369655651 : Rat) / (45045 * 2 ^ 520)), ((10334991735151261581135576322950266284141599747216687929445395055053093871680805896902447366921141101641030957728062561063803007943483102744143284480273538730141 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G013082P06AtanShifted : QI := ⟨((10334991735010629517262205989623352178522140783485110664775838619076604454475554387682423587765138265470931276535370625921029301837768169492162766330284369655651 : Rat) / (45045 * 2 ^ 520)), ((10334991735151261581135576322950266284141599747216687929445395055053093871680805896902447366921141101641030957728062561063803007943483102744143284480273538730141 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G013082P06AtanPositive : QI := ⟨((4435150272130406927247958740165245327750983613506281858333435008138228763179454256133170481400154680120161160225814542811950723464118143348538382789272458991467426909075686807 : Rat) / (859165191650390625 * 2 ^ 520)), ((4435150272133089271010288458942489369044086989274335497904611741512135421306679855908819662020278951099846970862843808906447536036068828303709699279896071578935259336309062249 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS001G013082P06AtanValue : QI := ⟨((1653612501199 : Rat) / 1099511627776), ((1653612501201 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_a36c5f40d20d4d36 : q11EdgeS001G013082P06AtanSeries.lo = N3.frac (10334991735010629517262205989623352178522140783485110664775838619076604454475554387682423587765138265470931276535370625921029301837768169492162766330284369655651) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G013082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_73f14a48ea48083f : q11EdgeS001G013082P06AtanSeries.hi = N3.frac (10334991735151261581135576322950266284141599747216687929445395055053093871680805896902447366921141101641030957728062561063803007943483102744143284480273538730141) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G013082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G013082P06AtanSeries_exact : atser q11EdgeS001G013082P06AtanRatio = q11EdgeS001G013082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G013082P06AtanRatio q11EdgeS001G013082P06AtanDown q11EdgeS001G013082P06AtanUp q11EdgeS001G013082P06AtanH0 q11EdgeS001G013082P06AtanP6 q11EdgeS001G013082P06AtanSeries
    q11EdgeS001G013082P06AtanDown_exact q11EdgeS001G013082P06AtanUp_exact q11EdgeS001G013082P06AtanH0_exact q11EdgeS001G013082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G013082P06AtanDown = N3.frac (73605986149) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G013082P06AtanUp = N3.frac (36802993075) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G013082P06AtanH0 = N3.frac (8934165486936909626340663799002598905827402834031032469040435382192118429785366112599204923205267577613295088921760640853853) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_33cf35df6b2f81d0
  have hBridge7 : q11EdgeS001G013082P06AtanP6 = N3.frac (25290512333215170909169122818966472278473642589875607691095279545034057639101847430213337592522433071749080453955979708401439701201) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_0952263ae473309c
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (73605986149 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 73605986149 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G013082P06AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (73605986149 : Int) * (8934165486936909626340663799002598905827402834031032469040435382192118429785366112599204923205267577613295088921760640853853 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (657608061084352010393295665144851015077334368386331521752359558062562590399749287126871051965859534001642980793424837075382067451282097 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G013082P06AtanDown * q11EdgeS001G013082P06AtanH0) = N3.frac (657608061084352010393295665144851015077334368386331521752359558062562590399749287126871051965859534001642980793424837075382067451282097) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (73605986149 : Int) * (25290512333215170909169122818966472278473642589875607691095279545034057639101847430213337592522433071749080453955979708401439701201 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1861533100499749542576970191311325993024723407331960467343717016831059868316998222748594170950267214650942339097370474672321429578259504664949 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G013082P06AtanDown * q11EdgeS001G013082P06AtanP6) = N3.frac (1861533100499749542576970191311325993024723407331960467343717016831059868316998222748594170950267214650942339097370474672321429578259504664949) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1861533100499749542576970191311325993024723407331960467343717016831059868316998222748594170950267214650942339097370474672321429578259504664949 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (1861533100499749542576970191311325993024723407331960467343717016831059868316998222748594170950267214650942339097370474672321429578259504664949 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G013082P06AtanDown * q11EdgeS001G013082P06AtanP6) / (13 : Rat)) = N3.frac (1861533100499749542576970191311325993024723407331960467343717016831059868316998222748594170950267214650942339097370474672321429578259504664949) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((657608061084352010393295665144851015077334368386331521752359558062562590399749287126871051965859534001642980793424837075382067451282097 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (1861533100499749542576970191311325993024723407331960467343717016831059868316998222748594170950267214650942339097370474672321429578259504664949 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (10334991735010629517262205989623352178522140783485110664775838619076604454475554387682423587765138265470931276535370625921029301837768169492162766330284369655651 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G013082P06AtanDown * q11EdgeS001G013082P06AtanH0) - ((q11EdgeS001G013082P06AtanDown * q11EdgeS001G013082P06AtanP6) / (13 : Rat))) = N3.frac (10334991735010629517262205989623352178522140783485110664775838619076604454475554387682423587765138265470931276535370625921029301837768169492162766330284369655651) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((657608061084352010393295665144851015077334368386331521752359558062562590399749287126871051965859534001642980793424837075382067451282097 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (1861533100499749542576970191311325993024723407331960467343717016831059868316998222748594170950267214650942339097370474672321429578259504664949 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (10334991735010642417686592452887682236925566570974242326109051429562643146434481026927311024562821913228535961887168156951439246615157648679669743668651697752221 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G013082P06AtanDown * q11EdgeS001G013082P06AtanH0) + ((q11EdgeS001G013082P06AtanDown * q11EdgeS001G013082P06AtanP6) / (13 : Rat))) = N3.frac (10334991735010642417686592452887682236925566570974242326109051429562643146434481026927311024562821913228535961887168156951439246615157648679669743668651697752221) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((36802993075 : Int) * 1099511627776 - (73605986149 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G013082P06AtanUp - q11EdgeS001G013082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((10334991735010642417686592452887682236925566570974242326109051429562643146434481026927311024562821913228535961887168156951439246615157648679669743668651697752221 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (10334991735151261581135576322950266284141599747216687929445395055053093871680805896902447366921141101641030957728062561063803007943483102744143284480273538730141 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G013082P06AtanDown * q11EdgeS001G013082P06AtanH0) + ((q11EdgeS001G013082P06AtanDown * q11EdgeS001G013082P06AtanP6) / (13 : Rat))) + (q11EdgeS001G013082P06AtanUp - q11EdgeS001G013082P06AtanDown)) = N3.frac (10334991735151261581135576322950266284141599747216687929445395055053093871680805896902447366921141101641030957728062561063803007943483102744143284480273538730141) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G013082P06AtanSeries.lo = N3.frac (10334991735010629517262205989623352178522140783485110664775838619076604454475554387682423587765138265470931276535370625921029301837768169492162766330284369655651) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a36c5f40d20d4d36
  have hBridge52 : q11EdgeS001G013082P06AtanSeries.hi = N3.frac (10334991735151261581135576322950266284141599747216687929445395055053093871680805896902447366921141101641030957728062561063803007943483102744143284480273538730141) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_73f14a48ea48083f
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (10334991735010629517262205989623352178522140783485110664775838619076604454475554387682423587765138265470931276535370625921029301837768169492162766330284369655651 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (10334991735010629517262205989623352178522140783485110664775838619076604454475554387682423587765138265470931276535370625921029301837768169492162766330284369655651 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G013082P06AtanDown * q11EdgeS001G013082P06AtanH0) - ((q11EdgeS001G013082P06AtanDown * q11EdgeS001G013082P06AtanP6) / (13 : Rat))) = q11EdgeS001G013082P06AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (10334991735151261581135576322950266284141599747216687929445395055053093871680805896902447366921141101641030957728062561063803007943483102744143284480273538730141 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (10334991735151261581135576322950266284141599747216687929445395055053093871680805896902447366921141101641030957728062561063803007943483102744143284480273538730141 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G013082P06AtanDown * q11EdgeS001G013082P06AtanH0) + ((q11EdgeS001G013082P06AtanDown * q11EdgeS001G013082P06AtanP6) / (13 : Rat))) + (q11EdgeS001G013082P06AtanUp - q11EdgeS001G013082P06AtanDown)) = q11EdgeS001G013082P06AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_c5e8dcf7ada4eade : q11EdgeS001G013082P06AtanShifted.lo = N3.frac (10334991735010629517262205989623352178522140783485110664775838619076604454475554387682423587765138265470931276535370625921029301837768169492162766330284369655651) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G013082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b59858a4930676d6 : q11EdgeS001G013082P06AtanShifted.hi = N3.frac (10334991735151261581135576322950266284141599747216687929445395055053093871680805896902447366921141101641030957728062561063803007943483102744143284480273538730141) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G013082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G013082P06AtanShifted_exact : atanS q11EdgeS001G013082P06AtanReduced = q11EdgeS001G013082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G013082P06AtanReduced q11EdgeS001G013082P06AtanRatio q11EdgeS001G013082P06AtanIndex q11EdgeS001G013082P06AtanSeries q11EdgeS001G013082P06AtanShifted
    q11EdgeS001G013082P06AtanIndex_exact q11EdgeS001G013082P06AtanRatio_exact q11EdgeS001G013082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G013082P06AtanSeries.lo = N3.frac (10334991735010629517262205989623352178522140783485110664775838619076604454475554387682423587765138265470931276535370625921029301837768169492162766330284369655651) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a36c5f40d20d4d36
  have hBridge5 : q11EdgeS001G013082P06AtanSeries.hi = N3.frac (10334991735151261581135576322950266284141599747216687929445395055053093871680805896902447366921141101641030957728062561063803007943483102744143284480273538730141) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_73f14a48ea48083f
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (10334991735010629517262205989623352178522140783485110664775838619076604454475554387682423587765138265470931276535370625921029301837768169492162766330284369655651 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (10334991735010629517262205989623352178522140783485110664775838619076604454475554387682423587765138265470931276535370625921029301837768169492162766330284369655651 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G013082P06AtanSeries.lo) = N3.frac (10334991735010629517262205989623352178522140783485110664775838619076604454475554387682423587765138265470931276535370625921029301837768169492162766330284369655651) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (10334991735151261581135576322950266284141599747216687929445395055053093871680805896902447366921141101641030957728062561063803007943483102744143284480273538730141 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (10334991735151261581135576322950266284141599747216687929445395055053093871680805896902447366921141101641030957728062561063803007943483102744143284480273538730141 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G013082P06AtanSeries.hi) = N3.frac (10334991735151261581135576322950266284141599747216687929445395055053093871680805896902447366921141101641030957728062561063803007943483102744143284480273538730141) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G013082P06AtanShifted.lo = N3.frac (10334991735010629517262205989623352178522140783485110664775838619076604454475554387682423587765138265470931276535370625921029301837768169492162766330284369655651) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c5e8dcf7ada4eade
  have hBridge17 : q11EdgeS001G013082P06AtanShifted.hi = N3.frac (10334991735151261581135576322950266284141599747216687929445395055053093871680805896902447366921141101641030957728062561063803007943483102744143284480273538730141) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b59858a4930676d6
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (10334991735010629517262205989623352178522140783485110664775838619076604454475554387682423587765138265470931276535370625921029301837768169492162766330284369655651 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (10334991735010629517262205989623352178522140783485110664775838619076604454475554387682423587765138265470931276535370625921029301837768169492162766330284369655651 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G013082P06AtanSeries.lo) = q11EdgeS001G013082P06AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (10334991735151261581135576322950266284141599747216687929445395055053093871680805896902447366921141101641030957728062561063803007943483102744143284480273538730141 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (10334991735151261581135576322950266284141599747216687929445395055053093871680805896902447366921141101641030957728062561063803007943483102744143284480273538730141 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G013082P06AtanSeries.hi) = q11EdgeS001G013082P06AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G013082P06AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_7e9d66467baefcb0 : q11EdgeS001G013082P06AtanPositive.lo = N3.frac (4435150272130406927247958740165245327750983613506281858333435008138228763179454256133170481400154680120161160225814542811950723464118143348538382789272458991467426909075686807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G013082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_925f62bd4c8c5edc : q11EdgeS001G013082P06AtanPositive.hi = N3.frac (4435150272133089271010288458942489369044086989274335497904611741512135421306679855908819662020278951099846970862843808906447536036068828303709699279896071578935259336309062249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G013082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G013082P06AtanPositive_exact : atanP q11EdgeS001G013082P06AtanMagnitude = q11EdgeS001G013082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G013082P06AtanMagnitude q11EdgeS001G013082P06AtanReduced q11EdgeS001G013082P06AtanShifted q11EdgeS001G013082P06AtanPositive
    q11EdgeS001G013082P06AtanReduced_exact q11EdgeS001G013082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G013082P06AtanMagnitude = N3.frac (109723525859834241609) (7345359631250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (7345359631250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7345359631249999999 rfl
  have hInt7 : (1 : Int) * 7345359631250000000 < (109723525859834241609 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 102378166228584241608 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G013082P06AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G013082P06AtanShifted.lo = N3.frac (10334991735010629517262205989623352178522140783485110664775838619076604454475554387682423587765138265470931276535370625921029301837768169492162766330284369655651) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c5e8dcf7ada4eade
  have hBridge24 : q11EdgeS001G013082P06AtanShifted.hi = N3.frac (10334991735151261581135576322950266284141599747216687929445395055053093871680805896902447366921141101641030957728062561063803007943483102744143284480273538730141) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b59858a4930676d6
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (10334991735151261581135576322950266284141599747216687929445395055053093871680805896902447366921141101641030957728062561063803007943483102744143284480273538730141 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4435150272130406927247958740165245327750983613506281858333435008138228763179454256133170481400154680120161160225814542811950723464118143348538382789272458991467426909075686807 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G013082P06AtanShifted.hi) = N3.frac (4435150272130406927247958740165245327750983613506281858333435008138228763179454256133170481400154680120161160225814542811950723464118143348538382789272458991467426909075686807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (10334991735010629517262205989623352178522140783485110664775838619076604454475554387682423587765138265470931276535370625921029301837768169492162766330284369655651 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4435150272133089271010288458942489369044086989274335497904611741512135421306679855908819662020278951099846970862843808906447536036068828303709699279896071578935259336309062249 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G013082P06AtanShifted.lo) = N3.frac (4435150272133089271010288458942489369044086989274335497904611741512135421306679855908819662020278951099846970862843808906447536036068828303709699279896071578935259336309062249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G013082P06AtanPositive.lo = N3.frac (4435150272130406927247958740165245327750983613506281858333435008138228763179454256133170481400154680120161160225814542811950723464118143348538382789272458991467426909075686807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7e9d66467baefcb0
  have hBridge46 : q11EdgeS001G013082P06AtanPositive.hi = N3.frac (4435150272133089271010288458942489369044086989274335497904611741512135421306679855908819662020278951099846970862843808906447536036068828303709699279896071578935259336309062249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_925f62bd4c8c5edc
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4435150272130406927247958740165245327750983613506281858333435008138228763179454256133170481400154680120161160225814542811950723464118143348538382789272458991467426909075686807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4435150272130406927247958740165245327750983613506281858333435008138228763179454256133170481400154680120161160225814542811950723464118143348538382789272458991467426909075686807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G013082P06AtanShifted.hi) = q11EdgeS001G013082P06AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4435150272133089271010288458942489369044086989274335497904611741512135421306679855908819662020278951099846970862843808906447536036068828303709699279896071578935259336309062249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4435150272133089271010288458942489369044086989274335497904611741512135421306679855908819662020278951099846970862843808906447536036068828303709699279896071578935259336309062249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G013082P06AtanShifted.lo) = q11EdgeS001G013082P06AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G013082P06AtanValue_exact : atanI q11EdgeS001G013082P06AtanArgument = q11EdgeS001G013082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G013082P06AtanArgument q11EdgeS001G013082P06AtanMagnitude q11EdgeS001G013082P06AtanPositive q11EdgeS001G013082P06AtanValue
    q11EdgeS001G013082P06AtanMagnitude_exact q11EdgeS001G013082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G013082P06AtanArgument = N3.frac (109723525859834241609) (7345359631250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (7345359631250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7345359631249999999 rfl
  have hInt7 : (0 : Int) * 7345359631250000000 ≤ (109723525859834241609 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 109723525859834241609 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G013082P06AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G013082P06AtanPositive.lo = N3.frac (4435150272130406927247958740165245327750983613506281858333435008138228763179454256133170481400154680120161160225814542811950723464118143348538382789272458991467426909075686807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7e9d66467baefcb0
  have hBridge10 : q11EdgeS001G013082P06AtanPositive.hi = N3.frac (4435150272133089271010288458942489369044086989274335497904611741512135421306679855908819662020278951099846970862843808906447536036068828303709699279896071578935259336309062249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_925f62bd4c8c5edc
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1653612501199 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4435150272130406927247958740165245327750983613506281858333435008138228763179454256133170481400154680120161160225814542811950723464118143348538382789272458991467426909075686807 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1792265905270553875624618431210557047284139034422342901852055679885530119960371634652399042327375590377121475083157603700386254396896656163016601937220614080112748749737951232 rfl
  have hInt13 : (4435150272130406927247958740165245327750983613506281858333435008138228763179454256133170481400154680120161160225814542811950723464118143348538382789272458991467426909075686807 : Int) * 1099511627776 < ((1653612501199 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1156731693383080335070264166661427028947833784857854166993441513632276817220599671841938983849031464800112338647361264271817572025291494438727068568048224319887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS001G013082P06AtanPositive.lo) = N3.frac (1653612501199) 1099511627776 := root129_rdn_cert (1653612501199 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1653612501201 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4435150272133089271010288458942489369044086989274335497904611741512135421306679855908819662020278951099846970862843808906447536036068828303709699279896071578935259336309062249 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1792536462990868827717644022715225584425417679327882556729012608117882094881331318911531304430632417770031525863475362357261162633276289111713048820311385785878453218101428223 rfl
  have hInt17 : (4435150272133089271010288458942489369044086989274335497904611741512135421306679855908819662020278951099846970862843808906447536036068828303709699279896071578935259336309062249 : Int) * 1099511627776 ≤ (1653612501201 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1156461135662765382977238575156758491806555139952314512116484585399924842299639987582806721745774637407202287867043505614942663788911861490030621684957452614121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS001G013082P06AtanPositive.hi) = N3.frac (1653612501201) 1099511627776 := root129_rup_cert (1653612501201 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G013082P06AtanValue.lo = N3.frac (1653612501199) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G013082P06AtanValue.hi = N3.frac (1653612501201) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1653612501199 : Int) * 1099511627776 = (1653612501199 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G013082P06AtanPositive.lo) = q11EdgeS001G013082P06AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1653612501201 : Int) * 1099511627776 = (1653612501201 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G013082P06AtanPositive.hi) = q11EdgeS001G013082P06AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G013082P06 : EV := ⟨⟨((-861942620519 : Rat) / 1099511627776), ((-215485655129 : Rat) / 274877906944)⟩, ⟨((748119129679 : Rat) / 2199023255552), ((748119129681 : Rat) / 2199023255552)⟩, ⟨((1653612501199 : Rat) / 1099511627776), ((1653612501201 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G013082P06AtU_exact : edge q11EdgeS001G013082P06U q11EdgeS001G013082Y = q11EdgeS001G013082P06 := by
  refine q11Edge082_exact q11EdgeS001G013082P06U q11EdgeS001G013082Y q11EdgeS001G013082P06LogArgument q11EdgeS001G013082P06AtanArgument q11EdgeS001G013082P06LogValue q11EdgeS001G013082P06AtanValue q11EdgeS001G013082P06
    q11EdgeS001G013082P06LogArgument_exact q11EdgeS001G013082P06AtanArgument_exact q11EdgeS001G013082P06LogValue_exact q11EdgeS001G013082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G013082P06U = N3.frac (109723525859834241609) (78256693740363205000) := rfl
  have hBridge5 : q11EdgeS001G013082Y = N3.frac (1469071926250000) (15651338748072641) := rfl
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
  have hInt17 : 0 < (78256693740363205000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 78256693740363204999 rfl
  have hInt18 : (0 : Int) * 78256693740363205000 ≤ (109723525859834241609 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 109723525859834241609 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G013082P06U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (15651338748072641 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15651338748072640 rfl
  have hInt22 : (0 : Int) * 15651338748072641 ≤ (1469071926250000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1469071926250000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G013082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G013082P06LogValue.lo = N3.frac (748119129679) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G013082P06LogValue.hi = N3.frac (748119129681) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (748119129679 : Int) * (2199023255552 : Int) = (748119129679 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G013082P06LogValue.lo) = N3.frac (748119129679) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (748119129681 : Int) * (2199023255552 : Int) = (748119129681 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G013082P06LogValue.hi) = N3.frac (748119129681) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G013082P06AtanValue.lo = N3.frac (1653612501199) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G013082P06AtanValue.hi = N3.frac (1653612501201) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((748119129679 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1450904125873 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G013082P06LogValue.lo) - (1 : Rat)) = N3.frac (-1450904125873) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (78256693740363205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (172088289437669314886012764160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (109723525859834241609 : Int) * (-1450904125873 : Int) * (172088289437669314886012764160000 : Int) = (-159198316375366311042380030049657 : Int) * 78256693740363205000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G013082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G013082P06LogValue.lo) - (1 : Rat))) = N3.frac (-159198316375366311042380030049657) (172088289437669314886012764160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (15651338748072641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1075551808985433218037579776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1469071926250000 : Int) * (1653612501199 : Int) * (1075551808985433218037579776 : Int) = (151829731400468460285859375 : Int) * 15651338748072641 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G013082Y * q11EdgeS001G013082P06AtanValue.lo) = N3.frac (151829731400468460285859375) (1075551808985433218037579776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (172088289437669314886012764160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1075551808985433218037579776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (172088289437669314886012764160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-159198316375366311042380030049657 : Int) * 1075551808985433218037579776 + (151829731400468460285859375 : Int) * 172088289437669314886012764160000) * (172088289437669314886012764160000 : Int) = (-134905559351291357396642530049657 : Int) * 172088289437669314886012764160000 * 1075551808985433218037579776 := rfl
  have hBridge57 : ((q11EdgeS001G013082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G013082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS001G013082Y * q11EdgeS001G013082P06AtanValue.lo)) = N3.frac (-134905559351291357396642530049657) (172088289437669314886012764160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((748119129681 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1450904125871 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G013082P06LogValue.hi) - (1 : Rat)) = N3.frac (-1450904125871) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (78256693740363205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (172088289437669314886012764160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (109723525859834241609 : Int) * (-1450904125871 : Int) * (172088289437669314886012764160000 : Int) = (-159198316375146863990660361566439 : Int) * 78256693740363205000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G013082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G013082P06LogValue.hi) - (1 : Rat))) = N3.frac (-159198316375146863990660361566439) (172088289437669314886012764160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (15651338748072641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1075551808985433218037579776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (1469071926250000 : Int) * (1653612501201 : Int) * (1075551808985433218037579776 : Int) = (151829731400652094276640625 : Int) * 15651338748072641 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G013082Y * q11EdgeS001G013082P06AtanValue.hi) = N3.frac (151829731400652094276640625) (1075551808985433218037579776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (172088289437669314886012764160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1075551808985433218037579776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (172088289437669314886012764160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-159198316375146863990660361566439 : Int) * 1075551808985433218037579776 + (151829731400652094276640625 : Int) * 172088289437669314886012764160000) * (172088289437669314886012764160000 : Int) = (-134905559351042528906397861566439 : Int) * 172088289437669314886012764160000 * 1075551808985433218037579776 := rfl
  have hBridge77 : ((q11EdgeS001G013082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G013082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS001G013082Y * q11EdgeS001G013082P06AtanValue.hi)) = N3.frac (-134905559351042528906397861566439) (172088289437669314886012764160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (172088289437669314886012764160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-861942620519 : Int) * 172088289437669314886012764160000 ≤ (-134905559351291357396642530049657 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 166699205782211827263761618567168 rfl
  have hInt80 : (-134905559351291357396642530049657 : Int) * 1099511627776 < ((-861942620519 : Int)+1) * 172088289437669314886012764160000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5389083655457487622251145592831 rfl
  have hBridge81 : (rdn ((q11EdgeS001G013082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G013082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS001G013082Y * q11EdgeS001G013082P06AtanValue.lo))) = N3.frac (-861942620519) 1099511627776 := root129_rdn_cert (-861942620519 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (172088289437669314886012764160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-861942620516 : Int)-1) * 172088289437669314886012764160000 < (-134905559351042528906397861566439 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 96112445252833177980244208910335 rfl
  have hInt84 : (-134905559351042528906397861566439 : Int) * 1099511627776 ≤ (-861942620516 : Int) * 172088289437669314886012764160000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 75975844184836136905768555249664 rfl
  have hBridge85 : (rup ((q11EdgeS001G013082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G013082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS001G013082Y * q11EdgeS001G013082P06AtanValue.hi))) = N3.frac (-861942620516) 1099511627776 := root129_rup_cert (-861942620516 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G013082P06.g.lo = N3.frac (-861942620519) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-861942620519 : Int) * 1099511627776 = (-861942620519 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G013082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G013082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS001G013082Y * q11EdgeS001G013082P06AtanValue.lo))) = q11EdgeS001G013082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G013082P06.g.hi = N3.frac (-215485655129) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-861942620516 : Int) * 274877906944 = (-215485655129 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G013082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G013082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS001G013082Y * q11EdgeS001G013082P06AtanValue.hi))) = q11EdgeS001G013082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G013082P06.l.lo = N3.frac (748119129679) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (748119129679 : Int) * 2199023255552 = (748119129679 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G013082P06LogValue.lo) = q11EdgeS001G013082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G013082P06.l.hi = N3.frac (748119129681) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (748119129681 : Int) * 2199023255552 = (748119129681 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G013082P06LogValue.hi) = q11EdgeS001G013082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G013082P06.a.lo = N3.frac (1653612501199) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1653612501199 : Int) * 1099511627776 = (1653612501199 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G013082P06AtanValue.lo = q11EdgeS001G013082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G013082P06.a.hi = N3.frac (1653612501201) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1653612501201 : Int) * 1099511627776 = (1653612501201 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G013082P06AtanValue.hi = q11EdgeS001G013082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G013082P06_exact : edge (q11EdgeS001G013082X - pinnedEdge 6) q11EdgeS001G013082Y = q11EdgeS001G013082P06 := by
  rw [q11EdgeS001G013082P06U_exact]
  exact q11EdgeS001G013082P06AtU_exact

end Li2Lean.P0.Q11Data
end
