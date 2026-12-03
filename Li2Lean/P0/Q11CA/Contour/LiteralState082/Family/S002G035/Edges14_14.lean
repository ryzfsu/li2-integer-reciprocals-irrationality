/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G035.Coordinates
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
def q11EdgeS002G035082E0U : Rat := ((12026075385784877162801 : Rat) / 5039444834987502245000)
def q11EdgeS002G035082E0LogArgument : Rat := ((145660752480370684696258019667456547458165601 : Rat) / 25396004244882213731232465343880040025000000)
def q11EdgeS002G035082E0AtanArgument : Rat := ((12026075385784877162801 : Rat) / 1016987362650000000000)
theorem q11EdgeS002G035082E0U_exact : q11EdgeS002G035082X = q11EdgeS002G035082E0U := by
  have hBridge1 : q11EdgeS002G035082X = N3.frac (12026075385784877162801) (5039444834987502245000) := rfl
  have hBridge2 : q11EdgeS002G035082E0U = N3.frac (12026075385784877162801) (5039444834987502245000) := rfl
  have hInt3 : (5039444834987502245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5039444834987502245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12026075385784877162801 : Int) * 5039444834987502245000 = (12026075385784877162801 : Int) * 5039444834987502245000 := rfl
  have hBridge6 : q11EdgeS002G035082X = q11EdgeS002G035082E0U := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11EdgeS002G035082E0LogArgument_exact : q11EdgeS002G035082E0U ^ 2 + q11EdgeS002G035082Y ^ 2 = q11EdgeS002G035082E0LogArgument := by
  have hBridge1 : q11EdgeS002G035082E0U = N3.frac (12026075385784877162801) (5039444834987502245000) := rfl
  have hInt2 : (5039444834987502245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5039444834987502245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25396004244882213731232465343880040025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12026075385784877162801 : Int) * (12026075385784877162801 : Int) * (25396004244882213731232465343880040025000000 : Int) = (144626489184580882081235519667456547458165601 : Int) * 5039444834987502245000 * 5039444834987502245000 := rfl
  have hBridge6 : (q11EdgeS002G035082E0U * q11EdgeS002G035082E0U) = N3.frac (144626489184580882081235519667456547458165601) (25396004244882213731232465343880040025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082E0U ^ 2) = (q11EdgeS002G035082E0U * q11EdgeS002G035082E0U) := pow_two q11EdgeS002G035082E0U
  have hBridge8 : (q11EdgeS002G035082E0U ^ 2) = N3.frac (144626489184580882081235519667456547458165601) (25396004244882213731232465343880040025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G035082Y = N3.frac (203397472530000000) (1007888966997500449) := rfl
  have hInt10 : (1007888966997500449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1007888966997500449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1015840169795288549249298613755201601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (203397472530000000 : Int) * (203397472530000000 : Int) * (1015840169795288549249298613755201601 : Int) = (41370531831592104600900000000000000 : Int) * 1007888966997500449 * 1007888966997500449 := rfl
  have hBridge14 : (q11EdgeS002G035082Y * q11EdgeS002G035082Y) = N3.frac (41370531831592104600900000000000000) (1015840169795288549249298613755201601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G035082Y ^ 2) = (q11EdgeS002G035082Y * q11EdgeS002G035082Y) := pow_two q11EdgeS002G035082Y
  have hBridge16 : (q11EdgeS002G035082Y ^ 2) = N3.frac (41370531831592104600900000000000000) (1015840169795288549249298613755201601) := hBridge15.trans hBridge14
  have hInt17 : (25396004244882213731232465343880040025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1015840169795288549249298613755201601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25396004244882213731232465343880040025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((144626489184580882081235519667456547458165601 : Int) * 1015840169795288549249298613755201601 + (41370531831592104600900000000000000 : Int) * 25396004244882213731232465343880040025000000) * (25396004244882213731232465343880040025000000 : Int) = (145660752480370684696258019667456547458165601 : Int) * 25396004244882213731232465343880040025000000 * 1015840169795288549249298613755201601 := rfl
  have hBridge21 : ((q11EdgeS002G035082E0U ^ 2) + (q11EdgeS002G035082Y ^ 2)) = N3.frac (145660752480370684696258019667456547458165601) (25396004244882213731232465343880040025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G035082E0LogArgument = N3.frac (145660752480370684696258019667456547458165601) (25396004244882213731232465343880040025000000) := rfl
  have hInt23 : (25396004244882213731232465343880040025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25396004244882213731232465343880040025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (145660752480370684696258019667456547458165601 : Int) * 25396004244882213731232465343880040025000000 = (145660752480370684696258019667456547458165601 : Int) * 25396004244882213731232465343880040025000000 := rfl
  have hBridge26 : ((q11EdgeS002G035082E0U ^ 2) + (q11EdgeS002G035082Y ^ 2)) = q11EdgeS002G035082E0LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G035082E0AtanArgument_exact : q11EdgeS002G035082E0U / q11EdgeS002G035082Y = q11EdgeS002G035082E0AtanArgument := by
  have hBridge1 : q11EdgeS002G035082E0U = N3.frac (12026075385784877162801) (5039444834987502245000) := rfl
  have hBridge2 : q11EdgeS002G035082Y = N3.frac (203397472530000000) (1007888966997500449) := rfl
  have hInt3 : (5039444834987502245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1007888966997500449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1016987362650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (203397472530000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (12026075385784877162801 : Int) * 1007888966997500449 * (1016987362650000000000 : Int) = (12026075385784877162801 : Int) * 5039444834987502245000 * (203397472530000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G035082E0U / q11EdgeS002G035082Y) = N3.frac (12026075385784877162801) (1016987362650000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G035082E0AtanArgument = N3.frac (12026075385784877162801) (1016987362650000000000) := rfl
  have hInt10 : (1016987362650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1016987362650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12026075385784877162801 : Int) * 1016987362650000000000 = (12026075385784877162801 : Int) * 1016987362650000000000 := rfl
  have hBridge13 : (q11EdgeS002G035082E0U / q11EdgeS002G035082Y) = q11EdgeS002G035082E0AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G035082E0LogK : Int := 3
def q11EdgeS002G035082E0LogDown : Rat := ((788291779675 : Rat) / 1099511627776)
def q11EdgeS002G035082E0LogUp : Rat := ((197072944919 : Rat) / 274877906944)
def q11EdgeS002G035082E0LogY : Rat := ((-311219848101 : Rat) / 1887803407451)
theorem q11EdgeS002G035082E0LogK_exact : logRed q11EdgeS002G035082E0LogArgument = q11EdgeS002G035082E0LogK := by
  have hBridge1 : q11EdgeS002G035082E0LogArgument = N3.frac (145660752480370684696258019667456547458165601) (25396004244882213731232465343880040025000000) := rfl
  have hInt2 : (25396004244882213731232465343880040025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-11755309135085548358249844524680270625805599 : Int) * 145660752480370684696258019667456547458165601 + (67423487480358074623162642485223914272292855 : Int) * 25396004244882213731232465343880040025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G035082E0LogArgument.num = (145660752480370684696258019667456547458165601 : Int) ∧ q11EdgeS002G035082E0LogArgument.den = (25396004244882213731232465343880040025000000 : Nat) := N3.canonical hInt2 (-11755309135085548358249844524680270625805599) (67423487480358074623162642485223914272292855) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 145660752480370684696258019667456547458165601 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (145660752480370684696258019667456547458165601 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 145660752480370684696258019667456547458165601 = 146 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25396004244882213731232465343880040025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25396004244882213731232465343880040025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25396004244882213731232465343880040025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (25396004244882213731232465343880040025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (101584016979528854924929861375520160100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (145660752480370684696258019667456547458165601 : Int) * 1 * (101584016979528854924929861375520160100000000 : Int) = (145660752480370684696258019667456547458165601 : Int) * 25396004244882213731232465343880040025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS002G035082E0LogArgument / pow2z (2 : Int)) = N3.frac (145660752480370684696258019667456547458165601) (101584016979528854924929861375520160100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (101584016979528854924929861375520160100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 101584016979528854924929861375520160099999999 rfl
  have hInt41 : (4 : Int) * 101584016979528854924929861375520160100000000 < (145660752480370684696258019667456547458165601 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30646189522996634389054613500289001974496802 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G035082E0LogArgument / pow2z (2 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (146 : Int) - 144 = 2 := rfl
  have he : (Nat.log2 q11EdgeS002G035082E0LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G035082E0LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 145660752480370684696258019667456547458165601 : Int) - (Nat.log2 25396004244882213731232465343880040025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS002G035082E0LogArgument (2) he hBridge42
theorem q11EdgeS002G035082E0LogDown_exact : rdn (q11EdgeS002G035082E0LogArgument / pow2z q11EdgeS002G035082E0LogK) = q11EdgeS002G035082E0LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G035082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS002G035082E0LogK]
  have hBridge8 : pow2z q11EdgeS002G035082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G035082E0LogArgument = N3.frac (145660752480370684696258019667456547458165601) (25396004244882213731232465343880040025000000) := rfl
  have hInt10 : (25396004244882213731232465343880040025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (203168033959057709849859722751040320200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (145660752480370684696258019667456547458165601 : Int) * 1 * (203168033959057709849859722751040320200000000 : Int) = (145660752480370684696258019667456547458165601 : Int) * 25396004244882213731232465343880040025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS002G035082E0LogArgument / pow2z q11EdgeS002G035082E0LogK) = N3.frac (145660752480370684696258019667456547458165601) (203168033959057709849859722751040320200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (203168033959057709849859722751040320200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (788291779675 : Int) * 203168033959057709849859722751040320200000000 ≤ (145660752480370684696258019667456547458165601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 112962834678609444139709741336803283479333376 rfl
  have hInt18 : (145660752480370684696258019667456547458165601 : Int) * 1099511627776 < ((788291779675 : Int)+1) * 203168033959057709849859722751040320200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 90205199280448265710149981414237036720666623 rfl
  have hBridge19 : (rdn (q11EdgeS002G035082E0LogArgument / pow2z q11EdgeS002G035082E0LogK)) = N3.frac (788291779675) 1099511627776 := root129_rdn_cert (788291779675 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G035082E0LogDown = N3.frac (788291779675) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (788291779675 : Int) * 1099511627776 = (788291779675 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G035082E0LogArgument / pow2z q11EdgeS002G035082E0LogK)) = q11EdgeS002G035082E0LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G035082E0LogUp_exact : rup (q11EdgeS002G035082E0LogArgument / pow2z q11EdgeS002G035082E0LogK) = q11EdgeS002G035082E0LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G035082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS002G035082E0LogK]
  have hBridge8 : pow2z q11EdgeS002G035082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G035082E0LogArgument = N3.frac (145660752480370684696258019667456547458165601) (25396004244882213731232465343880040025000000) := rfl
  have hInt10 : (25396004244882213731232465343880040025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (203168033959057709849859722751040320200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (145660752480370684696258019667456547458165601 : Int) * 1 * (203168033959057709849859722751040320200000000 : Int) = (145660752480370684696258019667456547458165601 : Int) * 25396004244882213731232465343880040025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS002G035082E0LogArgument / pow2z q11EdgeS002G035082E0LogK) = N3.frac (145660752480370684696258019667456547458165601) (203168033959057709849859722751040320200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (203168033959057709849859722751040320200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((788291779676 : Int)-1) * 203168033959057709849859722751040320200000000 < (145660752480370684696258019667456547458165601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 112962834678609444139709741336803283479333375 rfl
  have hInt18 : (145660752480370684696258019667456547458165601 : Int) * 1099511627776 ≤ (788291779676 : Int) * 203168033959057709849859722751040320200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 90205199280448265710149981414237036720666624 rfl
  have hBridge19 : (rup (q11EdgeS002G035082E0LogArgument / pow2z q11EdgeS002G035082E0LogK)) = N3.frac (788291779676) 1099511627776 := root129_rup_cert (788291779676 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G035082E0LogUp = N3.frac (197072944919) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (788291779676 : Int) * 274877906944 = (197072944919 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G035082E0LogArgument / pow2z q11EdgeS002G035082E0LogK)) = q11EdgeS002G035082E0LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G035082E0LogY_exact : logCoordinate q11EdgeS002G035082E0LogDown = q11EdgeS002G035082E0LogY := by
  have hBridge1 : q11EdgeS002G035082E0LogDown = N3.frac (788291779675) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((788291779675 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-311219848101 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G035082E0LogDown - (1 : Rat)) = N3.frac (-311219848101) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((788291779675 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1887803407451 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G035082E0LogDown + (1 : Rat)) = N3.frac (1887803407451) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1887803407451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1887803407451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-311219848101 : Int) * 1099511627776 * (1887803407451 : Int) = (-311219848101 : Int) * 1099511627776 * (1887803407451 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G035082E0LogDown - (1 : Rat)) / (q11EdgeS002G035082E0LogDown + (1 : Rat))) = N3.frac (-311219848101) (1887803407451) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G035082E0LogDown = ((q11EdgeS002G035082E0LogDown - (1 : Rat)) / (q11EdgeS002G035082E0LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G035082E0LogDown = N3.frac (-311219848101) (1887803407451) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G035082E0LogY = N3.frac (-311219848101) (1887803407451) := rfl
  have hInt23 : (1887803407451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1887803407451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-311219848101 : Int) * 1887803407451 = (-311219848101 : Int) * 1887803407451 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G035082E0LogDown = q11EdgeS002G035082E0LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G035082E0LogH0 : Rat := ((223362345060378294180519078388902826350235114764561554494417619414447098062287439385615666611599493833146635400654626207824812 : Rat) / 221323936476392409915680265575807761017472458853805241510798911371758539559283059194382691998663308854914184106239162486995385)
def q11EdgeS002G035082E0LogH1 : Rat := ((63136124711876037756831044775269765633104581789830685440164400866609339057031373125640991713571486081 : Rat) / 186309975794506091993793333892211383316409435876128759102514154530244782388562833960213130043313189155)
def q11EdgeS002G035082E0LogH2 : Rat := ((3554349822100028553399075050961558934147102068627251315354762900728366804832 : Rat) / 17426144999735840690485288032484594912961721979875270555031521190257404397385)
def q11EdgeS002G035082E0LogH3 : Rat := ((142726402086901057949955227499254166488942646684871 : Rat) / 977952559727957665704219886867989513527962029399677)
def q11EdgeS002G035082E0LogH4 : Rat := ((40073538901687755165247220 : Rat) / 352816368813177025909422699)
def q11EdgeS002G035082E0LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G035082E0LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G035082E0LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G035082E0LogP1 : Rat := ((96857793852009513306201 : Rat) / 3563801705183606322317401)
def q11EdgeS002G035082E0LogP2 : Rat := ((9381432229878371873605734913055498873985052401 : Rat) / 12700682593869580074080777751532331344518987394801)
def q11EdgeS002G035082E0LogP3 : Rat := ((908664828958157266404506035306309610797639864258770669168587743238601 : Rat) / 45262714285028157637624124759700246527173303843831871571510444650019232201)
def q11EdgeS002G035082E0LogP4 : Rat := ((88011270683800680849955449053480389153764176700668099341151981629853960952173216378715864801 : Rat) / 161307338350221724669950938434815050490397779979332258963215718208004140596158297801050329041829601)
def q11EdgeS002G035082E0LogP5 : Rat := ((8524577512544974699789383118333469958904081571262580674542653782455990983932573751178901914700962755853028430931001 : Rat) / 574867367471149116664104585911188989655772620399494133794282886679892310543592361543851148048476126895880997678543279187001)
def q11EdgeS002G035082E0LogP6 : Rat := ((825671771385557200266866657156895049523180051187289175750747566574260818375179507343509469471066918910987929615055841958422457192016437201 : Rat) / 2048713304448092043438443443295569653133259716382424728559148644856086028542920935905028467110574153838375134609785938369252571990216719177555304401)
theorem q11EdgeS002G035082E0LogH6_exact : hsum (q11EdgeS002G035082E0LogY ^ 2) 6 0 = q11EdgeS002G035082E0LogH6 := by
  have hBridge1 : q11EdgeS002G035082E0LogY = N3.frac (-311219848101) (1887803407451) := rfl
  have hInt2 : (1887803407451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1887803407451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3563801705183606322317401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-311219848101 : Int) * (-311219848101 : Int) * (3563801705183606322317401 : Int) = (96857793852009513306201 : Int) * 1887803407451 * 1887803407451 := rfl
  have hBridge6 : (q11EdgeS002G035082E0LogY * q11EdgeS002G035082E0LogY) = N3.frac (96857793852009513306201) (3563801705183606322317401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082E0LogY ^ 2) = (q11EdgeS002G035082E0LogY * q11EdgeS002G035082E0LogY) := pow_two q11EdgeS002G035082E0LogY
  have hBridge8 : (q11EdgeS002G035082E0LogY ^ 2) = N3.frac (96857793852009513306201) (3563801705183606322317401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G035082E0LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G035082E0LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G035082E0LogH5_exact : hsum (q11EdgeS002G035082E0LogY ^ 2) 5 1 = q11EdgeS002G035082E0LogH5 := by
  have hBridge1 : q11EdgeS002G035082E0LogY = N3.frac (-311219848101) (1887803407451) := rfl
  have hInt2 : (1887803407451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1887803407451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3563801705183606322317401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-311219848101 : Int) * (-311219848101 : Int) * (3563801705183606322317401 : Int) = (96857793852009513306201 : Int) * 1887803407451 * 1887803407451 := rfl
  have hBridge6 : (q11EdgeS002G035082E0LogY * q11EdgeS002G035082E0LogY) = N3.frac (96857793852009513306201) (3563801705183606322317401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082E0LogY ^ 2) = (q11EdgeS002G035082E0LogY * q11EdgeS002G035082E0LogY) := pow_two q11EdgeS002G035082E0LogY
  have hBridge8 : (q11EdgeS002G035082E0LogY ^ 2) = N3.frac (96857793852009513306201) (3563801705183606322317401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G035082E0LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G035082E0LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3563801705183606322317401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (96857793852009513306201 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3563801705183606322317401 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G035082E0LogY ^ 2) * q11EdgeS002G035082E0LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G035082E0LogY ^ 2) * q11EdgeS002G035082E0LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G035082E0LogY ^ 2) * q11EdgeS002G035082E0LogH6)) = q11EdgeS002G035082E0LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G035082E0LogY ^ 2) 5 0 q11EdgeS002G035082E0LogH6 q11EdgeS002G035082E0LogH5 q11EdgeS002G035082E0LogH6_exact hBridge32
theorem q11EdgeS002G035082E0LogH4_exact : hsum (q11EdgeS002G035082E0LogY ^ 2) 4 2 = q11EdgeS002G035082E0LogH4 := by
  have hBridge1 : q11EdgeS002G035082E0LogY = N3.frac (-311219848101) (1887803407451) := rfl
  have hInt2 : (1887803407451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1887803407451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3563801705183606322317401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-311219848101 : Int) * (-311219848101 : Int) * (3563801705183606322317401 : Int) = (96857793852009513306201 : Int) * 1887803407451 * 1887803407451 := rfl
  have hBridge6 : (q11EdgeS002G035082E0LogY * q11EdgeS002G035082E0LogY) = N3.frac (96857793852009513306201) (3563801705183606322317401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082E0LogY ^ 2) = (q11EdgeS002G035082E0LogY * q11EdgeS002G035082E0LogY) := pow_two q11EdgeS002G035082E0LogY
  have hBridge8 : (q11EdgeS002G035082E0LogY ^ 2) = N3.frac (96857793852009513306201) (3563801705183606322317401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G035082E0LogH4 = N3.frac (40073538901687755165247220) (352816368813177025909422699) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G035082E0LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3563801705183606322317401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (39201818757019669545491411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (96857793852009513306201 : Int) * (1 : Int) * (39201818757019669545491411 : Int) = (96857793852009513306201 : Int) * 3563801705183606322317401 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G035082E0LogY ^ 2) * q11EdgeS002G035082E0LogH5) = N3.frac (96857793852009513306201) (39201818757019669545491411) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (39201818757019669545491411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (352816368813177025909422699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 39201818757019669545491411 + (96857793852009513306201 : Int) * 9) * (352816368813177025909422699 : Int) = (40073538901687755165247220 : Int) * 9 * 39201818757019669545491411 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G035082E0LogY ^ 2) * q11EdgeS002G035082E0LogH5)) = N3.frac (40073538901687755165247220) (352816368813177025909422699) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (352816368813177025909422699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (352816368813177025909422699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (40073538901687755165247220 : Int) * 352816368813177025909422699 = (40073538901687755165247220 : Int) * 352816368813177025909422699 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G035082E0LogY ^ 2) * q11EdgeS002G035082E0LogH5)) = q11EdgeS002G035082E0LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G035082E0LogY ^ 2) 4 1 q11EdgeS002G035082E0LogH5 q11EdgeS002G035082E0LogH4 q11EdgeS002G035082E0LogH5_exact hBridge32
theorem q11EdgeS002G035082E0LogH3_exact : hsum (q11EdgeS002G035082E0LogY ^ 2) 3 3 = q11EdgeS002G035082E0LogH3 := by
  have hBridge1 : q11EdgeS002G035082E0LogY = N3.frac (-311219848101) (1887803407451) := rfl
  have hInt2 : (1887803407451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1887803407451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3563801705183606322317401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-311219848101 : Int) * (-311219848101 : Int) * (3563801705183606322317401 : Int) = (96857793852009513306201 : Int) * 1887803407451 * 1887803407451 := rfl
  have hBridge6 : (q11EdgeS002G035082E0LogY * q11EdgeS002G035082E0LogY) = N3.frac (96857793852009513306201) (3563801705183606322317401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082E0LogY ^ 2) = (q11EdgeS002G035082E0LogY * q11EdgeS002G035082E0LogY) := pow_two q11EdgeS002G035082E0LogY
  have hBridge8 : (q11EdgeS002G035082E0LogY ^ 2) = N3.frac (96857793852009513306201) (3563801705183606322317401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G035082E0LogH3 = N3.frac (142726402086901057949955227499254166488942646684871) (977952559727957665704219886867989513527962029399677) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G035082E0LogH4 = N3.frac (40073538901687755165247220) (352816368813177025909422699) := rfl
  have hInt19 : (3563801705183606322317401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (352816368813177025909422699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (139707508532565380814888555266855644789708861342811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (96857793852009513306201 : Int) * (40073538901687755165247220 : Int) * (139707508532565380814888555266855644789708861342811 : Int) = (431270507762239590723810318914074528461969334580 : Int) * 3563801705183606322317401 * 352816368813177025909422699 := rfl
  have hBridge23 : ((q11EdgeS002G035082E0LogY ^ 2) * q11EdgeS002G035082E0LogH4) = N3.frac (431270507762239590723810318914074528461969334580) (139707508532565380814888555266855644789708861342811) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (139707508532565380814888555266855644789708861342811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (977952559727957665704219886867989513527962029399677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 139707508532565380814888555266855644789708861342811 + (431270507762239590723810318914074528461969334580 : Int) * 7) * (977952559727957665704219886867989513527962029399677 : Int) = (142726402086901057949955227499254166488942646684871 : Int) * 7 * 139707508532565380814888555266855644789708861342811 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G035082E0LogY ^ 2) * q11EdgeS002G035082E0LogH4)) = N3.frac (142726402086901057949955227499254166488942646684871) (977952559727957665704219886867989513527962029399677) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (977952559727957665704219886867989513527962029399677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (977952559727957665704219886867989513527962029399677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (142726402086901057949955227499254166488942646684871 : Int) * 977952559727957665704219886867989513527962029399677 = (142726402086901057949955227499254166488942646684871 : Int) * 977952559727957665704219886867989513527962029399677 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G035082E0LogY ^ 2) * q11EdgeS002G035082E0LogH4)) = q11EdgeS002G035082E0LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G035082E0LogY ^ 2) 3 2 q11EdgeS002G035082E0LogH4 q11EdgeS002G035082E0LogH3 q11EdgeS002G035082E0LogH4_exact hBridge32
theorem q11EdgeS002G035082E0LogH2_exact : hsum (q11EdgeS002G035082E0LogY ^ 2) 2 4 = q11EdgeS002G035082E0LogH2 := by
  have hBridge1 : q11EdgeS002G035082E0LogY = N3.frac (-311219848101) (1887803407451) := rfl
  have hInt2 : (1887803407451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1887803407451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3563801705183606322317401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-311219848101 : Int) * (-311219848101 : Int) * (3563801705183606322317401 : Int) = (96857793852009513306201 : Int) * 1887803407451 * 1887803407451 := rfl
  have hBridge6 : (q11EdgeS002G035082E0LogY * q11EdgeS002G035082E0LogY) = N3.frac (96857793852009513306201) (3563801705183606322317401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082E0LogY ^ 2) = (q11EdgeS002G035082E0LogY * q11EdgeS002G035082E0LogY) := pow_two q11EdgeS002G035082E0LogY
  have hBridge8 : (q11EdgeS002G035082E0LogY ^ 2) = N3.frac (96857793852009513306201) (3563801705183606322317401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G035082E0LogH2 = N3.frac (3554349822100028553399075050961558934147102068627251315354762900728366804832) (17426144999735840690485288032484594912961721979875270555031521190257404397385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G035082E0LogH3 = N3.frac (142726402086901057949955227499254166488942646684871) (977952559727957665704219886867989513527962029399677) := rfl
  have hInt19 : (3563801705183606322317401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (977952559727957665704219886867989513527962029399677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3485228999947168138097057606496918982592344395975054111006304238051480879477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (96857793852009513306201 : Int) * (142726402086901057949955227499254166488942646684871 : Int) * (3485228999947168138097057606496918982592344395975054111006304238051480879477 : Int) = (13824164430572083060403488892927990310951534530439440869691732535377185071 : Int) * 3563801705183606322317401 * 977952559727957665704219886867989513527962029399677 := rfl
  have hBridge23 : ((q11EdgeS002G035082E0LogY ^ 2) * q11EdgeS002G035082E0LogH3) = N3.frac (13824164430572083060403488892927990310951534530439440869691732535377185071) (3485228999947168138097057606496918982592344395975054111006304238051480879477) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3485228999947168138097057606496918982592344395975054111006304238051480879477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (17426144999735840690485288032484594912961721979875270555031521190257404397385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3485228999947168138097057606496918982592344395975054111006304238051480879477 + (13824164430572083060403488892927990310951534530439440869691732535377185071 : Int) * 5) * (17426144999735840690485288032484594912961721979875270555031521190257404397385 : Int) = (3554349822100028553399075050961558934147102068627251315354762900728366804832 : Int) * 5 * 3485228999947168138097057606496918982592344395975054111006304238051480879477 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G035082E0LogY ^ 2) * q11EdgeS002G035082E0LogH3)) = N3.frac (3554349822100028553399075050961558934147102068627251315354762900728366804832) (17426144999735840690485288032484594912961721979875270555031521190257404397385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (17426144999735840690485288032484594912961721979875270555031521190257404397385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (17426144999735840690485288032484594912961721979875270555031521190257404397385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3554349822100028553399075050961558934147102068627251315354762900728366804832 : Int) * 17426144999735840690485288032484594912961721979875270555031521190257404397385 = (3554349822100028553399075050961558934147102068627251315354762900728366804832 : Int) * 17426144999735840690485288032484594912961721979875270555031521190257404397385 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G035082E0LogY ^ 2) * q11EdgeS002G035082E0LogH3)) = q11EdgeS002G035082E0LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G035082E0LogY ^ 2) 2 3 q11EdgeS002G035082E0LogH3 q11EdgeS002G035082E0LogH2 q11EdgeS002G035082E0LogH3_exact hBridge32
theorem q11EdgeS002G035082E0LogH1_exact : hsum (q11EdgeS002G035082E0LogY ^ 2) 1 5 = q11EdgeS002G035082E0LogH1 := by
  have hBridge1 : q11EdgeS002G035082E0LogY = N3.frac (-311219848101) (1887803407451) := rfl
  have hInt2 : (1887803407451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1887803407451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3563801705183606322317401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-311219848101 : Int) * (-311219848101 : Int) * (3563801705183606322317401 : Int) = (96857793852009513306201 : Int) * 1887803407451 * 1887803407451 := rfl
  have hBridge6 : (q11EdgeS002G035082E0LogY * q11EdgeS002G035082E0LogY) = N3.frac (96857793852009513306201) (3563801705183606322317401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082E0LogY ^ 2) = (q11EdgeS002G035082E0LogY * q11EdgeS002G035082E0LogY) := pow_two q11EdgeS002G035082E0LogY
  have hBridge8 : (q11EdgeS002G035082E0LogY ^ 2) = N3.frac (96857793852009513306201) (3563801705183606322317401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G035082E0LogH1 = N3.frac (63136124711876037756831044775269765633104581789830685440164400866609339057031373125640991713571486081) (186309975794506091993793333892211383316409435876128759102514154530244782388562833960213130043313189155) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G035082E0LogH2 = N3.frac (3554349822100028553399075050961558934147102068627251315354762900728366804832) (17426144999735840690485288032484594912961721979875270555031521190257404397385) := rfl
  have hInt19 : (3563801705183606322317401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (17426144999735840690485288032484594912961721979875270555031521190257404397385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (62103325264835363997931111297403794438803145292042919700838051510081594129520944653404376681104396385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (96857793852009513306201 : Int) * (3554349822100028553399075050961558934147102068627251315354762900728366804832 : Int) * (62103325264835363997931111297403794438803145292042919700838051510081594129520944653404376681104396385 : Int) = (344266482346891252966644492621990398100478832595921913108783118842581642503476157412205010822363232 : Int) * 3563801705183606322317401 * 17426144999735840690485288032484594912961721979875270555031521190257404397385 := rfl
  have hBridge23 : ((q11EdgeS002G035082E0LogY ^ 2) * q11EdgeS002G035082E0LogH2) = N3.frac (344266482346891252966644492621990398100478832595921913108783118842581642503476157412205010822363232) (62103325264835363997931111297403794438803145292042919700838051510081594129520944653404376681104396385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (62103325264835363997931111297403794438803145292042919700838051510081594129520944653404376681104396385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (186309975794506091993793333892211383316409435876128759102514154530244782388562833960213130043313189155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 62103325264835363997931111297403794438803145292042919700838051510081594129520944653404376681104396385 + (344266482346891252966644492621990398100478832595921913108783118842581642503476157412205010822363232 : Int) * 3) * (186309975794506091993793333892211383316409435876128759102514154530244782388562833960213130043313189155 : Int) = (63136124711876037756831044775269765633104581789830685440164400866609339057031373125640991713571486081 : Int) * 3 * 62103325264835363997931111297403794438803145292042919700838051510081594129520944653404376681104396385 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G035082E0LogY ^ 2) * q11EdgeS002G035082E0LogH2)) = N3.frac (63136124711876037756831044775269765633104581789830685440164400866609339057031373125640991713571486081) (186309975794506091993793333892211383316409435876128759102514154530244782388562833960213130043313189155) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (186309975794506091993793333892211383316409435876128759102514154530244782388562833960213130043313189155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (186309975794506091993793333892211383316409435876128759102514154530244782388562833960213130043313189155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (63136124711876037756831044775269765633104581789830685440164400866609339057031373125640991713571486081 : Int) * 186309975794506091993793333892211383316409435876128759102514154530244782388562833960213130043313189155 = (63136124711876037756831044775269765633104581789830685440164400866609339057031373125640991713571486081 : Int) * 186309975794506091993793333892211383316409435876128759102514154530244782388562833960213130043313189155 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G035082E0LogY ^ 2) * q11EdgeS002G035082E0LogH2)) = q11EdgeS002G035082E0LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G035082E0LogY ^ 2) 1 4 q11EdgeS002G035082E0LogH2 q11EdgeS002G035082E0LogH1 q11EdgeS002G035082E0LogH2_exact hBridge32
theorem q11EdgeS002G035082E0LogH0_exact : hsum (q11EdgeS002G035082E0LogY ^ 2) 0 6 = q11EdgeS002G035082E0LogH0 := by
  have hBridge1 : q11EdgeS002G035082E0LogY = N3.frac (-311219848101) (1887803407451) := rfl
  have hInt2 : (1887803407451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1887803407451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3563801705183606322317401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-311219848101 : Int) * (-311219848101 : Int) * (3563801705183606322317401 : Int) = (96857793852009513306201 : Int) * 1887803407451 * 1887803407451 := rfl
  have hBridge6 : (q11EdgeS002G035082E0LogY * q11EdgeS002G035082E0LogY) = N3.frac (96857793852009513306201) (3563801705183606322317401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082E0LogY ^ 2) = (q11EdgeS002G035082E0LogY * q11EdgeS002G035082E0LogY) := pow_two q11EdgeS002G035082E0LogY
  have hBridge8 : (q11EdgeS002G035082E0LogY ^ 2) = N3.frac (96857793852009513306201) (3563801705183606322317401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G035082E0LogH0 = N3.frac (223362345060378294180519078388902826350235114764561554494417619414447098062287439385615666611599493833146635400654626207824812) (221323936476392409915680265575807761017472458853805241510798911371758539559283059194382691998663308854914184106239162486995385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G035082E0LogH1 = N3.frac (63136124711876037756831044775269765633104581789830685440164400866609339057031373125640991713571486081) (186309975794506091993793333892211383316409435876128759102514154530244782388562833960213130043313189155) := rfl
  have hInt19 : (3563801705183606322317401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (186309975794506091993793333892211383316409435876128759102514154530244782388562833960213130043313189155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (221323936476392409915680265575807761017472458853805241510798911371758539559283059194382691998663308854914184106239162486995385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (96857793852009513306201 : Int) * (63136124711876037756831044775269765633104581789830685440164400866609339057031373125640991713571486081 : Int) * (221323936476392409915680265575807761017472458853805241510798911371758539559283059194382691998663308854914184106239162486995385 : Int) = (2038408583985884264838812813095065332762655910756312983618708042688558503004380191232974612936184978232451294415463720829427 : Int) * 3563801705183606322317401 * 186309975794506091993793333892211383316409435876128759102514154530244782388562833960213130043313189155 := rfl
  have hBridge23 : ((q11EdgeS002G035082E0LogY ^ 2) * q11EdgeS002G035082E0LogH1) = N3.frac (2038408583985884264838812813095065332762655910756312983618708042688558503004380191232974612936184978232451294415463720829427) (221323936476392409915680265575807761017472458853805241510798911371758539559283059194382691998663308854914184106239162486995385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (221323936476392409915680265575807761017472458853805241510798911371758539559283059194382691998663308854914184106239162486995385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (221323936476392409915680265575807761017472458853805241510798911371758539559283059194382691998663308854914184106239162486995385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 221323936476392409915680265575807761017472458853805241510798911371758539559283059194382691998663308854914184106239162486995385 + (2038408583985884264838812813095065332762655910756312983618708042688558503004380191232974612936184978232451294415463720829427 : Int) * 1) * (221323936476392409915680265575807761017472458853805241510798911371758539559283059194382691998663308854914184106239162486995385 : Int) = (223362345060378294180519078388902826350235114764561554494417619414447098062287439385615666611599493833146635400654626207824812 : Int) * 1 * 221323936476392409915680265575807761017472458853805241510798911371758539559283059194382691998663308854914184106239162486995385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G035082E0LogY ^ 2) * q11EdgeS002G035082E0LogH1)) = N3.frac (223362345060378294180519078388902826350235114764561554494417619414447098062287439385615666611599493833146635400654626207824812) (221323936476392409915680265575807761017472458853805241510798911371758539559283059194382691998663308854914184106239162486995385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (221323936476392409915680265575807761017472458853805241510798911371758539559283059194382691998663308854914184106239162486995385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (221323936476392409915680265575807761017472458853805241510798911371758539559283059194382691998663308854914184106239162486995385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (223362345060378294180519078388902826350235114764561554494417619414447098062287439385615666611599493833146635400654626207824812 : Int) * 221323936476392409915680265575807761017472458853805241510798911371758539559283059194382691998663308854914184106239162486995385 = (223362345060378294180519078388902826350235114764561554494417619414447098062287439385615666611599493833146635400654626207824812 : Int) * 221323936476392409915680265575807761017472458853805241510798911371758539559283059194382691998663308854914184106239162486995385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G035082E0LogY ^ 2) * q11EdgeS002G035082E0LogH1)) = q11EdgeS002G035082E0LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G035082E0LogY ^ 2) 0 5 q11EdgeS002G035082E0LogH1 q11EdgeS002G035082E0LogH0 q11EdgeS002G035082E0LogH1_exact hBridge32
theorem q11EdgeS002G035082E0LogP0_exact : (q11EdgeS002G035082E0LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G035082E0LogP0 := by
  have hBridge1 : q11EdgeS002G035082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G035082E0LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G035082E0LogP1_exact : (q11EdgeS002G035082E0LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G035082E0LogP1 := by
  have hBridge1 : q11EdgeS002G035082E0LogP1 = N3.frac (96857793852009513306201) (3563801705183606322317401) := rfl
  have hBridge2 : q11EdgeS002G035082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G035082E0LogY = N3.frac (-311219848101) (1887803407451) := rfl
  have hInt4 : (1887803407451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1887803407451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3563801705183606322317401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-311219848101 : Int) * (-311219848101 : Int) * (3563801705183606322317401 : Int) = (96857793852009513306201 : Int) * 1887803407451 * 1887803407451 := rfl
  have hBridge8 : (q11EdgeS002G035082E0LogY * q11EdgeS002G035082E0LogY) = N3.frac (96857793852009513306201) (3563801705183606322317401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G035082E0LogY ^ 2) = (q11EdgeS002G035082E0LogY * q11EdgeS002G035082E0LogY) := pow_two q11EdgeS002G035082E0LogY
  have hBridge10 : (q11EdgeS002G035082E0LogY ^ 2) = N3.frac (96857793852009513306201) (3563801705183606322317401) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3563801705183606322317401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3563801705183606322317401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (96857793852009513306201 : Int) * (3563801705183606322317401 : Int) = (96857793852009513306201 : Int) * 1 * 3563801705183606322317401 := rfl
  have hBridge15 : (q11EdgeS002G035082E0LogP0 * (q11EdgeS002G035082E0LogY ^ 2)) = N3.frac (96857793852009513306201) (3563801705183606322317401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3563801705183606322317401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3563801705183606322317401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (96857793852009513306201 : Int) * 3563801705183606322317401 = (96857793852009513306201 : Int) * 3563801705183606322317401 := rfl
  have hBridge19 : (q11EdgeS002G035082E0LogP0 * (q11EdgeS002G035082E0LogY ^ 2)) = q11EdgeS002G035082E0LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G035082E0LogY ^ 2) 0 q11EdgeS002G035082E0LogP0 q11EdgeS002G035082E0LogP1 q11EdgeS002G035082E0LogP0_exact hBridge19
theorem q11EdgeS002G035082E0LogP2_exact : (q11EdgeS002G035082E0LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G035082E0LogP2 := by
  have hBridge1 : q11EdgeS002G035082E0LogP2 = N3.frac (9381432229878371873605734913055498873985052401) (12700682593869580074080777751532331344518987394801) := rfl
  have hBridge2 : q11EdgeS002G035082E0LogP1 = N3.frac (96857793852009513306201) (3563801705183606322317401) := rfl
  have hBridge3 : q11EdgeS002G035082E0LogY = N3.frac (-311219848101) (1887803407451) := rfl
  have hInt4 : (1887803407451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1887803407451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3563801705183606322317401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-311219848101 : Int) * (-311219848101 : Int) * (3563801705183606322317401 : Int) = (96857793852009513306201 : Int) * 1887803407451 * 1887803407451 := rfl
  have hBridge8 : (q11EdgeS002G035082E0LogY * q11EdgeS002G035082E0LogY) = N3.frac (96857793852009513306201) (3563801705183606322317401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G035082E0LogY ^ 2) = (q11EdgeS002G035082E0LogY * q11EdgeS002G035082E0LogY) := pow_two q11EdgeS002G035082E0LogY
  have hBridge10 : (q11EdgeS002G035082E0LogY ^ 2) = N3.frac (96857793852009513306201) (3563801705183606322317401) := hBridge9.trans hBridge8
  have hInt11 : (3563801705183606322317401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3563801705183606322317401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12700682593869580074080777751532331344518987394801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (96857793852009513306201 : Int) * (96857793852009513306201 : Int) * (12700682593869580074080777751532331344518987394801 : Int) = (9381432229878371873605734913055498873985052401 : Int) * 3563801705183606322317401 * 3563801705183606322317401 := rfl
  have hBridge15 : (q11EdgeS002G035082E0LogP1 * (q11EdgeS002G035082E0LogY ^ 2)) = N3.frac (9381432229878371873605734913055498873985052401) (12700682593869580074080777751532331344518987394801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12700682593869580074080777751532331344518987394801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12700682593869580074080777751532331344518987394801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9381432229878371873605734913055498873985052401 : Int) * 12700682593869580074080777751532331344518987394801 = (9381432229878371873605734913055498873985052401 : Int) * 12700682593869580074080777751532331344518987394801 := rfl
  have hBridge19 : (q11EdgeS002G035082E0LogP1 * (q11EdgeS002G035082E0LogY ^ 2)) = q11EdgeS002G035082E0LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G035082E0LogY ^ 2) 1 q11EdgeS002G035082E0LogP1 q11EdgeS002G035082E0LogP2 q11EdgeS002G035082E0LogP1_exact hBridge19
theorem q11EdgeS002G035082E0LogP3_exact : (q11EdgeS002G035082E0LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G035082E0LogP3 := by
  have hBridge1 : q11EdgeS002G035082E0LogP3 = N3.frac (908664828958157266404506035306309610797639864258770669168587743238601) (45262714285028157637624124759700246527173303843831871571510444650019232201) := rfl
  have hBridge2 : q11EdgeS002G035082E0LogP2 = N3.frac (9381432229878371873605734913055498873985052401) (12700682593869580074080777751532331344518987394801) := rfl
  have hBridge3 : q11EdgeS002G035082E0LogY = N3.frac (-311219848101) (1887803407451) := rfl
  have hInt4 : (1887803407451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1887803407451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3563801705183606322317401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-311219848101 : Int) * (-311219848101 : Int) * (3563801705183606322317401 : Int) = (96857793852009513306201 : Int) * 1887803407451 * 1887803407451 := rfl
  have hBridge8 : (q11EdgeS002G035082E0LogY * q11EdgeS002G035082E0LogY) = N3.frac (96857793852009513306201) (3563801705183606322317401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G035082E0LogY ^ 2) = (q11EdgeS002G035082E0LogY * q11EdgeS002G035082E0LogY) := pow_two q11EdgeS002G035082E0LogY
  have hBridge10 : (q11EdgeS002G035082E0LogY ^ 2) = N3.frac (96857793852009513306201) (3563801705183606322317401) := hBridge9.trans hBridge8
  have hInt11 : (12700682593869580074080777751532331344518987394801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3563801705183606322317401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (45262714285028157637624124759700246527173303843831871571510444650019232201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9381432229878371873605734913055498873985052401 : Int) * (96857793852009513306201 : Int) * (45262714285028157637624124759700246527173303843831871571510444650019232201 : Int) = (908664828958157266404506035306309610797639864258770669168587743238601 : Int) * 12700682593869580074080777751532331344518987394801 * 3563801705183606322317401 := rfl
  have hBridge15 : (q11EdgeS002G035082E0LogP2 * (q11EdgeS002G035082E0LogY ^ 2)) = N3.frac (908664828958157266404506035306309610797639864258770669168587743238601) (45262714285028157637624124759700246527173303843831871571510444650019232201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (45262714285028157637624124759700246527173303843831871571510444650019232201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (45262714285028157637624124759700246527173303843831871571510444650019232201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (908664828958157266404506035306309610797639864258770669168587743238601 : Int) * 45262714285028157637624124759700246527173303843831871571510444650019232201 = (908664828958157266404506035306309610797639864258770669168587743238601 : Int) * 45262714285028157637624124759700246527173303843831871571510444650019232201 := rfl
  have hBridge19 : (q11EdgeS002G035082E0LogP2 * (q11EdgeS002G035082E0LogY ^ 2)) = q11EdgeS002G035082E0LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G035082E0LogY ^ 2) 2 q11EdgeS002G035082E0LogP2 q11EdgeS002G035082E0LogP3 q11EdgeS002G035082E0LogP2_exact hBridge19
theorem q11EdgeS002G035082E0LogP4_exact : (q11EdgeS002G035082E0LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G035082E0LogP4 := by
  have hBridge1 : q11EdgeS002G035082E0LogP4 = N3.frac (88011270683800680849955449053480389153764176700668099341151981629853960952173216378715864801) (161307338350221724669950938434815050490397779979332258963215718208004140596158297801050329041829601) := rfl
  have hBridge2 : q11EdgeS002G035082E0LogP3 = N3.frac (908664828958157266404506035306309610797639864258770669168587743238601) (45262714285028157637624124759700246527173303843831871571510444650019232201) := rfl
  have hBridge3 : q11EdgeS002G035082E0LogY = N3.frac (-311219848101) (1887803407451) := rfl
  have hInt4 : (1887803407451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1887803407451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3563801705183606322317401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-311219848101 : Int) * (-311219848101 : Int) * (3563801705183606322317401 : Int) = (96857793852009513306201 : Int) * 1887803407451 * 1887803407451 := rfl
  have hBridge8 : (q11EdgeS002G035082E0LogY * q11EdgeS002G035082E0LogY) = N3.frac (96857793852009513306201) (3563801705183606322317401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G035082E0LogY ^ 2) = (q11EdgeS002G035082E0LogY * q11EdgeS002G035082E0LogY) := pow_two q11EdgeS002G035082E0LogY
  have hBridge10 : (q11EdgeS002G035082E0LogY ^ 2) = N3.frac (96857793852009513306201) (3563801705183606322317401) := hBridge9.trans hBridge8
  have hInt11 : (45262714285028157637624124759700246527173303843831871571510444650019232201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3563801705183606322317401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (161307338350221724669950938434815050490397779979332258963215718208004140596158297801050329041829601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (908664828958157266404506035306309610797639864258770669168587743238601 : Int) * (96857793852009513306201 : Int) * (161307338350221724669950938434815050490397779979332258963215718208004140596158297801050329041829601 : Int) = (88011270683800680849955449053480389153764176700668099341151981629853960952173216378715864801 : Int) * 45262714285028157637624124759700246527173303843831871571510444650019232201 * 3563801705183606322317401 := rfl
  have hBridge15 : (q11EdgeS002G035082E0LogP3 * (q11EdgeS002G035082E0LogY ^ 2)) = N3.frac (88011270683800680849955449053480389153764176700668099341151981629853960952173216378715864801) (161307338350221724669950938434815050490397779979332258963215718208004140596158297801050329041829601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (161307338350221724669950938434815050490397779979332258963215718208004140596158297801050329041829601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (161307338350221724669950938434815050490397779979332258963215718208004140596158297801050329041829601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (88011270683800680849955449053480389153764176700668099341151981629853960952173216378715864801 : Int) * 161307338350221724669950938434815050490397779979332258963215718208004140596158297801050329041829601 = (88011270683800680849955449053480389153764176700668099341151981629853960952173216378715864801 : Int) * 161307338350221724669950938434815050490397779979332258963215718208004140596158297801050329041829601 := rfl
  have hBridge19 : (q11EdgeS002G035082E0LogP3 * (q11EdgeS002G035082E0LogY ^ 2)) = q11EdgeS002G035082E0LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G035082E0LogY ^ 2) 3 q11EdgeS002G035082E0LogP3 q11EdgeS002G035082E0LogP4 q11EdgeS002G035082E0LogP3_exact hBridge19
theorem q11EdgeS002G035082E0LogP5_exact : (q11EdgeS002G035082E0LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G035082E0LogP5 := by
  have hBridge1 : q11EdgeS002G035082E0LogP5 = N3.frac (8524577512544974699789383118333469958904081571262580674542653782455990983932573751178901914700962755853028430931001) (574867367471149116664104585911188989655772620399494133794282886679892310543592361543851148048476126895880997678543279187001) := rfl
  have hBridge2 : q11EdgeS002G035082E0LogP4 = N3.frac (88011270683800680849955449053480389153764176700668099341151981629853960952173216378715864801) (161307338350221724669950938434815050490397779979332258963215718208004140596158297801050329041829601) := rfl
  have hBridge3 : q11EdgeS002G035082E0LogY = N3.frac (-311219848101) (1887803407451) := rfl
  have hInt4 : (1887803407451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1887803407451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3563801705183606322317401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-311219848101 : Int) * (-311219848101 : Int) * (3563801705183606322317401 : Int) = (96857793852009513306201 : Int) * 1887803407451 * 1887803407451 := rfl
  have hBridge8 : (q11EdgeS002G035082E0LogY * q11EdgeS002G035082E0LogY) = N3.frac (96857793852009513306201) (3563801705183606322317401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G035082E0LogY ^ 2) = (q11EdgeS002G035082E0LogY * q11EdgeS002G035082E0LogY) := pow_two q11EdgeS002G035082E0LogY
  have hBridge10 : (q11EdgeS002G035082E0LogY ^ 2) = N3.frac (96857793852009513306201) (3563801705183606322317401) := hBridge9.trans hBridge8
  have hInt11 : (161307338350221724669950938434815050490397779979332258963215718208004140596158297801050329041829601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3563801705183606322317401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (574867367471149116664104585911188989655772620399494133794282886679892310543592361543851148048476126895880997678543279187001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (88011270683800680849955449053480389153764176700668099341151981629853960952173216378715864801 : Int) * (96857793852009513306201 : Int) * (574867367471149116664104585911188989655772620399494133794282886679892310543592361543851148048476126895880997678543279187001 : Int) = (8524577512544974699789383118333469958904081571262580674542653782455990983932573751178901914700962755853028430931001 : Int) * 161307338350221724669950938434815050490397779979332258963215718208004140596158297801050329041829601 * 3563801705183606322317401 := rfl
  have hBridge15 : (q11EdgeS002G035082E0LogP4 * (q11EdgeS002G035082E0LogY ^ 2)) = N3.frac (8524577512544974699789383118333469958904081571262580674542653782455990983932573751178901914700962755853028430931001) (574867367471149116664104585911188989655772620399494133794282886679892310543592361543851148048476126895880997678543279187001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (574867367471149116664104585911188989655772620399494133794282886679892310543592361543851148048476126895880997678543279187001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (574867367471149116664104585911188989655772620399494133794282886679892310543592361543851148048476126895880997678543279187001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8524577512544974699789383118333469958904081571262580674542653782455990983932573751178901914700962755853028430931001 : Int) * 574867367471149116664104585911188989655772620399494133794282886679892310543592361543851148048476126895880997678543279187001 = (8524577512544974699789383118333469958904081571262580674542653782455990983932573751178901914700962755853028430931001 : Int) * 574867367471149116664104585911188989655772620399494133794282886679892310543592361543851148048476126895880997678543279187001 := rfl
  have hBridge19 : (q11EdgeS002G035082E0LogP4 * (q11EdgeS002G035082E0LogY ^ 2)) = q11EdgeS002G035082E0LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G035082E0LogY ^ 2) 4 q11EdgeS002G035082E0LogP4 q11EdgeS002G035082E0LogP5 q11EdgeS002G035082E0LogP4_exact hBridge19
theorem q11EdgeS002G035082E0LogP6_exact : (q11EdgeS002G035082E0LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G035082E0LogP6 := by
  have hBridge1 : q11EdgeS002G035082E0LogP6 = N3.frac (825671771385557200266866657156895049523180051187289175750747566574260818375179507343509469471066918910987929615055841958422457192016437201) (2048713304448092043438443443295569653133259716382424728559148644856086028542920935905028467110574153838375134609785938369252571990216719177555304401) := rfl
  have hBridge2 : q11EdgeS002G035082E0LogP5 = N3.frac (8524577512544974699789383118333469958904081571262580674542653782455990983932573751178901914700962755853028430931001) (574867367471149116664104585911188989655772620399494133794282886679892310543592361543851148048476126895880997678543279187001) := rfl
  have hBridge3 : q11EdgeS002G035082E0LogY = N3.frac (-311219848101) (1887803407451) := rfl
  have hInt4 : (1887803407451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1887803407451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3563801705183606322317401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-311219848101 : Int) * (-311219848101 : Int) * (3563801705183606322317401 : Int) = (96857793852009513306201 : Int) * 1887803407451 * 1887803407451 := rfl
  have hBridge8 : (q11EdgeS002G035082E0LogY * q11EdgeS002G035082E0LogY) = N3.frac (96857793852009513306201) (3563801705183606322317401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G035082E0LogY ^ 2) = (q11EdgeS002G035082E0LogY * q11EdgeS002G035082E0LogY) := pow_two q11EdgeS002G035082E0LogY
  have hBridge10 : (q11EdgeS002G035082E0LogY ^ 2) = N3.frac (96857793852009513306201) (3563801705183606322317401) := hBridge9.trans hBridge8
  have hInt11 : (574867367471149116664104585911188989655772620399494133794282886679892310543592361543851148048476126895880997678543279187001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3563801705183606322317401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2048713304448092043438443443295569653133259716382424728559148644856086028542920935905028467110574153838375134609785938369252571990216719177555304401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8524577512544974699789383118333469958904081571262580674542653782455990983932573751178901914700962755853028430931001 : Int) * (96857793852009513306201 : Int) * (2048713304448092043438443443295569653133259716382424728559148644856086028542920935905028467110574153838375134609785938369252571990216719177555304401 : Int) = (825671771385557200266866657156895049523180051187289175750747566574260818375179507343509469471066918910987929615055841958422457192016437201 : Int) * 574867367471149116664104585911188989655772620399494133794282886679892310543592361543851148048476126895880997678543279187001 * 3563801705183606322317401 := rfl
  have hBridge15 : (q11EdgeS002G035082E0LogP5 * (q11EdgeS002G035082E0LogY ^ 2)) = N3.frac (825671771385557200266866657156895049523180051187289175750747566574260818375179507343509469471066918910987929615055841958422457192016437201) (2048713304448092043438443443295569653133259716382424728559148644856086028542920935905028467110574153838375134609785938369252571990216719177555304401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2048713304448092043438443443295569653133259716382424728559148644856086028542920935905028467110574153838375134609785938369252571990216719177555304401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2048713304448092043438443443295569653133259716382424728559148644856086028542920935905028467110574153838375134609785938369252571990216719177555304401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (825671771385557200266866657156895049523180051187289175750747566574260818375179507343509469471066918910987929615055841958422457192016437201 : Int) * 2048713304448092043438443443295569653133259716382424728559148644856086028542920935905028467110574153838375134609785938369252571990216719177555304401 = (825671771385557200266866657156895049523180051187289175750747566574260818375179507343509469471066918910987929615055841958422457192016437201 : Int) * 2048713304448092043438443443295569653133259716382424728559148644856086028542920935905028467110574153838375134609785938369252571990216719177555304401 := rfl
  have hBridge19 : (q11EdgeS002G035082E0LogP5 * (q11EdgeS002G035082E0LogY ^ 2)) = q11EdgeS002G035082E0LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G035082E0LogY ^ 2) 5 q11EdgeS002G035082E0LogP5 q11EdgeS002G035082E0LogP6 q11EdgeS002G035082E0LogP5_exact hBridge19
def q11EdgeS002G035082E0LogPositive : QI := ⟨((1920504267693 : Rat) / 1099511627776), ((480126066999 : Rat) / 274877906944)⟩
theorem q11EdgeS002G035082E0LogPositive_exact : logPos q11EdgeS002G035082E0LogArgument q11EdgeS002G035082E0LogK = q11EdgeS002G035082E0LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G035082E0LogArgument q11EdgeS002G035082E0LogK q11EdgeS002G035082E0LogDown q11EdgeS002G035082E0LogUp q11EdgeS002G035082E0LogY q11EdgeS002G035082E0LogH0 q11EdgeS002G035082E0LogP6 q11EdgeS002G035082E0LogPositive
    q11EdgeS002G035082E0LogDown_exact q11EdgeS002G035082E0LogUp_exact q11EdgeS002G035082E0LogY_exact q11EdgeS002G035082E0LogH0_exact q11EdgeS002G035082E0LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G035082E0LogDown = N3.frac (788291779675) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G035082E0LogUp = N3.frac (197072944919) (274877906944) := rfl
  have hBridge6 : q11EdgeS002G035082E0LogY = N3.frac (-311219848101) (1887803407451) := rfl
  have hBridge7 : q11EdgeS002G035082E0LogH0 = N3.frac (223362345060378294180519078388902826350235114764561554494417619414447098062287439385615666611599493833146635400654626207824812) (221323936476392409915680265575807761017472458853805241510798911371758539559283059194382691998663308854914184106239162486995385) := rfl
  have hBridge8 : q11EdgeS002G035082E0LogP6 = N3.frac (825671771385557200266866657156895049523180051187289175750747566574260818375179507343509469471066918910987929615055841958422457192016437201) (2048713304448092043438443443295569653133259716382424728559148644856086028542920935905028467110574153838375134609785938369252571990216719177555304401) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (788291779675 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 788291779674 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G035082E0LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1887803407451 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1887803407450 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-311219848101 : Int) * 1 < (0 : Int) * 1887803407451 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 311219848100 rfl
  have hBridge16 : q11EdgeS002G035082E0LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G035082E0LogY) = N3.frac (311219848101) (1887803407451) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-311219848101) (1887803407451))
  have hInt18 : (1887803407451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (221323936476392409915680265575807761017472458853805241510798911371758539559283059194382691998663308854914184106239162486995385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (417816081430602261858614764948646507800515594571760928781610176100867123590021938965774980913574827993597417741949837931690343277911613635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-311219848101 : Int) * (223362345060378294180519078388902826350235114764561554494417619414447098062287439385615666611599493833146635400654626207824812 : Int) * (417816081430602261858614764948646507800515594571760928781610176100867123590021938965774980913574827993597417741949837931690343277911613635 : Int) = (-69514795101174080388458639849526849420769752642663149367617085366622254423845348322191552527227851835400382108250962044362171648258882012 : Int) * 1887803407451 * 221323936476392409915680265575807761017472458853805241510798911371758539559283059194382691998663308854914184106239162486995385 := rfl
  have hBridge22 : (q11EdgeS002G035082E0LogY * q11EdgeS002G035082E0LogH0) = N3.frac (-69514795101174080388458639849526849420769752642663149367617085366622254423845348322191552527227851835400382108250962044362171648258882012) (417816081430602261858614764948646507800515594571760928781610176100867123590021938965774980913574827993597417741949837931690343277911613635) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (417816081430602261858614764948646507800515594571760928781610176100867123590021938965774980913574827993597417741949837931690343277911613635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (417816081430602261858614764948646507800515594571760928781610176100867123590021938965774980913574827993597417741949837931690343277911613635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-69514795101174080388458639849526849420769752642663149367617085366622254423845348322191552527227851835400382108250962044362171648258882012 : Int) * (417816081430602261858614764948646507800515594571760928781610176100867123590021938965774980913574827993597417741949837931690343277911613635 : Int) = (-139029590202348160776917279699053698841539505285326298735234170733244508847690696644383105054455703670800764216501924088724343296517764024 : Int) * 1 * 417816081430602261858614764948646507800515594571760928781610176100867123590021938965774980913574827993597417741949837931690343277911613635 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G035082E0LogY * q11EdgeS002G035082E0LogH0)) = N3.frac (-139029590202348160776917279699053698841539505285326298735234170733244508847690696644383105054455703670800764216501924088724343296517764024) (417816081430602261858614764948646507800515594571760928781610176100867123590021938965774980913574827993597417741949837931690343277911613635) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1887803407451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2048713304448092043438443443295569653133259716382424728559148644856086028542920935905028467110574153838375134609785938369252571990216719177555304401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3867567957027306114558775038620925692117077831165695249583484565358928268198520187405998710736497172009095649841544695703180487651176803099338881928207336491851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (311219848101 : Int) * (825671771385557200266866657156895049523180051187289175750747566574260818375179507343509469471066918910987929615055841958422457192016437201 : Int) * (3867567957027306114558775038620925692117077831165695249583484565358928268198520187405998710736497172009095649841544695703180487651176803099338881928207336491851 : Int) = (256965443271896710172301077703590521837402968008981541979109150306436836831079315904055031117040543317883747794642158536932899484886530575590425605301 : Int) * 1887803407451 * 2048713304448092043438443443295569653133259716382424728559148644856086028542920935905028467110574153838375134609785938369252571990216719177555304401 := rfl
  have hBridge32 : ((-q11EdgeS002G035082E0LogY) * q11EdgeS002G035082E0LogP6) = N3.frac (256965443271896710172301077703590521837402968008981541979109150306436836831079315904055031117040543317883747794642158536932899484886530575590425605301) (3867567957027306114558775038620925692117077831165695249583484565358928268198520187405998710736497172009095649841544695703180487651176803099338881928207336491851) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1887803407451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1887803407451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3563801705183606322317401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-311219848101 : Int) * (-311219848101 : Int) * (3563801705183606322317401 : Int) = (96857793852009513306201 : Int) * 1887803407451 * 1887803407451 := rfl
  have hBridge37 : (q11EdgeS002G035082E0LogY * q11EdgeS002G035082E0LogY) = N3.frac (96857793852009513306201) (3563801705183606322317401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G035082E0LogY ^ 2) = (q11EdgeS002G035082E0LogY * q11EdgeS002G035082E0LogY) := pow_two q11EdgeS002G035082E0LogY
  have hBridge39 : (q11EdgeS002G035082E0LogY ^ 2) = N3.frac (96857793852009513306201) (3563801705183606322317401) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3563801705183606322317401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3563801705183606322317401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3563801705183606322317401 - (96857793852009513306201 : Int) * 1) * (3563801705183606322317401 : Int) = (3466943911331596809011200 : Int) * 1 * 3563801705183606322317401 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G035082E0LogY ^ 2)) = N3.frac (3466943911331596809011200) (3563801705183606322317401) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (3867567957027306114558775038620925692117077831165695249583484565358928268198520187405998710736497172009095649841544695703180487651176803099338881928207336491851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3563801705183606322317401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (3762454336551306909531177681366046879118140933725144481010928490811950417220365340108043684310938848713425745343919932758726006077353157610267141805505196851200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3466943911331596809011200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (256965443271896710172301077703590521837402968008981541979109150306436836831079315904055031117040543317883747794642158536932899484886530575590425605301 : Int) * 3563801705183606322317401 * (3762454336551306909531177681366046879118140933725144481010928490811950417220365340108043684310938848713425745343919932758726006077353157610267141805505196851200 : Int) = (256965443271896710172301077703590521837402968008981541979109150306436836831079315904055031117040543317883747794642158536932899484886530575590425605301 : Int) * 3867567957027306114558775038620925692117077831165695249583484565358928268198520187405998710736497172009095649841544695703180487651176803099338881928207336491851 * (3466943911331596809011200 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G035082E0LogY) * q11EdgeS002G035082E0LogP6) / ((1 : Rat) - (q11EdgeS002G035082E0LogY ^ 2))) = N3.frac (256965443271896710172301077703590521837402968008981541979109150306436836831079315904055031117040543317883747794642158536932899484886530575590425605301) (3762454336551306909531177681366046879118140933725144481010928490811950417220365340108043684310938848713425745343919932758726006077353157610267141805505196851200) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (3762454336551306909531177681366046879118140933725144481010928490811950417220365340108043684310938848713425745343919932758726006077353157610267141805505196851200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1881227168275653454765588840683023439559070466862572240505464245405975208610182670054021842155469424356712872671959966379363003038676578805133570902752598425600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (256965443271896710172301077703590521837402968008981541979109150306436836831079315904055031117040543317883747794642158536932899484886530575590425605301 : Int) * (1881227168275653454765588840683023439559070466862572240505464245405975208610182670054021842155469424356712872671959966379363003038676578805133570902752598425600 : Int) = (256965443271896710172301077703590521837402968008981541979109150306436836831079315904055031117040543317883747794642158536932899484886530575590425605301 : Int) * 1 * 3762454336551306909531177681366046879118140933725144481010928490811950417220365340108043684310938848713425745343919932758726006077353157610267141805505196851200 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G035082E0LogY) * q11EdgeS002G035082E0LogP6) / ((1 : Rat) - (q11EdgeS002G035082E0LogY ^ 2)))) = N3.frac (256965443271896710172301077703590521837402968008981541979109150306436836831079315904055031117040543317883747794642158536932899484886530575590425605301) (1881227168275653454765588840683023439559070466862572240505464245405975208610182670054021842155469424356712872671959966379363003038676578805133570902752598425600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge61 : (q11EdgeS002G035082E0LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS002G035082E0LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G035082E0LogK : Rat) = N3.frac (3) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G035082E0LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((197072944919 : Int) * 1099511627776 - (788291779675 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS002G035082E0LogUp - q11EdgeS002G035082E0LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (788291779675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (788291779675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (788291779675 : Int) = (1 : Int) * 1099511627776 * (788291779675 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G035082E0LogUp - q11EdgeS002G035082E0LogDown) / q11EdgeS002G035082E0LogDown) = N3.frac (1) (788291779675) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (417816081430602261858614764948646507800515594571760928781610176100867123590021938965774980913574827993597417741949837931690343277911613635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1881227168275653454765588840683023439559070466862572240505464245405975208610182670054021842155469424356712872671959966379363003038676578805133570902752598425600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (144854491957225316016950340732592804846048425948418062518920746896260091062984065594159681845971145675466891195740917411210951233978096567995284959511950078771200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-139029590202348160776917279699053698841539505285326298735234170733244508847690696644383105054455703670800764216501924088724343296517764024 : Int) * 1881227168275653454765588840683023439559070466862572240505464245405975208610182670054021842155469424356712872671959966379363003038676578805133570902752598425600 - (256965443271896710172301077703590521837402968008981541979109150306436836831079315904055031117040543317883747794642158536932899484886530575590425605301 : Int) * 417816081430602261858614764948646507800515594571760928781610176100867123590021938965774980913574827993597417741949837931690343277911613635) * (144854491957225316016950340732592804846048425948418062518920746896260091062984065594159681845971145675466891195740917411210951233978096567995284959511950078771200 : Int) = (-48200779144482137369617630486690099369833600391784551244228097435025054238838294356540205219129948043281064969501554101112793955218030875724383041429902608915057 : Int) * 417816081430602261858614764948646507800515594571760928781610176100867123590021938965774980913574827993597417741949837931690343277911613635 * 1881227168275653454765588840683023439559070466862572240505464245405975208610182670054021842155469424356712872671959966379363003038676578805133570902752598425600 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G035082E0LogY * q11EdgeS002G035082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS002G035082E0LogY) * q11EdgeS002G035082E0LogP6) / ((1 : Rat) - (q11EdgeS002G035082E0LogY ^ 2))))) = N3.frac (-48200779144482137369617630486690099369833600391784551244228097435025054238838294356540205219129948043281064969501554101112793955218030875724383041429902608915057) (144854491957225316016950340732592804846048425948418062518920746896260091062984065594159681845971145675466891195740917411210951233978096567995284959511950078771200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G035082E0LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (144854491957225316016950340732592804846048425948418062518920746896260091062984065594159681845971145675466891195740917411210951233978096567995284959511950078771200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (2762880171913629837359434904720169159813850897758828401926436365056230374583894073374932896537230409154260467448061321472376846961557322845369052114714624000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-48200779144482137369617630486690099369833600391784551244228097435025054238838294356540205219129948043281064969501554101112793955218030875724383041429902608915057 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 144854491957225316016950340732592804846048425948418062518920746896260091062984065594159681845971145675466891195740917411210951233978096567995284959511950078771200) * (2762880171913629837359434904720169159813850897758828401926436365056230374583894073374932896537230409154260467448061321472376846961557322845369052114714624000000000000000000000 : Int) = (4825890902143475873068787663793716518532916471014696388173885931498917272088905816443516649970120142244757083471150402280486737838633703575186477035845591725178986514049364499 : Int) * 144854491957225316016950340732592804846048425948418062518920746896260091062984065594159681845971145675466891195740917411210951233978096567995284959511950078771200 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G035082E0LogY * q11EdgeS002G035082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS002G035082E0LogY) * q11EdgeS002G035082E0LogP6) / ((1 : Rat) - (q11EdgeS002G035082E0LogY ^ 2))))) + ((q11EdgeS002G035082E0LogK : Rat) * L2.lo)) = N3.frac (4825890902143475873068787663793716518532916471014696388173885931498917272088905816443516649970120142244757083471150402280486737838633703575186477035845591725178986514049364499) (2762880171913629837359434904720169159813850897758828401926436365056230374583894073374932896537230409154260467448061321472376846961557322845369052114714624000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (417816081430602261858614764948646507800515594571760928781610176100867123590021938965774980913574827993597417741949837931690343277911613635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1881227168275653454765588840683023439559070466862572240505464245405975208610182670054021842155469424356712872671959966379363003038676578805133570902752598425600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (144854491957225316016950340732592804846048425948418062518920746896260091062984065594159681845971145675466891195740917411210951233978096567995284959511950078771200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-139029590202348160776917279699053698841539505285326298735234170733244508847690696644383105054455703670800764216501924088724343296517764024 : Int) * 1881227168275653454765588840683023439559070466862572240505464245405975208610182670054021842155469424356712872671959966379363003038676578805133570902752598425600 + (256965443271896710172301077703590521837402968008981541979109150306436836831079315904055031117040543317883747794642158536932899484886530575590425605301 : Int) * 417816081430602261858614764948646507800515594571760928781610176100867123590021938965774980913574827993597417741949837931690343277911613635) * (144854491957225316016950340732592804846048425948418062518920746896260091062984065594159681845971145675466891195740917411210951233978096567995284959511950078771200 : Int) = (-48200779104909459105745537120155733403480660028824494170844939970242245091647021484553990569905473251256821298547456940737901540530364355051857332788977065698703 : Int) * 417816081430602261858614764948646507800515594571760928781610176100867123590021938965774980913574827993597417741949837931690343277911613635 * 1881227168275653454765588840683023439559070466862572240505464245405975208610182670054021842155469424356712872671959966379363003038676578805133570902752598425600 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G035082E0LogY * q11EdgeS002G035082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS002G035082E0LogY) * q11EdgeS002G035082E0LogP6) / ((1 : Rat) - (q11EdgeS002G035082E0LogY ^ 2))))) = N3.frac (-48200779104909459105745537120155733403480660028824494170844939970242245091647021484553990569905473251256821298547456940737901540530364355051857332788977065698703) (144854491957225316016950340732592804846048425948418062518920746896260091062984065594159681845971145675466891195740917411210951233978096567995284959511950078771200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (144854491957225316016950340732592804846048425948418062518920746896260091062984065594159681845971145675466891195740917411210951233978096567995284959511950078771200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (788291779675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (144854491957225316016950340732592804846048425948418062518920746896260091062984065594159681845971145675466891195740917411210951233978096567995284959511950078771200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-48200779104909459105745537120155733403480660028824494170844939970242245091647021484553990569905473251256821298547456940737901540530364355051857332788977065698703 : Int) * 788291779675 + (1 : Int) * 144854491957225316016950340732592804846048425948418062518920746896260091062984065594159681845971145675466891195740917411210951233978096567995284959511950078771200) * (144854491957225316016950340732592804846048425948418062518920746896260091062984065594159681845971145675466891195740917411210951233978096567995284959511950078771200 : Int) = (-48200779104725701649823636616269256235729782448488589057693072238863290766391441315024571373511948862769773302266489137182908929080599459678786605647507607168399 : Int) * 144854491957225316016950340732592804846048425948418062518920746896260091062984065594159681845971145675466891195740917411210951233978096567995284959511950078771200 * 788291779675 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G035082E0LogY * q11EdgeS002G035082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS002G035082E0LogY) * q11EdgeS002G035082E0LogP6) / ((1 : Rat) - (q11EdgeS002G035082E0LogY ^ 2))))) + ((q11EdgeS002G035082E0LogUp - q11EdgeS002G035082E0LogDown) / q11EdgeS002G035082E0LogDown)) = N3.frac (-48200779104725701649823636616269256235729782448488589057693072238863290766391441315024571373511948862769773302266489137182908929080599459678786605647507607168399) (144854491957225316016950340732592804846048425948418062518920746896260091062984065594159681845971145675466891195740917411210951233978096567995284959511950078771200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G035082E0LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (144854491957225316016950340732592804846048425948418062518920746896260091062984065594159681845971145675466891195740917411210951233978096567995284959511950078771200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (2762880171913629837359434904720169159813850897758828401926436365056230374583894073374932896537230409154260467448061321472376846961557322845369052114714624000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-48200779104725701649823636616269256235729782448488589057693072238863290766391441315024571373511948862769773302266489137182908929080599459678786605647507607168399 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 144854491957225316016950340732592804846048425948418062518920746896260091062984065594159681845971145675466891195740917411210951233978096567995284959511950078771200) * (2762880171913629837359434904720169159813850897758828401926436365056230374583894073374932896537230409154260467448061321472376846961557322845369052114714624000000000000000000000 : Int) = (4825890902901769706233547439838419412403359223194676486918720268237637549112290202166714856276710248775781457722954342118062377558113343930854149946237004297098310528303664621 : Int) * 144854491957225316016950340732592804846048425948418062518920746896260091062984065594159681845971145675466891195740917411210951233978096567995284959511950078771200 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G035082E0LogY * q11EdgeS002G035082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS002G035082E0LogY) * q11EdgeS002G035082E0LogP6) / ((1 : Rat) - (q11EdgeS002G035082E0LogY ^ 2))))) + ((q11EdgeS002G035082E0LogUp - q11EdgeS002G035082E0LogDown) / q11EdgeS002G035082E0LogDown)) + ((q11EdgeS002G035082E0LogK : Rat) * L2.hi)) = N3.frac (4825890902901769706233547439838419412403359223194676486918720268237637549112290202166714856276710248775781457722954342118062377558113343930854149946237004297098310528303664621) (2762880171913629837359434904720169159813850897758828401926436365056230374583894073374932896537230409154260467448061321472376846961557322845369052114714624000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (2762880171913629837359434904720169159813850897758828401926436365056230374583894073374932896537230409154260467448061321472376846961557322845369052114714624000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1920504267693 : Int) * 2762880171913629837359434904720169159813850897758828401926436365056230374583894073374932896537230409154260467448061321472376846961557322845369052114714624000000000000000000000 ≤ (4825890902143475873068787663793716518532916471014696388173885931498917272088905816443516649970120142244757083471150402280486737838633703575186477035845591725178986514049364499 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 666667452989260122825767417443857883400993212117134948240031108689759049356947483156196918603760941752010439870242640502337003781683660529868063547621075012368653513836724224 rfl
  have hInt115 : (4825890902143475873068787663793716518532916471014696388173885931498917272088905816443516649970120142244757083471150402280486737838633703575186477035845591725178986514049364499 : Int) * 1099511627776 < ((1920504267693 : Int)+1) * 2762880171913629837359434904720169159813850897758828401926436365056230374583894073374932896537230409154260467448061321472376846961557322845369052114714624000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2096212718924369714533667487276311276412857685641693453686405256366471325226946590218735977933469467402250027577818680970039843179873662315500988567093548987631346486163275775 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G035082E0LogY * q11EdgeS002G035082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS002G035082E0LogY) * q11EdgeS002G035082E0LogP6) / ((1 : Rat) - (q11EdgeS002G035082E0LogY ^ 2))))) + ((q11EdgeS002G035082E0LogK : Rat) * L2.lo))) = N3.frac (1920504267693) 1099511627776 := root129_rdn_cert (1920504267693 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (2762880171913629837359434904720169159813850897758828401926436365056230374583894073374932896537230409154260467448061321472376846961557322845369052114714624000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1920504267996 : Int)-1) * 2762880171913629837359434904720169159813850897758828401926436365056230374583894073374932896537230409154260467448061321472376846961557322845369052114714624000000000000000000000 < (4825890902901769706233547439838419412403359223194676486918720268237637549112290202166714856276710248775781457722954342118062377558113343930854149946237004297098310528303664621 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29742370560644199196915973741054922849312979168973625503899858827203888076452104768819112304035755498121265778488233334108604542594790234815747146811242474680807461692112895 rfl
  have hInt119 : (4825890902901769706233547439838419412403359223194676486918720268237637549112290202166714856276710248775781457722954342118062377558113343930854149946237004297098310528303664621 : Int) * 1099511627776 ≤ (1920504267996 : Int) * 2762880171913629837359434904720169159813850897758828401926436365056230374583894073374932896537230409154260467448061321472376846961557322845369052114714624000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2733137801352985638162518930979114236964537918589854776422536506229026486507441968606113784233194653656139201669573088138268242418962532610553304967903381525319192538307887104 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G035082E0LogY * q11EdgeS002G035082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS002G035082E0LogY) * q11EdgeS002G035082E0LogP6) / ((1 : Rat) - (q11EdgeS002G035082E0LogY ^ 2))))) + ((q11EdgeS002G035082E0LogUp - q11EdgeS002G035082E0LogDown) / q11EdgeS002G035082E0LogDown)) + ((q11EdgeS002G035082E0LogK : Rat) * L2.hi))) = N3.frac (1920504267996) 1099511627776 := root129_rup_cert (1920504267996 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G035082E0LogPositive.lo = N3.frac (1920504267693) (1099511627776) := rfl
  have hBridge122 : q11EdgeS002G035082E0LogPositive.hi = N3.frac (480126066999) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1920504267693 : Int) * 1099511627776 = (1920504267693 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G035082E0LogY * q11EdgeS002G035082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS002G035082E0LogY) * q11EdgeS002G035082E0LogP6) / ((1 : Rat) - (q11EdgeS002G035082E0LogY ^ 2))))) + ((q11EdgeS002G035082E0LogK : Rat) * L2.lo))) = q11EdgeS002G035082E0LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1920504267996 : Int) * 274877906944 = (480126066999 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G035082E0LogY * q11EdgeS002G035082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS002G035082E0LogY) * q11EdgeS002G035082E0LogP6) / ((1 : Rat) - (q11EdgeS002G035082E0LogY ^ 2))))) + ((q11EdgeS002G035082E0LogUp - q11EdgeS002G035082E0LogDown) / q11EdgeS002G035082E0LogDown)) + ((q11EdgeS002G035082E0LogK : Rat) * L2.hi))) = q11EdgeS002G035082E0LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G035082E0LogValue : QI := ⟨((1920504267693 : Rat) / 1099511627776), ((480126066999 : Rat) / 274877906944)⟩
theorem q11EdgeS002G035082E0LogValue_exact : logI q11EdgeS002G035082E0LogArgument = q11EdgeS002G035082E0LogValue := by
  refine q11LogI082_exact q11EdgeS002G035082E0LogArgument q11EdgeS002G035082E0LogK q11EdgeS002G035082E0LogPositive q11EdgeS002G035082E0LogValue q11EdgeS002G035082E0LogK_exact q11EdgeS002G035082E0LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G035082E0LogArgument = N3.frac (145660752480370684696258019667456547458165601) (25396004244882213731232465343880040025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25396004244882213731232465343880040025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25396004244882213731232465343880040024999999 rfl
  have hInt7 : (0 : Int) * 25396004244882213731232465343880040025000000 < (145660752480370684696258019667456547458165601 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 145660752480370684696258019667456547458165600 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G035082E0LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G035082E0LogPositive.lo = N3.frac (1920504267693) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G035082E0LogPositive.hi = N3.frac (480126066999) (274877906944) := rfl
  have hBridge11 : q11EdgeS002G035082E0LogValue.lo = N3.frac (1920504267693) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G035082E0LogValue.hi = N3.frac (480126066999) (274877906944) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1920504267693 : Int) * 1099511627776 = (1920504267693 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G035082E0LogPositive.lo = q11EdgeS002G035082E0LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (480126066999 : Int) * 274877906944 = (480126066999 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS002G035082E0LogPositive.hi = q11EdgeS002G035082E0LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G035082E0AtanMagnitude : Rat := ((12026075385784877162801 : Rat) / 1016987362650000000000)
def q11EdgeS002G035082E0AtanReduced : Rat := ((1016987362650000000000 : Rat) / 12026075385784877162801)
def q11EdgeS002G035082E0AtanRatio : Rat := ((1016987362650000000000 : Rat) / 12026075385784877162801)
def q11EdgeS002G035082E0AtanDown : Rat := ((46490205435 : Rat) / 549755813888)
def q11EdgeS002G035082E0AtanUp : Rat := ((92980410871 : Rat) / 1099511627776)
def q11EdgeS002G035082E0AtanIndex : Nat := 0
theorem q11EdgeS002G035082E0AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G035082E0AtanArgument = q11EdgeS002G035082E0AtanMagnitude := by
  have hBridge1 : q11EdgeS002G035082E0AtanArgument = N3.frac (12026075385784877162801) (1016987362650000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1016987362650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1016987362649999999999 rfl
  have hInt5 : (0 : Int) * 1016987362650000000000 ≤ (12026075385784877162801 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12026075385784877162801 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G035082E0AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G035082E0AtanMagnitude = N3.frac (12026075385784877162801) (1016987362650000000000) := rfl
  have hInt8 : (1016987362650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1016987362650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (12026075385784877162801 : Int) * 1016987362650000000000 = (12026075385784877162801 : Int) * 1016987362650000000000 := rfl
  have hBridge11 : q11EdgeS002G035082E0AtanArgument = q11EdgeS002G035082E0AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G035082E0AtanReduced_exact : q11AtanPArg082 q11EdgeS002G035082E0AtanMagnitude = q11EdgeS002G035082E0AtanReduced := by
  have hBridge1 : q11EdgeS002G035082E0AtanMagnitude = N3.frac (12026075385784877162801) (1016987362650000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1016987362650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1016987362649999999999 rfl
  have hInt5 : (1 : Int) * 1016987362650000000000 < (12026075385784877162801 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11009088023134877162800 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G035082E0AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1016987362650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (12026075385784877162801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (12026075385784877162801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1016987362650000000000 * (12026075385784877162801 : Int) = (1016987362650000000000 : Int) * 1 * (12026075385784877162801 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G035082E0AtanMagnitude) = N3.frac (1016987362650000000000) (12026075385784877162801) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G035082E0AtanReduced = N3.frac (1016987362650000000000) (12026075385784877162801) := rfl
  have hInt14 : (12026075385784877162801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (12026075385784877162801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1016987362650000000000 : Int) * 12026075385784877162801 = (1016987362650000000000 : Int) * 12026075385784877162801 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G035082E0AtanMagnitude) = q11EdgeS002G035082E0AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G035082E0AtanIndex_exact : atIdx q11EdgeS002G035082E0AtanReduced = q11EdgeS002G035082E0AtanIndex := by
  have hBridge1 : q11EdgeS002G035082E0AtanReduced = N3.frac (1016987362650000000000) (12026075385784877162801) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (12026075385784877162801 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12026075385784877162800 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (1016987362650000000000 : Int) * 8 < (1 : Int) * 12026075385784877162801 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3890176484584877162800 rfl
  have hBridge13 : q11EdgeS002G035082E0AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G035082E0AtanIndex]
theorem q11EdgeS002G035082E0AtanRatio_exact : (q11EdgeS002G035082E0AtanReduced - (q11EdgeS002G035082E0AtanIndex : Rat) / 4) / (1 + q11EdgeS002G035082E0AtanReduced * ((q11EdgeS002G035082E0AtanIndex : Rat) / 4)) = q11EdgeS002G035082E0AtanRatio := by
  have hBridge1 : q11EdgeS002G035082E0AtanReduced = N3.frac (1016987362650000000000) (12026075385784877162801) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G035082E0AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G035082E0AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G035082E0AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G035082E0AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (12026075385784877162801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12026075385784877162801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1016987362650000000000 : Int) * 1 - (0 : Int) * 12026075385784877162801) * (12026075385784877162801 : Int) = (1016987362650000000000 : Int) * 12026075385784877162801 * 1 := rfl
  have hBridge16 : (q11EdgeS002G035082E0AtanReduced - ((q11EdgeS002G035082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (1016987362650000000000) (12026075385784877162801) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (12026075385784877162801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1016987362650000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 12026075385784877162801 * 1 := rfl
  have hBridge22 : (q11EdgeS002G035082E0AtanReduced * ((q11EdgeS002G035082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G035082E0AtanReduced * ((q11EdgeS002G035082E0AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (12026075385784877162801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12026075385784877162801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1016987362650000000000 : Int) * 1 * (12026075385784877162801 : Int) = (1016987362650000000000 : Int) * 12026075385784877162801 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G035082E0AtanReduced - ((q11EdgeS002G035082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G035082E0AtanReduced * ((q11EdgeS002G035082E0AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1016987362650000000000) (12026075385784877162801) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G035082E0AtanRatio = N3.frac (1016987362650000000000) (12026075385784877162801) := rfl
  have hInt35 : (12026075385784877162801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (12026075385784877162801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (1016987362650000000000 : Int) * 12026075385784877162801 = (1016987362650000000000 : Int) * 12026075385784877162801 := rfl
  have hBridge38 : ((q11EdgeS002G035082E0AtanReduced - ((q11EdgeS002G035082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G035082E0AtanReduced * ((q11EdgeS002G035082E0AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G035082E0AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G035082E0AtanDown_exact : rdn q11EdgeS002G035082E0AtanRatio = q11EdgeS002G035082E0AtanDown := by
  have hBridge1 : q11EdgeS002G035082E0AtanRatio = N3.frac (1016987362650000000000) (12026075385784877162801) := rfl
  have hInt2 : 0 < (12026075385784877162801 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (92980410870 : Int) * 12026075385784877162801 ≤ (1016987362650000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11051088936683139953130 rfl
  have hInt4 : (1016987362650000000000 : Int) * 1099511627776 < ((92980410870 : Int)+1) * 12026075385784877162801 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 974986449101737209670 rfl
  have hBridge5 : (rdn q11EdgeS002G035082E0AtanRatio) = N3.frac (92980410870) 1099511627776 := root129_rdn_cert (92980410870 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G035082E0AtanDown = N3.frac (46490205435) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (92980410870 : Int) * 549755813888 = (46490205435 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G035082E0AtanRatio) = q11EdgeS002G035082E0AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G035082E0AtanUp_exact : rup q11EdgeS002G035082E0AtanRatio = q11EdgeS002G035082E0AtanUp := by
  have hBridge1 : q11EdgeS002G035082E0AtanRatio = N3.frac (1016987362650000000000) (12026075385784877162801) := rfl
  have hInt2 : 0 < (12026075385784877162801 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((92980410871 : Int)-1) * 12026075385784877162801 < (1016987362650000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11051088936683139953129 rfl
  have hInt4 : (1016987362650000000000 : Int) * 1099511627776 ≤ (92980410871 : Int) * 12026075385784877162801 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 974986449101737209671 rfl
  have hBridge5 : (rup q11EdgeS002G035082E0AtanRatio) = N3.frac (92980410871) 1099511627776 := root129_rup_cert (92980410871 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G035082E0AtanUp = N3.frac (92980410871) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (92980410871 : Int) * 1099511627776 = (92980410871 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G035082E0AtanRatio) = q11EdgeS002G035082E0AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G035082E0AtanH0 : Rat := ((193712200987033146161688449400962176896078306351145907613598931250122579974897116624867619947127974727582672412774535473 : Rat) / (77 * 2 ^ 390))
def q11EdgeS002G035082E0AtanH1 : Rat := ((639722189607390484972165607340215124335521227908463441006740915924547607464649365783945804235637 : Rat) / (231 * 2 ^ 312))
def q11EdgeS002G035082E0AtanH2 : Rat := ((2114939539132181046989185344972461754072993481085510277922550833894308293 : Rat) / (385 * 2 ^ 234))
def q11EdgeS002G035082E0AtanH3 : Rat := ((999226375237672342055062978674549233489002632471 : Rat) / (77 * 2 ^ 156))
def q11EdgeS002G035082E0AtanH4 : Rat := ((3305093951127733698588959 : Rat) / (99 * 2 ^ 78))
def q11EdgeS002G035082E0AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G035082E0AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G035082E0AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G035082E0AtanP1 : Rat := ((2161339201388503539225 : Rat) / (1 * 2 ^ 78))
def q11EdgeS002G035082E0AtanP2 : Rat := ((4671387143458694259259402318440351113600625 : Rat) / (1 * 2 ^ 156))
def q11EdgeS002G035082E0AtanP3 : Rat := ((10096452158019537065134868985994883570101281960286137845672015625 : Rat) / (1 * 2 ^ 234))
def q11EdgeS002G035082E0AtanP4 : Rat := ((21821857844071179379754961807930827798506431465846706336021426005746810543852000390625 : Rat) / (1 * 2 ^ 312))
def q11EdgeS002G035082E0AtanP5 : Rat := ((47164436805518254432653746101593373792928310851458142854184536524994989017811549072067174606978895009765625 : Rat) / (1 * 2 ^ 390))
def q11EdgeS002G035082E0AtanP6 : Rat := ((101938346179177367050884250766304712109925586956331183203899527430284321633987424148803751961953115886027072230939261250244140625 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS002G035082E0AtanH6_exact : hsum (-q11EdgeS002G035082E0AtanDown ^ 2) 6 0 = q11EdgeS002G035082E0AtanH6 := by
  have hBridge1 : q11EdgeS002G035082E0AtanDown = N3.frac (46490205435) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (46490205435 : Int) * (46490205435 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2161339201388503539225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G035082E0AtanDown * q11EdgeS002G035082E0AtanDown) = N3.frac (2161339201388503539225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082E0AtanDown ^ 2) = (q11EdgeS002G035082E0AtanDown * q11EdgeS002G035082E0AtanDown) := pow_two q11EdgeS002G035082E0AtanDown
  have hBridge8 : (q11EdgeS002G035082E0AtanDown ^ 2) = N3.frac (2161339201388503539225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G035082E0AtanDown ^ 2)) = N3.frac (-2161339201388503539225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2161339201388503539225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G035082E0AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G035082E0AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G035082E0AtanH5_exact : hsum (-q11EdgeS002G035082E0AtanDown ^ 2) 5 1 = q11EdgeS002G035082E0AtanH5 := by
  have hBridge1 : q11EdgeS002G035082E0AtanDown = N3.frac (46490205435) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (46490205435 : Int) * (46490205435 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2161339201388503539225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G035082E0AtanDown * q11EdgeS002G035082E0AtanDown) = N3.frac (2161339201388503539225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082E0AtanDown ^ 2) = (q11EdgeS002G035082E0AtanDown * q11EdgeS002G035082E0AtanDown) := pow_two q11EdgeS002G035082E0AtanDown
  have hBridge8 : (q11EdgeS002G035082E0AtanDown ^ 2) = N3.frac (2161339201388503539225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G035082E0AtanDown ^ 2)) = N3.frac (-2161339201388503539225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2161339201388503539225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G035082E0AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G035082E0AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-2161339201388503539225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G035082E0AtanDown ^ 2)) * q11EdgeS002G035082E0AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G035082E0AtanDown ^ 2)) * q11EdgeS002G035082E0AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G035082E0AtanDown ^ 2)) * q11EdgeS002G035082E0AtanH6)) = q11EdgeS002G035082E0AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G035082E0AtanDown ^ 2) 5 0 q11EdgeS002G035082E0AtanH6 q11EdgeS002G035082E0AtanH5 q11EdgeS002G035082E0AtanH6_exact hBridge33
private theorem root158SharedFracBridge_ee2e33857228820f : q11EdgeS002G035082E0AtanH4 = N3.frac (3305093951127733698588959) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G035082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G035082E0AtanH4_exact : hsum (-q11EdgeS002G035082E0AtanDown ^ 2) 4 2 = q11EdgeS002G035082E0AtanH4 := by
  have hBridge1 : q11EdgeS002G035082E0AtanDown = N3.frac (46490205435) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (46490205435 : Int) * (46490205435 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2161339201388503539225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G035082E0AtanDown * q11EdgeS002G035082E0AtanDown) = N3.frac (2161339201388503539225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082E0AtanDown ^ 2) = (q11EdgeS002G035082E0AtanDown * q11EdgeS002G035082E0AtanDown) := pow_two q11EdgeS002G035082E0AtanDown
  have hBridge8 : (q11EdgeS002G035082E0AtanDown ^ 2) = N3.frac (2161339201388503539225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G035082E0AtanDown ^ 2)) = N3.frac (-2161339201388503539225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2161339201388503539225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G035082E0AtanH4 = N3.frac (3305093951127733698588959) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_ee2e33857228820f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G035082E0AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2161339201388503539225 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-2161339201388503539225 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G035082E0AtanDown ^ 2)) * q11EdgeS002G035082E0AtanH5) = N3.frac (-2161339201388503539225) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-2161339201388503539225 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3305093951127733698588959 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G035082E0AtanDown ^ 2)) * q11EdgeS002G035082E0AtanH5)) = N3.frac (3305093951127733698588959) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3305093951127733698588959 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3305093951127733698588959 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G035082E0AtanDown ^ 2)) * q11EdgeS002G035082E0AtanH5)) = q11EdgeS002G035082E0AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G035082E0AtanDown ^ 2) 4 1 q11EdgeS002G035082E0AtanH5 q11EdgeS002G035082E0AtanH4 q11EdgeS002G035082E0AtanH5_exact hBridge33
private theorem root158SharedFracBridge_48387fe88fa7e562 : q11EdgeS002G035082E0AtanH3 = N3.frac (999226375237672342055062978674549233489002632471) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G035082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G035082E0AtanH3_exact : hsum (-q11EdgeS002G035082E0AtanDown ^ 2) 3 3 = q11EdgeS002G035082E0AtanH3 := by
  have hBridge1 : q11EdgeS002G035082E0AtanDown = N3.frac (46490205435) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (46490205435 : Int) * (46490205435 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2161339201388503539225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G035082E0AtanDown * q11EdgeS002G035082E0AtanDown) = N3.frac (2161339201388503539225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082E0AtanDown ^ 2) = (q11EdgeS002G035082E0AtanDown * q11EdgeS002G035082E0AtanDown) := pow_two q11EdgeS002G035082E0AtanDown
  have hBridge8 : (q11EdgeS002G035082E0AtanDown ^ 2) = N3.frac (2161339201388503539225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G035082E0AtanDown ^ 2)) = N3.frac (-2161339201388503539225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2161339201388503539225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G035082E0AtanH3 = N3.frac (999226375237672342055062978674549233489002632471) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_48387fe88fa7e562
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G035082E0AtanH4 = N3.frac (3305093951127733698588959) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_ee2e33857228820f
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2161339201388503539225 : Int) * (3305093951127733698588959 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-793714346760487744281477688270763217778712975 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G035082E0AtanDown ^ 2)) * q11EdgeS002G035082E0AtanH4) = N3.frac (-793714346760487744281477688270763217778712975) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-793714346760487744281477688270763217778712975 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (999226375237672342055062978674549233489002632471 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G035082E0AtanDown ^ 2)) * q11EdgeS002G035082E0AtanH4)) = N3.frac (999226375237672342055062978674549233489002632471) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (999226375237672342055062978674549233489002632471 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (999226375237672342055062978674549233489002632471 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G035082E0AtanDown ^ 2)) * q11EdgeS002G035082E0AtanH4)) = q11EdgeS002G035082E0AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G035082E0AtanDown ^ 2) 3 2 q11EdgeS002G035082E0AtanH4 q11EdgeS002G035082E0AtanH3 q11EdgeS002G035082E0AtanH4_exact hBridge33
private theorem root158SharedFracBridge_080553d2c6705d2f : q11EdgeS002G035082E0AtanH2 = N3.frac (2114939539132181046989185344972461754072993481085510277922550833894308293) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G035082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G035082E0AtanH2_exact : hsum (-q11EdgeS002G035082E0AtanDown ^ 2) 2 4 = q11EdgeS002G035082E0AtanH2 := by
  have hBridge1 : q11EdgeS002G035082E0AtanDown = N3.frac (46490205435) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (46490205435 : Int) * (46490205435 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2161339201388503539225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G035082E0AtanDown * q11EdgeS002G035082E0AtanDown) = N3.frac (2161339201388503539225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082E0AtanDown ^ 2) = (q11EdgeS002G035082E0AtanDown * q11EdgeS002G035082E0AtanDown) := pow_two q11EdgeS002G035082E0AtanDown
  have hBridge8 : (q11EdgeS002G035082E0AtanDown ^ 2) = N3.frac (2161339201388503539225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G035082E0AtanDown ^ 2)) = N3.frac (-2161339201388503539225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2161339201388503539225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G035082E0AtanH2 = N3.frac (2114939539132181046989185344972461754072993481085510277922550833894308293) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_080553d2c6705d2f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G035082E0AtanH3 = N3.frac (999226375237672342055062978674549233489002632471) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_48387fe88fa7e562
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-2161339201388503539225 : Int) * (999226375237672342055062978674549233489002632471 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-2159667135862519908143892121772417056389616468593756213501325407174975 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G035082E0AtanDown ^ 2)) * q11EdgeS002G035082E0AtanH3) = N3.frac (-2159667135862519908143892121772417056389616468593756213501325407174975) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-2159667135862519908143892121772417056389616468593756213501325407174975 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2114939539132181046989185344972461754072993481085510277922550833894308293 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G035082E0AtanDown ^ 2)) * q11EdgeS002G035082E0AtanH3)) = N3.frac (2114939539132181046989185344972461754072993481085510277922550833894308293) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2114939539132181046989185344972461754072993481085510277922550833894308293 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2114939539132181046989185344972461754072993481085510277922550833894308293 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G035082E0AtanDown ^ 2)) * q11EdgeS002G035082E0AtanH3)) = q11EdgeS002G035082E0AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G035082E0AtanDown ^ 2) 2 3 q11EdgeS002G035082E0AtanH3 q11EdgeS002G035082E0AtanH2 q11EdgeS002G035082E0AtanH3_exact hBridge33
private theorem root158SharedFracBridge_d251715c5fda4dbc : q11EdgeS002G035082E0AtanH1 = N3.frac (639722189607390484972165607340215124335521227908463441006740915924547607464649365783945804235637) (((231 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G035082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G035082E0AtanH1_exact : hsum (-q11EdgeS002G035082E0AtanDown ^ 2) 1 5 = q11EdgeS002G035082E0AtanH1 := by
  have hBridge1 : q11EdgeS002G035082E0AtanDown = N3.frac (46490205435) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (46490205435 : Int) * (46490205435 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2161339201388503539225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G035082E0AtanDown * q11EdgeS002G035082E0AtanDown) = N3.frac (2161339201388503539225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082E0AtanDown ^ 2) = (q11EdgeS002G035082E0AtanDown * q11EdgeS002G035082E0AtanDown) := pow_two q11EdgeS002G035082E0AtanDown
  have hBridge8 : (q11EdgeS002G035082E0AtanDown ^ 2) = N3.frac (2161339201388503539225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G035082E0AtanDown ^ 2)) = N3.frac (-2161339201388503539225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2161339201388503539225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G035082E0AtanH1 = N3.frac (639722189607390484972165607340215124335521227908463441006740915924547607464649365783945804235637) (((231 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_d251715c5fda4dbc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G035082E0AtanH2 = N3.frac (2114939539132181046989185344972461754072993481085510277922550833894308293) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_080553d2c6705d2f
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((77 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-2161339201388503539225 : Int) * (2114939539132181046989185344972461754072993481085510277922550833894308293 : Int) * (((77 * 2 ^ 312 : Nat) : Int) : Int) = (-914220346898583582737338406198490878274497235541174984630897559409806476769641550882753658585 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G035082E0AtanDown ^ 2)) * q11EdgeS002G035082E0AtanH2) = N3.frac (-914220346898583582737338406198490878274497235541174984630897559409806476769641550882753658585) (((77 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((231 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 312 : Nat) : Int) + (-914220346898583582737338406198490878274497235541174984630897559409806476769641550882753658585 : Int) * 3) * (((231 * 2 ^ 312 : Nat) : Int) : Int) = (639722189607390484972165607340215124335521227908463441006740915924547607464649365783945804235637 : Int) * 3 * ((77 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G035082E0AtanDown ^ 2)) * q11EdgeS002G035082E0AtanH2)) = N3.frac (639722189607390484972165607340215124335521227908463441006740915924547607464649365783945804235637) (((231 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((231 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt31 : (((231 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt32 : (639722189607390484972165607340215124335521227908463441006740915924547607464649365783945804235637 : Int) * ((231 * 2 ^ 312 : Nat) : Int) = (639722189607390484972165607340215124335521227908463441006740915924547607464649365783945804235637 : Int) * ((231 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G035082E0AtanDown ^ 2)) * q11EdgeS002G035082E0AtanH2)) = q11EdgeS002G035082E0AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G035082E0AtanDown ^ 2) 1 4 q11EdgeS002G035082E0AtanH2 q11EdgeS002G035082E0AtanH1 q11EdgeS002G035082E0AtanH2_exact hBridge33
private theorem root158SharedFracBridge_06d1ed57db5335bd : q11EdgeS002G035082E0AtanH0 = N3.frac (193712200987033146161688449400962176896078306351145907613598931250122579974897116624867619947127974727582672412774535473) (((77 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G035082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G035082E0AtanH0_exact : hsum (-q11EdgeS002G035082E0AtanDown ^ 2) 0 6 = q11EdgeS002G035082E0AtanH0 := by
  have hBridge1 : q11EdgeS002G035082E0AtanDown = N3.frac (46490205435) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (46490205435 : Int) * (46490205435 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2161339201388503539225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G035082E0AtanDown * q11EdgeS002G035082E0AtanDown) = N3.frac (2161339201388503539225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082E0AtanDown ^ 2) = (q11EdgeS002G035082E0AtanDown * q11EdgeS002G035082E0AtanDown) := pow_two q11EdgeS002G035082E0AtanDown
  have hBridge8 : (q11EdgeS002G035082E0AtanDown ^ 2) = N3.frac (2161339201388503539225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G035082E0AtanDown ^ 2)) = N3.frac (-2161339201388503539225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2161339201388503539225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G035082E0AtanH0 = N3.frac (193712200987033146161688449400962176896078306351145907613598931250122579974897116624867619947127974727582672412774535473) (((77 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_06d1ed57db5335bd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G035082E0AtanH1 = N3.frac (639722189607390484972165607340215124335521227908463441006740915924547607464649365783945804235637) (((231 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_d251715c5fda4dbc
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((231 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt22 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-2161339201388503539225 : Int) * (639722189607390484972165607340215124335521227908463441006740915924547607464649365783945804235637 : Int) * (((77 * 2 ^ 390 : Nat) : Int) : Int) = (-460885548798847396422660212545551935354648773707813566050258646000336915041137268181884156944889550312390323457453775 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((231 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G035082E0AtanDown ^ 2)) * q11EdgeS002G035082E0AtanH1) = N3.frac (-460885548798847396422660212545551935354648773707813566050258646000336915041137268181884156944889550312390323457453775) (((77 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 390 : Nat) : Int) + (-460885548798847396422660212545551935354648773707813566050258646000336915041137268181884156944889550312390323457453775 : Int) * 1) * (((77 * 2 ^ 390 : Nat) : Int) : Int) = (193712200987033146161688449400962176896078306351145907613598931250122579974897116624867619947127974727582672412774535473 : Int) * 1 * ((77 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G035082E0AtanDown ^ 2)) * q11EdgeS002G035082E0AtanH1)) = N3.frac (193712200987033146161688449400962176896078306351145907613598931250122579974897116624867619947127974727582672412774535473) (((77 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (193712200987033146161688449400962176896078306351145907613598931250122579974897116624867619947127974727582672412774535473 : Int) * ((77 * 2 ^ 390 : Nat) : Int) = (193712200987033146161688449400962176896078306351145907613598931250122579974897116624867619947127974727582672412774535473 : Int) * ((77 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G035082E0AtanDown ^ 2)) * q11EdgeS002G035082E0AtanH1)) = q11EdgeS002G035082E0AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G035082E0AtanDown ^ 2) 0 5 q11EdgeS002G035082E0AtanH1 q11EdgeS002G035082E0AtanH0 q11EdgeS002G035082E0AtanH1_exact hBridge33
theorem q11EdgeS002G035082E0AtanP0_exact : (q11EdgeS002G035082E0AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G035082E0AtanP0 := by
  have hBridge1 : q11EdgeS002G035082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G035082E0AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_761034e453aed16f : q11EdgeS002G035082E0AtanP1 = N3.frac (2161339201388503539225) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G035082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G035082E0AtanP1_exact : (q11EdgeS002G035082E0AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G035082E0AtanP1 := by
  have hBridge1 : q11EdgeS002G035082E0AtanP1 = N3.frac (2161339201388503539225) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_761034e453aed16f
  have hBridge2 : q11EdgeS002G035082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G035082E0AtanDown = N3.frac (46490205435) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (46490205435 : Int) * (46490205435 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2161339201388503539225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G035082E0AtanDown * q11EdgeS002G035082E0AtanDown) = N3.frac (2161339201388503539225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G035082E0AtanDown ^ 2) = (q11EdgeS002G035082E0AtanDown * q11EdgeS002G035082E0AtanDown) := pow_two q11EdgeS002G035082E0AtanDown
  have hBridge10 : (q11EdgeS002G035082E0AtanDown ^ 2) = N3.frac (2161339201388503539225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2161339201388503539225 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2161339201388503539225 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G035082E0AtanP0 * (q11EdgeS002G035082E0AtanDown ^ 2)) = N3.frac (2161339201388503539225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2161339201388503539225 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (2161339201388503539225 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G035082E0AtanP0 * (q11EdgeS002G035082E0AtanDown ^ 2)) = q11EdgeS002G035082E0AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G035082E0AtanDown ^ 2) 0 q11EdgeS002G035082E0AtanP0 q11EdgeS002G035082E0AtanP1 q11EdgeS002G035082E0AtanP0_exact hBridge19
private theorem root158SharedFracBridge_b460e8da4b9fb1a4 : q11EdgeS002G035082E0AtanP2 = N3.frac (4671387143458694259259402318440351113600625) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G035082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G035082E0AtanP2_exact : (q11EdgeS002G035082E0AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G035082E0AtanP2 := by
  have hBridge1 : q11EdgeS002G035082E0AtanP2 = N3.frac (4671387143458694259259402318440351113600625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_b460e8da4b9fb1a4
  have hBridge2 : q11EdgeS002G035082E0AtanP1 = N3.frac (2161339201388503539225) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_761034e453aed16f
  have hBridge3 : q11EdgeS002G035082E0AtanDown = N3.frac (46490205435) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (46490205435 : Int) * (46490205435 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2161339201388503539225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G035082E0AtanDown * q11EdgeS002G035082E0AtanDown) = N3.frac (2161339201388503539225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G035082E0AtanDown ^ 2) = (q11EdgeS002G035082E0AtanDown * q11EdgeS002G035082E0AtanDown) := pow_two q11EdgeS002G035082E0AtanDown
  have hBridge10 : (q11EdgeS002G035082E0AtanDown ^ 2) = N3.frac (2161339201388503539225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2161339201388503539225 : Int) * (2161339201388503539225 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (4671387143458694259259402318440351113600625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G035082E0AtanP1 * (q11EdgeS002G035082E0AtanDown ^ 2)) = N3.frac (4671387143458694259259402318440351113600625) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4671387143458694259259402318440351113600625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (4671387143458694259259402318440351113600625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G035082E0AtanP1 * (q11EdgeS002G035082E0AtanDown ^ 2)) = q11EdgeS002G035082E0AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G035082E0AtanDown ^ 2) 1 q11EdgeS002G035082E0AtanP1 q11EdgeS002G035082E0AtanP2 q11EdgeS002G035082E0AtanP1_exact hBridge19
private theorem root158SharedFracBridge_d4fd4d99ced678fc : q11EdgeS002G035082E0AtanP3 = N3.frac (10096452158019537065134868985994883570101281960286137845672015625) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G035082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G035082E0AtanP3_exact : (q11EdgeS002G035082E0AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G035082E0AtanP3 := by
  have hBridge1 : q11EdgeS002G035082E0AtanP3 = N3.frac (10096452158019537065134868985994883570101281960286137845672015625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_d4fd4d99ced678fc
  have hBridge2 : q11EdgeS002G035082E0AtanP2 = N3.frac (4671387143458694259259402318440351113600625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_b460e8da4b9fb1a4
  have hBridge3 : q11EdgeS002G035082E0AtanDown = N3.frac (46490205435) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (46490205435 : Int) * (46490205435 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2161339201388503539225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G035082E0AtanDown * q11EdgeS002G035082E0AtanDown) = N3.frac (2161339201388503539225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G035082E0AtanDown ^ 2) = (q11EdgeS002G035082E0AtanDown * q11EdgeS002G035082E0AtanDown) := pow_two q11EdgeS002G035082E0AtanDown
  have hBridge10 : (q11EdgeS002G035082E0AtanDown ^ 2) = N3.frac (2161339201388503539225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4671387143458694259259402318440351113600625 : Int) * (2161339201388503539225 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (10096452158019537065134868985994883570101281960286137845672015625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G035082E0AtanP2 * (q11EdgeS002G035082E0AtanDown ^ 2)) = N3.frac (10096452158019537065134868985994883570101281960286137845672015625) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10096452158019537065134868985994883570101281960286137845672015625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (10096452158019537065134868985994883570101281960286137845672015625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G035082E0AtanP2 * (q11EdgeS002G035082E0AtanDown ^ 2)) = q11EdgeS002G035082E0AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G035082E0AtanDown ^ 2) 2 q11EdgeS002G035082E0AtanP2 q11EdgeS002G035082E0AtanP3 q11EdgeS002G035082E0AtanP2_exact hBridge19
private theorem root158SharedFracBridge_c16362605bff8df1 : q11EdgeS002G035082E0AtanP4 = N3.frac (21821857844071179379754961807930827798506431465846706336021426005746810543852000390625) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G035082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G035082E0AtanP4_exact : (q11EdgeS002G035082E0AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G035082E0AtanP4 := by
  have hBridge1 : q11EdgeS002G035082E0AtanP4 = N3.frac (21821857844071179379754961807930827798506431465846706336021426005746810543852000390625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_c16362605bff8df1
  have hBridge2 : q11EdgeS002G035082E0AtanP3 = N3.frac (10096452158019537065134868985994883570101281960286137845672015625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_d4fd4d99ced678fc
  have hBridge3 : q11EdgeS002G035082E0AtanDown = N3.frac (46490205435) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (46490205435 : Int) * (46490205435 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2161339201388503539225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G035082E0AtanDown * q11EdgeS002G035082E0AtanDown) = N3.frac (2161339201388503539225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G035082E0AtanDown ^ 2) = (q11EdgeS002G035082E0AtanDown * q11EdgeS002G035082E0AtanDown) := pow_two q11EdgeS002G035082E0AtanDown
  have hBridge10 : (q11EdgeS002G035082E0AtanDown ^ 2) = N3.frac (2161339201388503539225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10096452158019537065134868985994883570101281960286137845672015625 : Int) * (2161339201388503539225 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (21821857844071179379754961807930827798506431465846706336021426005746810543852000390625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G035082E0AtanP3 * (q11EdgeS002G035082E0AtanDown ^ 2)) = N3.frac (21821857844071179379754961807930827798506431465846706336021426005746810543852000390625) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (21821857844071179379754961807930827798506431465846706336021426005746810543852000390625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (21821857844071179379754961807930827798506431465846706336021426005746810543852000390625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G035082E0AtanP3 * (q11EdgeS002G035082E0AtanDown ^ 2)) = q11EdgeS002G035082E0AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G035082E0AtanDown ^ 2) 3 q11EdgeS002G035082E0AtanP3 q11EdgeS002G035082E0AtanP4 q11EdgeS002G035082E0AtanP3_exact hBridge19
private theorem root158SharedFracBridge_b32733963a2ba21b : q11EdgeS002G035082E0AtanP5 = N3.frac (47164436805518254432653746101593373792928310851458142854184536524994989017811549072067174606978895009765625) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G035082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G035082E0AtanP5_exact : (q11EdgeS002G035082E0AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G035082E0AtanP5 := by
  have hBridge1 : q11EdgeS002G035082E0AtanP5 = N3.frac (47164436805518254432653746101593373792928310851458142854184536524994989017811549072067174606978895009765625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_b32733963a2ba21b
  have hBridge2 : q11EdgeS002G035082E0AtanP4 = N3.frac (21821857844071179379754961807930827798506431465846706336021426005746810543852000390625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_c16362605bff8df1
  have hBridge3 : q11EdgeS002G035082E0AtanDown = N3.frac (46490205435) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (46490205435 : Int) * (46490205435 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2161339201388503539225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G035082E0AtanDown * q11EdgeS002G035082E0AtanDown) = N3.frac (2161339201388503539225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G035082E0AtanDown ^ 2) = (q11EdgeS002G035082E0AtanDown * q11EdgeS002G035082E0AtanDown) := pow_two q11EdgeS002G035082E0AtanDown
  have hBridge10 : (q11EdgeS002G035082E0AtanDown ^ 2) = N3.frac (2161339201388503539225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (21821857844071179379754961807930827798506431465846706336021426005746810543852000390625 : Int) * (2161339201388503539225 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (47164436805518254432653746101593373792928310851458142854184536524994989017811549072067174606978895009765625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G035082E0AtanP4 * (q11EdgeS002G035082E0AtanDown ^ 2)) = N3.frac (47164436805518254432653746101593373792928310851458142854184536524994989017811549072067174606978895009765625) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (47164436805518254432653746101593373792928310851458142854184536524994989017811549072067174606978895009765625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (47164436805518254432653746101593373792928310851458142854184536524994989017811549072067174606978895009765625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G035082E0AtanP4 * (q11EdgeS002G035082E0AtanDown ^ 2)) = q11EdgeS002G035082E0AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G035082E0AtanDown ^ 2) 4 q11EdgeS002G035082E0AtanP4 q11EdgeS002G035082E0AtanP5 q11EdgeS002G035082E0AtanP4_exact hBridge19
private theorem root158SharedFracBridge_1e5e6c9821433af0 : q11EdgeS002G035082E0AtanP6 = N3.frac (101938346179177367050884250766304712109925586956331183203899527430284321633987424148803751961953115886027072230939261250244140625) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G035082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G035082E0AtanP6_exact : (q11EdgeS002G035082E0AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G035082E0AtanP6 := by
  have hBridge1 : q11EdgeS002G035082E0AtanP6 = N3.frac (101938346179177367050884250766304712109925586956331183203899527430284321633987424148803751961953115886027072230939261250244140625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_1e5e6c9821433af0
  have hBridge2 : q11EdgeS002G035082E0AtanP5 = N3.frac (47164436805518254432653746101593373792928310851458142854184536524994989017811549072067174606978895009765625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_b32733963a2ba21b
  have hBridge3 : q11EdgeS002G035082E0AtanDown = N3.frac (46490205435) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (46490205435 : Int) * (46490205435 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2161339201388503539225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G035082E0AtanDown * q11EdgeS002G035082E0AtanDown) = N3.frac (2161339201388503539225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G035082E0AtanDown ^ 2) = (q11EdgeS002G035082E0AtanDown * q11EdgeS002G035082E0AtanDown) := pow_two q11EdgeS002G035082E0AtanDown
  have hBridge10 : (q11EdgeS002G035082E0AtanDown ^ 2) = N3.frac (2161339201388503539225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (47164436805518254432653746101593373792928310851458142854184536524994989017811549072067174606978895009765625 : Int) * (2161339201388503539225 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (101938346179177367050884250766304712109925586956331183203899527430284321633987424148803751961953115886027072230939261250244140625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G035082E0AtanP5 * (q11EdgeS002G035082E0AtanDown ^ 2)) = N3.frac (101938346179177367050884250766304712109925586956331183203899527430284321633987424148803751961953115886027072230939261250244140625) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (101938346179177367050884250766304712109925586956331183203899527430284321633987424148803751961953115886027072230939261250244140625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (101938346179177367050884250766304712109925586956331183203899527430284321633987424148803751961953115886027072230939261250244140625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G035082E0AtanP5 * (q11EdgeS002G035082E0AtanDown ^ 2)) = q11EdgeS002G035082E0AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G035082E0AtanDown ^ 2) 5 q11EdgeS002G035082E0AtanP5 q11EdgeS002G035082E0AtanP6 q11EdgeS002G035082E0AtanP5_exact hBridge19
def q11EdgeS002G035082E0AtanSeries : QI := ⟨((35383554229967192242336829697657898438863529844236862711973791929107324143081197596811195643214764500404486918722349466231379068002445273449303230926859985 : Rat) / (1001 * 2 ^ 507)), ((35383554230349375962978366750115133336707251812250608877424921643041856008783357960614675659104971588486185546293183731357847200283612451353585451824271663 : Rat) / (1001 * 2 ^ 507))⟩
def q11EdgeS002G035082E0AtanShifted : QI := ⟨((35383554229967192242336829697657898438863529844236862711973791929107324143081197596811195643214764500404486918722349466231379068002445273449303230926859985 : Rat) / (1001 * 2 ^ 507)), ((35383554230349375962978366750115133336707251812250608877424921643041856008783357960614675659104971588486185546293183731357847200283612451353585451824271663 : Rat) / (1001 * 2 ^ 507))⟩
def q11EdgeS002G035082E0AtanPositive : QI := ⟨((59454806586506555667519830788321026748483123080532473658693610094290980099489777897964806468531570621958982653499303802774196776868384725380328459846782480173451523795969 : Rat) / (95462799072265625 * 2 ^ 507)), ((59454806586543003547572263994068613878595673035460812595149069619810499990507380450937656044644212699874376175715957770094029786359413249950376521611591868925977271849983 : Rat) / (95462799072265625 * 2 ^ 507))⟩
def q11EdgeS002G035082E0AtanValue : QI := ⟨((408587277961 : Rat) / 274877906944), ((817174555923 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_ca5fff9b9c2d6e8b : q11EdgeS002G035082E0AtanSeries.lo = N3.frac (35383554229967192242336829697657898438863529844236862711973791929107324143081197596811195643214764500404486918722349466231379068002445273449303230926859985) (((1001 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G035082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_70831a1130a8e79c : q11EdgeS002G035082E0AtanSeries.hi = N3.frac (35383554230349375962978366750115133336707251812250608877424921643041856008783357960614675659104971588486185546293183731357847200283612451353585451824271663) (((1001 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G035082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G035082E0AtanSeries_exact : atser q11EdgeS002G035082E0AtanRatio = q11EdgeS002G035082E0AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G035082E0AtanRatio q11EdgeS002G035082E0AtanDown q11EdgeS002G035082E0AtanUp q11EdgeS002G035082E0AtanH0 q11EdgeS002G035082E0AtanP6 q11EdgeS002G035082E0AtanSeries
    q11EdgeS002G035082E0AtanDown_exact q11EdgeS002G035082E0AtanUp_exact q11EdgeS002G035082E0AtanH0_exact q11EdgeS002G035082E0AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G035082E0AtanDown = N3.frac (46490205435) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G035082E0AtanUp = N3.frac (92980410871) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G035082E0AtanH0 = N3.frac (193712200987033146161688449400962176896078306351145907613598931250122579974897116624867619947127974727582672412774535473) (((77 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_06d1ed57db5335bd
  have hBridge7 : q11EdgeS002G035082E0AtanP6 = N3.frac (101938346179177367050884250766304712109925586956331183203899527430284321633987424148803751961953115886027072230939261250244140625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_1e5e6c9821433af0
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (46490205435 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 46490205435 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G035082E0AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt14 : (((77 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt15 : (46490205435 : Int) * (193712200987033146161688449400962176896078306351145907613598931250122579974897116624867619947127974727582672412774535473 : Int) * (((77 * 2 ^ 429 : Nat) : Int) : Int) = (9005720019153180736211277739117334290563491108111638492615744913514640111965184094879249481021483383320806601416195272476464895755 : Int) * 549755813888 * ((77 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G035082E0AtanDown * q11EdgeS002G035082E0AtanH0) = N3.frac (9005720019153180736211277739117334290563491108111638492615744913514640111965184094879249481021483383320806601416195272476464895755) (((77 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (46490205435 : Int) * (101938346179177367050884250766304712109925586956331183203899527430284321633987424148803751961953115886027072230939261250244140625 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (4739134655574103113498008916531562241798972840162793081045910523333335753223690226884366438209984661379760633987950018530985041561279296875 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G035082E0AtanDown * q11EdgeS002G035082E0AtanP6) = N3.frac (4739134655574103113498008916531562241798972840162793081045910523333335753223690226884366438209984661379760633987950018530985041561279296875) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (4739134655574103113498008916531562241798972840162793081045910523333335753223690226884366438209984661379760633987950018530985041561279296875 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (4739134655574103113498008916531562241798972840162793081045910523333335753223690226884366438209984661379760633987950018530985041561279296875 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G035082E0AtanDown * q11EdgeS002G035082E0AtanP6) / (13 : Rat)) = N3.frac (4739134655574103113498008916531562241798972840162793081045910523333335753223690226884366438209984661379760633987950018530985041561279296875) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((77 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt32 : ((9005720019153180736211277739117334290563491108111638492615744913514640111965184094879249481021483383320806601416195272476464895755 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (4739134655574103113498008916531562241798972840162793081045910523333335753223690226884366438209984661379760633987950018530985041561279296875 : Int) * ((77 * 2 ^ 429 : Nat) : Int)) * (((1001 * 2 ^ 507 : Nat) : Int) : Int) = (35383554229967192242336829697657898438863529844236862711973791929107324143081197596811195643214764500404486918722349466231379068002445273449303230926859985 : Int) * ((77 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G035082E0AtanDown * q11EdgeS002G035082E0AtanH0) - ((q11EdgeS002G035082E0AtanDown * q11EdgeS002G035082E0AtanP6) / (13 : Rat))) = N3.frac (35383554229967192242336829697657898438863529844236862711973791929107324143081197596811195643214764500404486918722349466231379068002445273449303230926859985) (((1001 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((77 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt37 : ((9005720019153180736211277739117334290563491108111638492615744913514640111965184094879249481021483383320806601416195272476464895755 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (4739134655574103113498008916531562241798972840162793081045910523333335753223690226884366438209984661379760633987950018530985041561279296875 : Int) * ((77 * 2 ^ 429 : Nat) : Int)) * (((1001 * 2 ^ 507 : Nat) : Int) : Int) = (35383554229967922069073788109537377132236675704822099753791176999241805213301790930517192091509704692835971256360201949369013212305299045145703667938578735 : Int) * ((77 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G035082E0AtanDown * q11EdgeS002G035082E0AtanH0) + ((q11EdgeS002G035082E0AtanDown * q11EdgeS002G035082E0AtanP6) / (13 : Rat))) = N3.frac (35383554229967922069073788109537377132236675704822099753791176999241805213301790930517192091509704692835971256360201949369013212305299045145703667938578735) (((1001 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((92980410871 : Int) * 549755813888 - (46490205435 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS002G035082E0AtanUp - q11EdgeS002G035082E0AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt47 : ((35383554229967922069073788109537377132236675704822099753791176999241805213301790930517192091509704692835971256360201949369013212305299045145703667938578735 : Int) * 1099511627776 + (1 : Int) * ((1001 * 2 ^ 507 : Nat) : Int)) * (((1001 * 2 ^ 507 : Nat) : Int) : Int) = (35383554230349375962978366750115133336707251812250608877424921643041856008783357960614675659104971588486185546293183731357847200283612451353585451824271663 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G035082E0AtanDown * q11EdgeS002G035082E0AtanH0) + ((q11EdgeS002G035082E0AtanDown * q11EdgeS002G035082E0AtanP6) / (13 : Rat))) + (q11EdgeS002G035082E0AtanUp - q11EdgeS002G035082E0AtanDown)) = N3.frac (35383554230349375962978366750115133336707251812250608877424921643041856008783357960614675659104971588486185546293183731357847200283612451353585451824271663) (((1001 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G035082E0AtanSeries.lo = N3.frac (35383554229967192242336829697657898438863529844236862711973791929107324143081197596811195643214764500404486918722349466231379068002445273449303230926859985) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ca5fff9b9c2d6e8b
  have hBridge52 : q11EdgeS002G035082E0AtanSeries.hi = N3.frac (35383554230349375962978366750115133336707251812250608877424921643041856008783357960614675659104971588486185546293183731357847200283612451353585451824271663) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_70831a1130a8e79c
  have hInt53 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt54 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt55 : (35383554229967192242336829697657898438863529844236862711973791929107324143081197596811195643214764500404486918722349466231379068002445273449303230926859985 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) = (35383554229967192242336829697657898438863529844236862711973791929107324143081197596811195643214764500404486918722349466231379068002445273449303230926859985 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G035082E0AtanDown * q11EdgeS002G035082E0AtanH0) - ((q11EdgeS002G035082E0AtanDown * q11EdgeS002G035082E0AtanP6) / (13 : Rat))) = q11EdgeS002G035082E0AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt58 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt59 : (35383554230349375962978366750115133336707251812250608877424921643041856008783357960614675659104971588486185546293183731357847200283612451353585451824271663 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) = (35383554230349375962978366750115133336707251812250608877424921643041856008783357960614675659104971588486185546293183731357847200283612451353585451824271663 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G035082E0AtanDown * q11EdgeS002G035082E0AtanH0) + ((q11EdgeS002G035082E0AtanDown * q11EdgeS002G035082E0AtanP6) / (13 : Rat))) + (q11EdgeS002G035082E0AtanUp - q11EdgeS002G035082E0AtanDown)) = q11EdgeS002G035082E0AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_5aff16ad912c29d5 : q11EdgeS002G035082E0AtanShifted.lo = N3.frac (35383554229967192242336829697657898438863529844236862711973791929107324143081197596811195643214764500404486918722349466231379068002445273449303230926859985) (((1001 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G035082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_13250107ae55d5c6 : q11EdgeS002G035082E0AtanShifted.hi = N3.frac (35383554230349375962978366750115133336707251812250608877424921643041856008783357960614675659104971588486185546293183731357847200283612451353585451824271663) (((1001 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G035082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G035082E0AtanShifted_exact : atanS q11EdgeS002G035082E0AtanReduced = q11EdgeS002G035082E0AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G035082E0AtanReduced q11EdgeS002G035082E0AtanRatio q11EdgeS002G035082E0AtanIndex q11EdgeS002G035082E0AtanSeries q11EdgeS002G035082E0AtanShifted
    q11EdgeS002G035082E0AtanIndex_exact q11EdgeS002G035082E0AtanRatio_exact q11EdgeS002G035082E0AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G035082E0AtanSeries.lo = N3.frac (35383554229967192242336829697657898438863529844236862711973791929107324143081197596811195643214764500404486918722349466231379068002445273449303230926859985) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ca5fff9b9c2d6e8b
  have hBridge5 : q11EdgeS002G035082E0AtanSeries.hi = N3.frac (35383554230349375962978366750115133336707251812250608877424921643041856008783357960614675659104971588486185546293183731357847200283612451353585451824271663) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_70831a1130a8e79c
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt8 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt9 : ((0 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) + (35383554229967192242336829697657898438863529844236862711973791929107324143081197596811195643214764500404486918722349466231379068002445273449303230926859985 : Int) * 1) * (((1001 * 2 ^ 507 : Nat) : Int) : Int) = (35383554229967192242336829697657898438863529844236862711973791929107324143081197596811195643214764500404486918722349466231379068002445273449303230926859985 : Int) * 1 * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G035082E0AtanSeries.lo) = N3.frac (35383554229967192242336829697657898438863529844236862711973791929107324143081197596811195643214764500404486918722349466231379068002445273449303230926859985) (((1001 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt13 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt14 : ((0 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) + (35383554230349375962978366750115133336707251812250608877424921643041856008783357960614675659104971588486185546293183731357847200283612451353585451824271663 : Int) * 1) * (((1001 * 2 ^ 507 : Nat) : Int) : Int) = (35383554230349375962978366750115133336707251812250608877424921643041856008783357960614675659104971588486185546293183731357847200283612451353585451824271663 : Int) * 1 * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G035082E0AtanSeries.hi) = N3.frac (35383554230349375962978366750115133336707251812250608877424921643041856008783357960614675659104971588486185546293183731357847200283612451353585451824271663) (((1001 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G035082E0AtanShifted.lo = N3.frac (35383554229967192242336829697657898438863529844236862711973791929107324143081197596811195643214764500404486918722349466231379068002445273449303230926859985) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5aff16ad912c29d5
  have hBridge17 : q11EdgeS002G035082E0AtanShifted.hi = N3.frac (35383554230349375962978366750115133336707251812250608877424921643041856008783357960614675659104971588486185546293183731357847200283612451353585451824271663) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_13250107ae55d5c6
  have hInt18 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt19 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt20 : (35383554229967192242336829697657898438863529844236862711973791929107324143081197596811195643214764500404486918722349466231379068002445273449303230926859985 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) = (35383554229967192242336829697657898438863529844236862711973791929107324143081197596811195643214764500404486918722349466231379068002445273449303230926859985 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G035082E0AtanSeries.lo) = q11EdgeS002G035082E0AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt23 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt24 : (35383554230349375962978366750115133336707251812250608877424921643041856008783357960614675659104971588486185546293183731357847200283612451353585451824271663 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) = (35383554230349375962978366750115133336707251812250608877424921643041856008783357960614675659104971588486185546293183731357847200283612451353585451824271663 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G035082E0AtanSeries.hi) = q11EdgeS002G035082E0AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G035082E0AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_07752bbdd444a97a : q11EdgeS002G035082E0AtanPositive.lo = N3.frac (59454806586506555667519830788321026748483123080532473658693610094290980099489777897964806468531570621958982653499303802774196776868384725380328459846782480173451523795969) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G035082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_cae6c92b2cf52fdd : q11EdgeS002G035082E0AtanPositive.hi = N3.frac (59454806586543003547572263994068613878595673035460812595149069619810499990507380450937656044644212699874376175715957770094029786359413249950376521611591868925977271849983) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G035082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G035082E0AtanPositive_exact : atanP q11EdgeS002G035082E0AtanMagnitude = q11EdgeS002G035082E0AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G035082E0AtanMagnitude q11EdgeS002G035082E0AtanReduced q11EdgeS002G035082E0AtanShifted q11EdgeS002G035082E0AtanPositive
    q11EdgeS002G035082E0AtanReduced_exact q11EdgeS002G035082E0AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G035082E0AtanMagnitude = N3.frac (12026075385784877162801) (1016987362650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1016987362650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1016987362649999999999 rfl
  have hInt7 : (1 : Int) * 1016987362650000000000 < (12026075385784877162801 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11009088023134877162800 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G035082E0AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G035082E0AtanShifted.lo = N3.frac (35383554229967192242336829697657898438863529844236862711973791929107324143081197596811195643214764500404486918722349466231379068002445273449303230926859985) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5aff16ad912c29d5
  have hBridge24 : q11EdgeS002G035082E0AtanShifted.hi = N3.frac (35383554230349375962978366750115133336707251812250608877424921643041856008783357960614675659104971588486185546293183731357847200283612451353585451824271663) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_13250107ae55d5c6
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt32 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) - (35383554230349375962978366750115133336707251812250608877424921643041856008783357960614675659104971588486185546293183731357847200283612451353585451824271663 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (59454806586506555667519830788321026748483123080532473658693610094290980099489777897964806468531570621958982653499303802774196776868384725380328459846782480173451523795969 : Int) * 100000000000000000000 * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G035082E0AtanShifted.hi) = N3.frac (59454806586506555667519830788321026748483123080532473658693610094290980099489777897964806468531570621958982653499303802774196776868384725380328459846782480173451523795969) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt42 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) - (35383554229967192242336829697657898438863529844236862711973791929107324143081197596811195643214764500404486918722349466231379068002445273449303230926859985 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (59454806586543003547572263994068613878595673035460812595149069619810499990507380450937656044644212699874376175715957770094029786359413249950376521611591868925977271849983 : Int) * 200000000000000000000 * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G035082E0AtanShifted.lo) = N3.frac (59454806586543003547572263994068613878595673035460812595149069619810499990507380450937656044644212699874376175715957770094029786359413249950376521611591868925977271849983) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G035082E0AtanPositive.lo = N3.frac (59454806586506555667519830788321026748483123080532473658693610094290980099489777897964806468531570621958982653499303802774196776868384725380328459846782480173451523795969) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_07752bbdd444a97a
  have hBridge46 : q11EdgeS002G035082E0AtanPositive.hi = N3.frac (59454806586543003547572263994068613878595673035460812595149069619810499990507380450937656044644212699874376175715957770094029786359413249950376521611591868925977271849983) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_cae6c92b2cf52fdd
  have hInt47 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (59454806586506555667519830788321026748483123080532473658693610094290980099489777897964806468531570621958982653499303802774196776868384725380328459846782480173451523795969 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (59454806586506555667519830788321026748483123080532473658693610094290980099489777897964806468531570621958982653499303802774196776868384725380328459846782480173451523795969 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G035082E0AtanShifted.hi) = q11EdgeS002G035082E0AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (59454806586543003547572263994068613878595673035460812595149069619810499990507380450937656044644212699874376175715957770094029786359413249950376521611591868925977271849983 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (59454806586543003547572263994068613878595673035460812595149069619810499990507380450937656044644212699874376175715957770094029786359413249950376521611591868925977271849983 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G035082E0AtanShifted.lo) = q11EdgeS002G035082E0AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G035082E0AtanValue_exact : atanI q11EdgeS002G035082E0AtanArgument = q11EdgeS002G035082E0AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G035082E0AtanArgument q11EdgeS002G035082E0AtanMagnitude q11EdgeS002G035082E0AtanPositive q11EdgeS002G035082E0AtanValue
    q11EdgeS002G035082E0AtanMagnitude_exact q11EdgeS002G035082E0AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G035082E0AtanArgument = N3.frac (12026075385784877162801) (1016987362650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1016987362650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1016987362649999999999 rfl
  have hInt7 : (0 : Int) * 1016987362650000000000 ≤ (12026075385784877162801 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12026075385784877162801 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G035082E0AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G035082E0AtanPositive.lo = N3.frac (59454806586506555667519830788321026748483123080532473658693610094290980099489777897964806468531570621958982653499303802774196776868384725380328459846782480173451523795969) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_07752bbdd444a97a
  have hBridge10 : q11EdgeS002G035082E0AtanPositive.hi = N3.frac (59454806586543003547572263994068613878595673035460812595149069619810499990507380450937656044644212699874376175715957770094029786359413249950376521611591868925977271849983) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_cae6c92b2cf52fdd
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1634349111844 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) ≤ (59454806586506555667519830788321026748483123080532473658693610094290980099489777897964806468531570621958982653499303802774196776868384725380328459846782480173451523795969 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 15044406719963630204204197492427402726640708367464557699695753282280284766020232691774948603774765385498824850588096380057083379758646512704146878346931749133473697234944 rfl
  have hInt13 : (59454806586506555667519830788321026748483123080532473658693610094290980099489777897964806468531570621958982653499303802774196776868384725380328459846782480173451523795969 : Int) * 1099511627776 < ((1634349111844 : Int)+1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 24953933105525115058041931493466478515654929914873184662032453010007678249129660245702509433557144542577805652484262397777712443024938429268287888705868250866526302765055 rfl
  have hBridge14 : (rdn q11EdgeS002G035082E0AtanPositive.lo) = N3.frac (1634349111844) 1099511627776 := root129_rdn_cert (1634349111844 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1634349111846 : Int)-1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) < (59454806586543003547572263994068613878595673035460812595149069619810499990507380450937656044644212699874376175715957770094029786359413249950376521611591868925977271849983 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 15120934819910119223001512920971628513718447539109745964019474424766625839061445119100187987268207877461417691473637876199917875436216496311070412951303023354471207927807 rfl
  have hInt17 : (59454806586543003547572263994068613878595673035460812595149069619810499990507380450937656044644212699874376175715957770094029786359413249950376521611591868925977271849983 : Int) * 1099511627776 ≤ (1634349111846 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 24877405005578626039244616064922252728577190743227996397708731867521337176088447818377270050063702050615212811598720901634877947347368445661364354101496976645528792072192 rfl
  have hBridge18 : (rup q11EdgeS002G035082E0AtanPositive.hi) = N3.frac (1634349111846) 1099511627776 := root129_rup_cert (1634349111846 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G035082E0AtanValue.lo = N3.frac (408587277961) (274877906944) := rfl
  have hBridge20 : q11EdgeS002G035082E0AtanValue.hi = N3.frac (817174555923) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1634349111844 : Int) * 274877906944 = (408587277961 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G035082E0AtanPositive.lo) = q11EdgeS002G035082E0AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1634349111846 : Int) * 549755813888 = (817174555923 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G035082E0AtanPositive.hi) = q11EdgeS002G035082E0AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G035082E0 : EV := ⟨⟨((-156673747 : Rat) / 68719476736), ((-2506779589 : Rat) / 1099511627776)⟩, ⟨((1920504267693 : Rat) / 2199023255552), ((480126066999 : Rat) / 549755813888)⟩, ⟨((408587277961 : Rat) / 274877906944), ((817174555923 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS002G035082E0AtU_exact : edge q11EdgeS002G035082E0U q11EdgeS002G035082Y = q11EdgeS002G035082E0 := by
  refine q11Edge082_exact q11EdgeS002G035082E0U q11EdgeS002G035082Y q11EdgeS002G035082E0LogArgument q11EdgeS002G035082E0AtanArgument q11EdgeS002G035082E0LogValue q11EdgeS002G035082E0AtanValue q11EdgeS002G035082E0
    q11EdgeS002G035082E0LogArgument_exact q11EdgeS002G035082E0AtanArgument_exact q11EdgeS002G035082E0LogValue_exact q11EdgeS002G035082E0AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G035082E0U = N3.frac (12026075385784877162801) (5039444834987502245000) := rfl
  have hBridge5 : q11EdgeS002G035082Y = N3.frac (203397472530000000) (1007888966997500449) := rfl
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
  have hInt17 : 0 < (5039444834987502245000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5039444834987502244999 rfl
  have hInt18 : (0 : Int) * 5039444834987502245000 ≤ (12026075385784877162801 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12026075385784877162801 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G035082E0U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1007888966997500449 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1007888966997500448 rfl
  have hInt22 : (0 : Int) * 1007888966997500449 ≤ (203397472530000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 203397472530000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G035082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G035082E0LogValue.lo = N3.frac (1920504267693) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G035082E0LogValue.hi = N3.frac (480126066999) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1920504267693 : Int) * (2199023255552 : Int) = (1920504267693 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G035082E0LogValue.lo) = N3.frac (1920504267693) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (480126066999 : Int) * (549755813888 : Int) = (480126066999 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G035082E0LogValue.hi) = N3.frac (480126066999) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G035082E0AtanValue.lo = N3.frac (408587277961) (274877906944) := rfl
  have hBridge37 : q11EdgeS002G035082E0AtanValue.hi = N3.frac (817174555923) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1920504267693 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-278518987859 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G035082E0LogValue.lo) - (1 : Rat)) = N3.frac (-278518987859) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5039444834987502245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11081856387208928620032808714240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (12026075385784877162801 : Int) * (-278518987859 : Int) * (11081856387208928620032808714240000 : Int) = (-3349490344364836943691978085433059 : Int) * 5039444834987502245000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G035082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G035082E0LogValue.lo) - (1 : Rat))) = N3.frac (-3349490344364836943691978085433059) (11081856387208928620032808714240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1007888966997500449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2164425075626743871100157952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (203397472530000000 : Int) * (408587277961 : Int) * (2164425075626743871100157952 : Int) = (649262653477968530557265625 : Int) * 1007888966997500449 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS002G035082Y * q11EdgeS002G035082E0AtanValue.lo) = N3.frac (649262653477968530557265625) (2164425075626743871100157952) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11081856387208928620032808714240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2164425075626743871100157952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11081856387208928620032808714240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-3349490344364836943691978085433059 : Int) * 2164425075626743871100157952 + (649262653477968530557265625 : Int) * 11081856387208928620032808714240000) * (11081856387208928620032808714240000 : Int) = (-25265558557638067238778085433059 : Int) * 11081856387208928620032808714240000 * 2164425075626743871100157952 := rfl
  have hBridge57 : ((q11EdgeS002G035082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G035082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS002G035082Y * q11EdgeS002G035082E0AtanValue.lo)) = N3.frac (-25265558557638067238778085433059) (11081856387208928620032808714240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((480126066999 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-69629746889 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G035082E0LogValue.hi) - (1 : Rat)) = N3.frac (-69629746889) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5039444834987502245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2770464096802232155008202178560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (12026075385784877162801 : Int) * (-69629746889 : Int) * (2770464096802232155008202178560000 : Int) = (-837372585180234025449790076276089 : Int) * 5039444834987502245000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS002G035082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G035082E0LogValue.hi) - (1 : Rat))) = N3.frac (-837372585180234025449790076276089) (2770464096802232155008202178560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1007888966997500449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4328850151253487742200315904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (203397472530000000 : Int) * (817174555923 : Int) * (4328850151253487742200315904 : Int) = (1298525306957526103868671875 : Int) * 1007888966997500449 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS002G035082Y * q11EdgeS002G035082E0AtanValue.hi) = N3.frac (1298525306957526103868671875) (4328850151253487742200315904) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2770464096802232155008202178560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4328850151253487742200315904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2770464096802232155008202178560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-837372585180234025449790076276089 : Int) * 4328850151253487742200315904 + (1298525306957526103868671875 : Int) * 2770464096802232155008202178560000) * (2770464096802232155008202178560000 : Int) = (-6316388727417318973840076276089 : Int) * 2770464096802232155008202178560000 * 4328850151253487742200315904 := rfl
  have hBridge77 : ((q11EdgeS002G035082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G035082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS002G035082Y * q11EdgeS002G035082E0AtanValue.hi)) = N3.frac (-6316388727417318973840076276089) (2770464096802232155008202178560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11081856387208928620032808714240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-2506779952 : Int) * 11081856387208928620032808714240000 ≤ (-25265558557638067238778085433059 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6020013472525840083368233943433216 rfl
  have hInt80 : (-25265558557638067238778085433059 : Int) * 1099511627776 < ((-2506779952 : Int)+1) * 11081856387208928620032808714240000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5061842914683088536664574770806783 rfl
  have hBridge81 : (rdn ((q11EdgeS002G035082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G035082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS002G035082Y * q11EdgeS002G035082E0AtanValue.lo))) = N3.frac (-2506779952) 1099511627776 := root129_rdn_cert (-2506779952 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2770464096802232155008202178560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-2506779589 : Int)-1) * 2770464096802232155008202178560000 < (-6316388727417318973840076276089 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1343026287235565275981126813351935 rfl
  have hInt84 : (-6316388727417318973840076276089 : Int) * 1099511627776 ≤ (-2506779589 : Int) * 2770464096802232155008202178560000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1427437809566666879027075365208064 rfl
  have hBridge85 : (rup ((q11EdgeS002G035082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G035082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS002G035082Y * q11EdgeS002G035082E0AtanValue.hi))) = N3.frac (-2506779589) 1099511627776 := root129_rup_cert (-2506779589 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G035082E0.g.lo = N3.frac (-156673747) (68719476736) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-2506779952 : Int) * 68719476736 = (-156673747 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G035082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G035082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS002G035082Y * q11EdgeS002G035082E0AtanValue.lo))) = q11EdgeS002G035082E0.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G035082E0.g.hi = N3.frac (-2506779589) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-2506779589 : Int) * 1099511627776 = (-2506779589 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G035082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G035082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS002G035082Y * q11EdgeS002G035082E0AtanValue.hi))) = q11EdgeS002G035082E0.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G035082E0.l.lo = N3.frac (1920504267693) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1920504267693 : Int) * 2199023255552 = (1920504267693 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G035082E0LogValue.lo) = q11EdgeS002G035082E0.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G035082E0.l.hi = N3.frac (480126066999) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (480126066999 : Int) * 549755813888 = (480126066999 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G035082E0LogValue.hi) = q11EdgeS002G035082E0.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G035082E0.a.lo = N3.frac (408587277961) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (408587277961 : Int) * 274877906944 = (408587277961 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS002G035082E0AtanValue.lo = q11EdgeS002G035082E0.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G035082E0.a.hi = N3.frac (817174555923) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (817174555923 : Int) * 549755813888 = (817174555923 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS002G035082E0AtanValue.hi = q11EdgeS002G035082E0.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G035082E0_exact : edge (q11EdgeS002G035082X) q11EdgeS002G035082Y = q11EdgeS002G035082E0 := by
  rw [q11EdgeS002G035082E0U_exact]
  exact q11EdgeS002G035082E0AtU_exact

end Li2Lean.P0.Q11Data
end
