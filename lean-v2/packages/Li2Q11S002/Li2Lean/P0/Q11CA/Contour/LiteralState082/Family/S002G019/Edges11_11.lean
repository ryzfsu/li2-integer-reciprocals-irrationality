/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G019.Coordinates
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
def q11EdgeS002G019082F02U : Rat := ((6150173367408819543221 : Rat) / 1257308437913362645000)
def q11EdgeS002G019082F02LogArgument : Rat := ((37872540173261570130726557609133427087054841 : Rat) / 1580824508048140089032503051281396025000000)
def q11EdgeS002G019082F02AtanArgument : Rat := ((6150173367408819543221 : Rat) / 218878331675000000000)
theorem q11EdgeS002G019082F02U_exact : q11EdgeS002G019082X + frequencyEdge 2 = q11EdgeS002G019082F02U := by
  have hBridge1 : q11EdgeS002G019082X = N3.frac (3006902272625412930721) (1257308437913362645000) := rfl
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1257308437913362645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1257308437913362645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3006902272625412930721 : Int) * 2 + (5 : Int) * 1257308437913362645000) * (1257308437913362645000 : Int) = (6150173367408819543221 : Int) * 1257308437913362645000 * 2 := rfl
  have hBridge7 : (q11EdgeS002G019082X + frequencyEdge 2) = N3.frac (6150173367408819543221) (1257308437913362645000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G019082F02U = N3.frac (6150173367408819543221) (1257308437913362645000) := rfl
  have hInt9 : (1257308437913362645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1257308437913362645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (6150173367408819543221 : Int) * 1257308437913362645000 = (6150173367408819543221 : Int) * 1257308437913362645000 := rfl
  have hBridge12 : (q11EdgeS002G019082X + frequencyEdge 2) = q11EdgeS002G019082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G019082F02LogArgument_exact : q11EdgeS002G019082F02U ^ 2 + q11EdgeS002G019082Y ^ 2 = q11EdgeS002G019082F02LogArgument := by
  have hBridge1 : q11EdgeS002G019082F02U = N3.frac (6150173367408819543221) (1257308437913362645000) := rfl
  have hInt2 : (1257308437913362645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1257308437913362645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1580824508048140089032503051281396025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6150173367408819543221 : Int) * (6150173367408819543221 : Int) * (1580824508048140089032503051281396025000000 : Int) = (37824632449184738822420932609133427087054841 : Int) * 1257308437913362645000 * 1257308437913362645000 := rfl
  have hBridge6 : (q11EdgeS002G019082F02U * q11EdgeS002G019082F02U) = N3.frac (37824632449184738822420932609133427087054841) (1580824508048140089032503051281396025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082F02U ^ 2) = (q11EdgeS002G019082F02U * q11EdgeS002G019082F02U) := pow_two q11EdgeS002G019082F02U
  have hBridge8 : (q11EdgeS002G019082F02U ^ 2) = N3.frac (37824632449184738822420932609133427087054841) (1580824508048140089032503051281396025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G019082Y = N3.frac (43775666335000000) (251461687582672529) := rfl
  have hInt10 : (251461687582672529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (251461687582672529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (63232980321925603561300122051255841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (43775666335000000 : Int) * (43775666335000000 : Int) * (63232980321925603561300122051255841 : Int) = (1916308963073252332225000000000000 : Int) * 251461687582672529 * 251461687582672529 := rfl
  have hBridge14 : (q11EdgeS002G019082Y * q11EdgeS002G019082Y) = N3.frac (1916308963073252332225000000000000) (63232980321925603561300122051255841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G019082Y ^ 2) = (q11EdgeS002G019082Y * q11EdgeS002G019082Y) := pow_two q11EdgeS002G019082Y
  have hBridge16 : (q11EdgeS002G019082Y ^ 2) = N3.frac (1916308963073252332225000000000000) (63232980321925603561300122051255841) := hBridge15.trans hBridge14
  have hInt17 : (1580824508048140089032503051281396025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (63232980321925603561300122051255841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1580824508048140089032503051281396025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((37824632449184738822420932609133427087054841 : Int) * 63232980321925603561300122051255841 + (1916308963073252332225000000000000 : Int) * 1580824508048140089032503051281396025000000) * (1580824508048140089032503051281396025000000 : Int) = (37872540173261570130726557609133427087054841 : Int) * 1580824508048140089032503051281396025000000 * 63232980321925603561300122051255841 := rfl
  have hBridge21 : ((q11EdgeS002G019082F02U ^ 2) + (q11EdgeS002G019082Y ^ 2)) = N3.frac (37872540173261570130726557609133427087054841) (1580824508048140089032503051281396025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G019082F02LogArgument = N3.frac (37872540173261570130726557609133427087054841) (1580824508048140089032503051281396025000000) := rfl
  have hInt23 : (1580824508048140089032503051281396025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1580824508048140089032503051281396025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (37872540173261570130726557609133427087054841 : Int) * 1580824508048140089032503051281396025000000 = (37872540173261570130726557609133427087054841 : Int) * 1580824508048140089032503051281396025000000 := rfl
  have hBridge26 : ((q11EdgeS002G019082F02U ^ 2) + (q11EdgeS002G019082Y ^ 2)) = q11EdgeS002G019082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G019082F02AtanArgument_exact : q11EdgeS002G019082F02U / q11EdgeS002G019082Y = q11EdgeS002G019082F02AtanArgument := by
  have hBridge1 : q11EdgeS002G019082F02U = N3.frac (6150173367408819543221) (1257308437913362645000) := rfl
  have hBridge2 : q11EdgeS002G019082Y = N3.frac (43775666335000000) (251461687582672529) := rfl
  have hInt3 : (1257308437913362645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (251461687582672529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (218878331675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (43775666335000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (6150173367408819543221 : Int) * 251461687582672529 * (218878331675000000000 : Int) = (6150173367408819543221 : Int) * 1257308437913362645000 * (43775666335000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G019082F02U / q11EdgeS002G019082Y) = N3.frac (6150173367408819543221) (218878331675000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G019082F02AtanArgument = N3.frac (6150173367408819543221) (218878331675000000000) := rfl
  have hInt10 : (218878331675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (218878331675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6150173367408819543221 : Int) * 218878331675000000000 = (6150173367408819543221 : Int) * 218878331675000000000 := rfl
  have hBridge13 : (q11EdgeS002G019082F02U / q11EdgeS002G019082Y) = q11EdgeS002G019082F02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G019082F02LogK : Int := 5
def q11EdgeS002G019082F02LogDown : Rat := ((823172063097 : Rat) / 1099511627776)
def q11EdgeS002G019082F02LogUp : Rat := ((411586031549 : Rat) / 549755813888)
def q11EdgeS002G019082F02LogY : Rat := ((-276339564679 : Rat) / 1922683690873)
theorem q11EdgeS002G019082F02LogK_exact : logRed q11EdgeS002G019082F02LogArgument = q11EdgeS002G019082F02LogK := by
  have hBridge1 : q11EdgeS002G019082F02LogArgument = N3.frac (37872540173261570130726557609133427087054841) (1580824508048140089032503051281396025000000) := rfl
  have hInt2 : (1580824508048140089032503051281396025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (167965284817610420755015068572206179426761 : Int) * 37872540173261570130726557609133427087054841 + (-4024021619466539533422498462938825877695406 : Int) * 1580824508048140089032503051281396025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G019082F02LogArgument.num = (37872540173261570130726557609133427087054841 : Int) ∧ q11EdgeS002G019082F02LogArgument.den = (1580824508048140089032503051281396025000000 : Nat) := N3.canonical hInt2 (167965284817610420755015068572206179426761) (-4024021619466539533422498462938825877695406) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 37872540173261570130726557609133427087054841 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (37872540173261570130726557609133427087054841 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 37872540173261570130726557609133427087054841 = 144 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1580824508048140089032503051281396025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1580824508048140089032503051281396025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1580824508048140089032503051281396025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (1580824508048140089032503051281396025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25293192128770241424520048820502336400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (37872540173261570130726557609133427087054841 : Int) * 1 * (25293192128770241424520048820502336400000000 : Int) = (37872540173261570130726557609133427087054841 : Int) * 1580824508048140089032503051281396025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS002G019082F02LogArgument / pow2z (4 : Int)) = N3.frac (37872540173261570130726557609133427087054841) (25293192128770241424520048820502336400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (25293192128770241424520048820502336400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25293192128770241424520048820502336399999999 rfl
  have hInt41 : (4 : Int) * 25293192128770241424520048820502336400000000 < (37872540173261570130726557609133427087054841 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12444852004703744694099477545390935661164522 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G019082F02LogArgument / pow2z (4 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (144 : Int) - 140 = 4 := rfl
  have he : (Nat.log2 q11EdgeS002G019082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G019082F02LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 37872540173261570130726557609133427087054841 : Int) - (Nat.log2 1580824508048140089032503051281396025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS002G019082F02LogArgument (4) he hBridge42
theorem q11EdgeS002G019082F02LogDown_exact : rdn (q11EdgeS002G019082F02LogArgument / pow2z q11EdgeS002G019082F02LogK) = q11EdgeS002G019082F02LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G019082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS002G019082F02LogK]
  have hBridge8 : pow2z q11EdgeS002G019082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G019082F02LogArgument = N3.frac (37872540173261570130726557609133427087054841) (1580824508048140089032503051281396025000000) := rfl
  have hInt10 : (1580824508048140089032503051281396025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50586384257540482849040097641004672800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (37872540173261570130726557609133427087054841 : Int) * 1 * (50586384257540482849040097641004672800000000 : Int) = (37872540173261570130726557609133427087054841 : Int) * 1580824508048140089032503051281396025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS002G019082F02LogArgument / pow2z q11EdgeS002G019082F02LogK) = N3.frac (37872540173261570130726557609133427087054841) (50586384257540482849040097641004672800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50586384257540482849040097641004672800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (823172063097 : Int) * 50586384257540482849040097641004672800000000 ≤ (37872540173261570130726557609133427087054841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17580199618856889147193808667638624090863616 rfl
  have hInt18 : (37872540173261570130726557609133427087054841 : Int) * 1099511627776 < ((823172063097 : Int)+1) * 50586384257540482849040097641004672800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33006184638683593701846288973366048709136383 rfl
  have hBridge19 : (rdn (q11EdgeS002G019082F02LogArgument / pow2z q11EdgeS002G019082F02LogK)) = N3.frac (823172063097) 1099511627776 := root129_rdn_cert (823172063097 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G019082F02LogDown = N3.frac (823172063097) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (823172063097 : Int) * 1099511627776 = (823172063097 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G019082F02LogArgument / pow2z q11EdgeS002G019082F02LogK)) = q11EdgeS002G019082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G019082F02LogUp_exact : rup (q11EdgeS002G019082F02LogArgument / pow2z q11EdgeS002G019082F02LogK) = q11EdgeS002G019082F02LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G019082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS002G019082F02LogK]
  have hBridge8 : pow2z q11EdgeS002G019082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G019082F02LogArgument = N3.frac (37872540173261570130726557609133427087054841) (1580824508048140089032503051281396025000000) := rfl
  have hInt10 : (1580824508048140089032503051281396025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50586384257540482849040097641004672800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (37872540173261570130726557609133427087054841 : Int) * 1 * (50586384257540482849040097641004672800000000 : Int) = (37872540173261570130726557609133427087054841 : Int) * 1580824508048140089032503051281396025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS002G019082F02LogArgument / pow2z q11EdgeS002G019082F02LogK) = N3.frac (37872540173261570130726557609133427087054841) (50586384257540482849040097641004672800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50586384257540482849040097641004672800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((823172063098 : Int)-1) * 50586384257540482849040097641004672800000000 < (37872540173261570130726557609133427087054841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17580199618856889147193808667638624090863615 rfl
  have hInt18 : (37872540173261570130726557609133427087054841 : Int) * 1099511627776 ≤ (823172063098 : Int) * 50586384257540482849040097641004672800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 33006184638683593701846288973366048709136384 rfl
  have hBridge19 : (rup (q11EdgeS002G019082F02LogArgument / pow2z q11EdgeS002G019082F02LogK)) = N3.frac (823172063098) 1099511627776 := root129_rup_cert (823172063098 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G019082F02LogUp = N3.frac (411586031549) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (823172063098 : Int) * 549755813888 = (411586031549 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G019082F02LogArgument / pow2z q11EdgeS002G019082F02LogK)) = q11EdgeS002G019082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G019082F02LogY_exact : logCoordinate q11EdgeS002G019082F02LogDown = q11EdgeS002G019082F02LogY := by
  have hBridge1 : q11EdgeS002G019082F02LogDown = N3.frac (823172063097) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((823172063097 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-276339564679 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G019082F02LogDown - (1 : Rat)) = N3.frac (-276339564679) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((823172063097 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1922683690873 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G019082F02LogDown + (1 : Rat)) = N3.frac (1922683690873) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1922683690873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1922683690873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-276339564679 : Int) * 1099511627776 * (1922683690873 : Int) = (-276339564679 : Int) * 1099511627776 * (1922683690873 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G019082F02LogDown - (1 : Rat)) / (q11EdgeS002G019082F02LogDown + (1 : Rat))) = N3.frac (-276339564679) (1922683690873) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G019082F02LogDown = ((q11EdgeS002G019082F02LogDown - (1 : Rat)) / (q11EdgeS002G019082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G019082F02LogDown = N3.frac (-276339564679) (1922683690873) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G019082F02LogY = N3.frac (-276339564679) (1922683690873) := rfl
  have hInt23 : (1922683690873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1922683690873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-276339564679 : Int) * 1922683690873 = (-276339564679 : Int) * 1922683690873 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G019082F02LogDown = q11EdgeS002G019082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G019082F02LogH0 : Rat := ((2408791471652912835237884428562460091723849010199865121788659026228167284510661027867823535685319263961568938893598471108897452 : Rat) / 2392112845470316182950230121400845225265296650092914942351805444596795150585854624666863515275191635796170787280784801738113785)
def q11EdgeS002G019082F02LogH1 : Rat := ((218410813654135329525500087498418455955320832255731705113068219414034279665877624228762707461807025187 : Rat) / 647091922036672100414738831142004504764743191422221173326198439615738204886932872133845640057506862665)
def q11EdgeS002G019082F02LogH2 : Rat := ((35534049041194619860822405615311437328499628096662423457602810725016225459552 : Rat) / 175045235160211648392979296029496097589695006313014224938713442541713307167385)
def q11EdgeS002G019082F02LogH3 : Rat := ((1375006726976783047663215597483029424359091958985615 : Rat) / 9470318917242584239701584427799805033211906000120213)
def q11EdgeS002G019082F02LogH4 : Rat := ((41351110321702053077880788 : Rat) / 365974544939753160526710771)
def q11EdgeS002G019082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G019082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G019082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G019082F02LogP1 : Rat := ((76363555006979224373041 : Rat) / 3696712575149021823502129)
def q11EdgeS002G019082F02LogP2 : Rat := ((5831392533303941768584823414359249539527587681 : Rat) / 13665683863264912322801709131024249687174467532641)
def q11EdgeS002G019082F02LogP3 : Rat := ((445305864484243485859328606669855728874348746219614651080250380107921 : Rat) / 50518105385342467068680893515006088770474749296685202002514702032240492689)
def q11EdgeS002G019082F02LogP4 : Rat := ((34005138877472963608677087069926655837968038511349584195574283797224309651641006879142957761 : Rat) / 186750915450699018878712505380087880162985048029501060123000992674094720025088851986679838400434881)
def q11EdgeS002G019082F02LogP5 : Rat := ((2596753293189874411606514594664330580921774429420158363008637922055080390581744306375329859197692832438925570121201 : Rat) / 690364457567190817590254003290287222298786912003727256089987141297776378235455880134736945245365551456326345535580029361649)
def q11EdgeS002G019082F02LogP6 : Rat := ((198297312944059423948411968903266320449939251181099615720355217692174738323632758801056080153907805438844261480608949008607802531606942241 : Rat) / 2552078971724567573158144106747212226682889237328317103419104388658629056176928437955471073326368505382502049203706020341930819931476724829462450721)
theorem q11EdgeS002G019082F02LogH6_exact : hsum (q11EdgeS002G019082F02LogY ^ 2) 6 0 = q11EdgeS002G019082F02LogH6 := by
  have hBridge1 : q11EdgeS002G019082F02LogY = N3.frac (-276339564679) (1922683690873) := rfl
  have hInt2 : (1922683690873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1922683690873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3696712575149021823502129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-276339564679 : Int) * (-276339564679 : Int) * (3696712575149021823502129 : Int) = (76363555006979224373041 : Int) * 1922683690873 * 1922683690873 := rfl
  have hBridge6 : (q11EdgeS002G019082F02LogY * q11EdgeS002G019082F02LogY) = N3.frac (76363555006979224373041) (3696712575149021823502129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082F02LogY ^ 2) = (q11EdgeS002G019082F02LogY * q11EdgeS002G019082F02LogY) := pow_two q11EdgeS002G019082F02LogY
  have hBridge8 : (q11EdgeS002G019082F02LogY ^ 2) = N3.frac (76363555006979224373041) (3696712575149021823502129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G019082F02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G019082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G019082F02LogH5_exact : hsum (q11EdgeS002G019082F02LogY ^ 2) 5 1 = q11EdgeS002G019082F02LogH5 := by
  have hBridge1 : q11EdgeS002G019082F02LogY = N3.frac (-276339564679) (1922683690873) := rfl
  have hInt2 : (1922683690873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1922683690873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3696712575149021823502129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-276339564679 : Int) * (-276339564679 : Int) * (3696712575149021823502129 : Int) = (76363555006979224373041 : Int) * 1922683690873 * 1922683690873 := rfl
  have hBridge6 : (q11EdgeS002G019082F02LogY * q11EdgeS002G019082F02LogY) = N3.frac (76363555006979224373041) (3696712575149021823502129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082F02LogY ^ 2) = (q11EdgeS002G019082F02LogY * q11EdgeS002G019082F02LogY) := pow_two q11EdgeS002G019082F02LogY
  have hBridge8 : (q11EdgeS002G019082F02LogY ^ 2) = N3.frac (76363555006979224373041) (3696712575149021823502129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G019082F02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G019082F02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3696712575149021823502129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (76363555006979224373041 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3696712575149021823502129 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G019082F02LogY ^ 2) * q11EdgeS002G019082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G019082F02LogY ^ 2) * q11EdgeS002G019082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G019082F02LogY ^ 2) * q11EdgeS002G019082F02LogH6)) = q11EdgeS002G019082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G019082F02LogY ^ 2) 5 0 q11EdgeS002G019082F02LogH6 q11EdgeS002G019082F02LogH5 q11EdgeS002G019082F02LogH6_exact hBridge32
theorem q11EdgeS002G019082F02LogH4_exact : hsum (q11EdgeS002G019082F02LogY ^ 2) 4 2 = q11EdgeS002G019082F02LogH4 := by
  have hBridge1 : q11EdgeS002G019082F02LogY = N3.frac (-276339564679) (1922683690873) := rfl
  have hInt2 : (1922683690873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1922683690873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3696712575149021823502129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-276339564679 : Int) * (-276339564679 : Int) * (3696712575149021823502129 : Int) = (76363555006979224373041 : Int) * 1922683690873 * 1922683690873 := rfl
  have hBridge6 : (q11EdgeS002G019082F02LogY * q11EdgeS002G019082F02LogY) = N3.frac (76363555006979224373041) (3696712575149021823502129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082F02LogY ^ 2) = (q11EdgeS002G019082F02LogY * q11EdgeS002G019082F02LogY) := pow_two q11EdgeS002G019082F02LogY
  have hBridge8 : (q11EdgeS002G019082F02LogY ^ 2) = N3.frac (76363555006979224373041) (3696712575149021823502129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G019082F02LogH4 = N3.frac (41351110321702053077880788) (365974544939753160526710771) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G019082F02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3696712575149021823502129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (40663838326639240058523419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (76363555006979224373041 : Int) * (1 : Int) * (40663838326639240058523419 : Int) = (76363555006979224373041 : Int) * 3696712575149021823502129 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G019082F02LogY ^ 2) * q11EdgeS002G019082F02LogH5) = N3.frac (76363555006979224373041) (40663838326639240058523419) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40663838326639240058523419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (365974544939753160526710771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 40663838326639240058523419 + (76363555006979224373041 : Int) * 9) * (365974544939753160526710771 : Int) = (41351110321702053077880788 : Int) * 9 * 40663838326639240058523419 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G019082F02LogY ^ 2) * q11EdgeS002G019082F02LogH5)) = N3.frac (41351110321702053077880788) (365974544939753160526710771) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (365974544939753160526710771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (365974544939753160526710771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (41351110321702053077880788 : Int) * 365974544939753160526710771 = (41351110321702053077880788 : Int) * 365974544939753160526710771 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G019082F02LogY ^ 2) * q11EdgeS002G019082F02LogH5)) = q11EdgeS002G019082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G019082F02LogY ^ 2) 4 1 q11EdgeS002G019082F02LogH5 q11EdgeS002G019082F02LogH4 q11EdgeS002G019082F02LogH5_exact hBridge32
theorem q11EdgeS002G019082F02LogH3_exact : hsum (q11EdgeS002G019082F02LogY ^ 2) 3 3 = q11EdgeS002G019082F02LogH3 := by
  have hBridge1 : q11EdgeS002G019082F02LogY = N3.frac (-276339564679) (1922683690873) := rfl
  have hInt2 : (1922683690873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1922683690873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3696712575149021823502129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-276339564679 : Int) * (-276339564679 : Int) * (3696712575149021823502129 : Int) = (76363555006979224373041 : Int) * 1922683690873 * 1922683690873 := rfl
  have hBridge6 : (q11EdgeS002G019082F02LogY * q11EdgeS002G019082F02LogY) = N3.frac (76363555006979224373041) (3696712575149021823502129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082F02LogY ^ 2) = (q11EdgeS002G019082F02LogY * q11EdgeS002G019082F02LogY) := pow_two q11EdgeS002G019082F02LogY
  have hBridge8 : (q11EdgeS002G019082F02LogY ^ 2) = N3.frac (76363555006979224373041) (3696712575149021823502129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G019082F02LogH3 = N3.frac (1375006726976783047663215597483029424359091958985615) (9470318917242584239701584427799805033211906000120213) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G019082F02LogH4 = N3.frac (41351110321702053077880788) (365974544939753160526710771) := rfl
  have hInt19 : (3696712575149021823502129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (365974544939753160526710771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1352902702463226319957369203971400719030272285731459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (76363555006979224373041 : Int) * (41351110321702053077880788 : Int) * (1352902702463226319957369203971400719030272285731459 : Int) = (3157717787650961100835199073089815046974239036308 : Int) * 3696712575149021823502129 * 365974544939753160526710771 := rfl
  have hBridge23 : ((q11EdgeS002G019082F02LogY ^ 2) * q11EdgeS002G019082F02LogH4) = N3.frac (3157717787650961100835199073089815046974239036308) (1352902702463226319957369203971400719030272285731459) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1352902702463226319957369203971400719030272285731459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (9470318917242584239701584427799805033211906000120213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1352902702463226319957369203971400719030272285731459 + (3157717787650961100835199073089815046974239036308 : Int) * 7) * (9470318917242584239701584427799805033211906000120213 : Int) = (1375006726976783047663215597483029424359091958985615 : Int) * 7 * 1352902702463226319957369203971400719030272285731459 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G019082F02LogY ^ 2) * q11EdgeS002G019082F02LogH4)) = N3.frac (1375006726976783047663215597483029424359091958985615) (9470318917242584239701584427799805033211906000120213) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9470318917242584239701584427799805033211906000120213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9470318917242584239701584427799805033211906000120213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1375006726976783047663215597483029424359091958985615 : Int) * 9470318917242584239701584427799805033211906000120213 = (1375006726976783047663215597483029424359091958985615 : Int) * 9470318917242584239701584427799805033211906000120213 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G019082F02LogY ^ 2) * q11EdgeS002G019082F02LogH4)) = q11EdgeS002G019082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G019082F02LogY ^ 2) 3 2 q11EdgeS002G019082F02LogH4 q11EdgeS002G019082F02LogH3 q11EdgeS002G019082F02LogH4_exact hBridge32
theorem q11EdgeS002G019082F02LogH2_exact : hsum (q11EdgeS002G019082F02LogY ^ 2) 2 4 = q11EdgeS002G019082F02LogH2 := by
  have hBridge1 : q11EdgeS002G019082F02LogY = N3.frac (-276339564679) (1922683690873) := rfl
  have hInt2 : (1922683690873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1922683690873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3696712575149021823502129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-276339564679 : Int) * (-276339564679 : Int) * (3696712575149021823502129 : Int) = (76363555006979224373041 : Int) * 1922683690873 * 1922683690873 := rfl
  have hBridge6 : (q11EdgeS002G019082F02LogY * q11EdgeS002G019082F02LogY) = N3.frac (76363555006979224373041) (3696712575149021823502129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082F02LogY ^ 2) = (q11EdgeS002G019082F02LogY * q11EdgeS002G019082F02LogY) := pow_two q11EdgeS002G019082F02LogY
  have hBridge8 : (q11EdgeS002G019082F02LogY ^ 2) = N3.frac (76363555006979224373041) (3696712575149021823502129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G019082F02LogH2 = N3.frac (35534049041194619860822405615311437328499628096662423457602810725016225459552) (175045235160211648392979296029496097589695006313014224938713442541713307167385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G019082F02LogH3 = N3.frac (1375006726976783047663215597483029424359091958985615) (9470318917242584239701584427799805033211906000120213) := rfl
  have hInt19 : (3696712575149021823502129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9470318917242584239701584427799805033211906000120213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (35009047032042329678595859205899219517939001262602844987742688508342661433477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (76363555006979224373041 : Int) * (1375006726976783047663215597483029424359091958985615 : Int) * (35009047032042329678595859205899219517939001262602844987742688508342661433477 : Int) = (105000401830458036445309281882443562112125366811915693972024443334712805215 : Int) * 3696712575149021823502129 * 9470318917242584239701584427799805033211906000120213 := rfl
  have hBridge23 : ((q11EdgeS002G019082F02LogY ^ 2) * q11EdgeS002G019082F02LogH3) = N3.frac (105000401830458036445309281882443562112125366811915693972024443334712805215) (35009047032042329678595859205899219517939001262602844987742688508342661433477) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (35009047032042329678595859205899219517939001262602844987742688508342661433477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (175045235160211648392979296029496097589695006313014224938713442541713307167385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 35009047032042329678595859205899219517939001262602844987742688508342661433477 + (105000401830458036445309281882443562112125366811915693972024443334712805215 : Int) * 5) * (175045235160211648392979296029496097589695006313014224938713442541713307167385 : Int) = (35534049041194619860822405615311437328499628096662423457602810725016225459552 : Int) * 5 * 35009047032042329678595859205899219517939001262602844987742688508342661433477 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G019082F02LogY ^ 2) * q11EdgeS002G019082F02LogH3)) = N3.frac (35534049041194619860822405615311437328499628096662423457602810725016225459552) (175045235160211648392979296029496097589695006313014224938713442541713307167385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (175045235160211648392979296029496097589695006313014224938713442541713307167385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (175045235160211648392979296029496097589695006313014224938713442541713307167385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (35534049041194619860822405615311437328499628096662423457602810725016225459552 : Int) * 175045235160211648392979296029496097589695006313014224938713442541713307167385 = (35534049041194619860822405615311437328499628096662423457602810725016225459552 : Int) * 175045235160211648392979296029496097589695006313014224938713442541713307167385 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G019082F02LogY ^ 2) * q11EdgeS002G019082F02LogH3)) = q11EdgeS002G019082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G019082F02LogY ^ 2) 2 3 q11EdgeS002G019082F02LogH3 q11EdgeS002G019082F02LogH2 q11EdgeS002G019082F02LogH3_exact hBridge32
theorem q11EdgeS002G019082F02LogH1_exact : hsum (q11EdgeS002G019082F02LogY ^ 2) 1 5 = q11EdgeS002G019082F02LogH1 := by
  have hBridge1 : q11EdgeS002G019082F02LogY = N3.frac (-276339564679) (1922683690873) := rfl
  have hInt2 : (1922683690873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1922683690873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3696712575149021823502129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-276339564679 : Int) * (-276339564679 : Int) * (3696712575149021823502129 : Int) = (76363555006979224373041 : Int) * 1922683690873 * 1922683690873 := rfl
  have hBridge6 : (q11EdgeS002G019082F02LogY * q11EdgeS002G019082F02LogY) = N3.frac (76363555006979224373041) (3696712575149021823502129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082F02LogY ^ 2) = (q11EdgeS002G019082F02LogY * q11EdgeS002G019082F02LogY) := pow_two q11EdgeS002G019082F02LogY
  have hBridge8 : (q11EdgeS002G019082F02LogY ^ 2) = N3.frac (76363555006979224373041) (3696712575149021823502129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G019082F02LogH1 = N3.frac (218410813654135329525500087498418455955320832255731705113068219414034279665877624228762707461807025187) (647091922036672100414738831142004504764743191422221173326198439615738204886932872133845640057506862665) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G019082F02LogH2 = N3.frac (35534049041194619860822405615311437328499628096662423457602810725016225459552) (175045235160211648392979296029496097589695006313014224938713442541713307167385) := rfl
  have hInt19 : (3696712575149021823502129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (175045235160211648392979296029496097589695006313014224938713442541713307167385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (647091922036672100414738831142004504764743191422221173326198439615738204886932872133845640057506862665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (76363555006979224373041 : Int) * (35534049041194619860822405615311437328499628096662423457602810725016225459552 : Int) * (647091922036672100414738831142004504764743191422221173326198439615738204886932872133845640057506862665 : Int) = (2713506308577962720587143784416954367073101781657980671002072875454878036900000184147494109304737632 : Int) * 3696712575149021823502129 * 175045235160211648392979296029496097589695006313014224938713442541713307167385 := rfl
  have hBridge23 : ((q11EdgeS002G019082F02LogY ^ 2) * q11EdgeS002G019082F02LogH2) = N3.frac (2713506308577962720587143784416954367073101781657980671002072875454878036900000184147494109304737632) (647091922036672100414738831142004504764743191422221173326198439615738204886932872133845640057506862665) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (647091922036672100414738831142004504764743191422221173326198439615738204886932872133845640057506862665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (647091922036672100414738831142004504764743191422221173326198439615738204886932872133845640057506862665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 647091922036672100414738831142004504764743191422221173326198439615738204886932872133845640057506862665 + (2713506308577962720587143784416954367073101781657980671002072875454878036900000184147494109304737632 : Int) * 3) * (647091922036672100414738831142004504764743191422221173326198439615738204886932872133845640057506862665 : Int) = (218410813654135329525500087498418455955320832255731705113068219414034279665877624228762707461807025187 : Int) * 3 * 647091922036672100414738831142004504764743191422221173326198439615738204886932872133845640057506862665 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G019082F02LogY ^ 2) * q11EdgeS002G019082F02LogH2)) = N3.frac (218410813654135329525500087498418455955320832255731705113068219414034279665877624228762707461807025187) (647091922036672100414738831142004504764743191422221173326198439615738204886932872133845640057506862665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (647091922036672100414738831142004504764743191422221173326198439615738204886932872133845640057506862665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (647091922036672100414738831142004504764743191422221173326198439615738204886932872133845640057506862665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (218410813654135329525500087498418455955320832255731705113068219414034279665877624228762707461807025187 : Int) * 647091922036672100414738831142004504764743191422221173326198439615738204886932872133845640057506862665 = (218410813654135329525500087498418455955320832255731705113068219414034279665877624228762707461807025187 : Int) * 647091922036672100414738831142004504764743191422221173326198439615738204886932872133845640057506862665 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G019082F02LogY ^ 2) * q11EdgeS002G019082F02LogH2)) = q11EdgeS002G019082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G019082F02LogY ^ 2) 1 4 q11EdgeS002G019082F02LogH2 q11EdgeS002G019082F02LogH1 q11EdgeS002G019082F02LogH2_exact hBridge32
theorem q11EdgeS002G019082F02LogH0_exact : hsum (q11EdgeS002G019082F02LogY ^ 2) 0 6 = q11EdgeS002G019082F02LogH0 := by
  have hBridge1 : q11EdgeS002G019082F02LogY = N3.frac (-276339564679) (1922683690873) := rfl
  have hInt2 : (1922683690873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1922683690873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3696712575149021823502129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-276339564679 : Int) * (-276339564679 : Int) * (3696712575149021823502129 : Int) = (76363555006979224373041 : Int) * 1922683690873 * 1922683690873 := rfl
  have hBridge6 : (q11EdgeS002G019082F02LogY * q11EdgeS002G019082F02LogY) = N3.frac (76363555006979224373041) (3696712575149021823502129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082F02LogY ^ 2) = (q11EdgeS002G019082F02LogY * q11EdgeS002G019082F02LogY) := pow_two q11EdgeS002G019082F02LogY
  have hBridge8 : (q11EdgeS002G019082F02LogY ^ 2) = N3.frac (76363555006979224373041) (3696712575149021823502129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G019082F02LogH0 = N3.frac (2408791471652912835237884428562460091723849010199865121788659026228167284510661027867823535685319263961568938893598471108897452) (2392112845470316182950230121400845225265296650092914942351805444596795150585854624666863515275191635796170787280784801738113785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G019082F02LogH1 = N3.frac (218410813654135329525500087498418455955320832255731705113068219414034279665877624228762707461807025187) (647091922036672100414738831142004504764743191422221173326198439615738204886932872133845640057506862665) := rfl
  have hInt19 : (3696712575149021823502129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (647091922036672100414738831142004504764743191422221173326198439615738204886932872133845640057506862665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2392112845470316182950230121400845225265296650092914942351805444596795150585854624666863515275191635796170787280784801738113785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (76363555006979224373041 : Int) * (218410813654135329525500087498418455955320832255731705113068219414034279665877624228762707461807025187 : Int) * (2392112845470316182950230121400845225265296650092914942351805444596795150585854624666863515275191635796170787280784801738113785 : Int) = (16678626182596652287654307161614866458552360106950179436853581631372133924806403200960020410127628165398151612813669370783667 : Int) * 3696712575149021823502129 * 647091922036672100414738831142004504764743191422221173326198439615738204886932872133845640057506862665 := rfl
  have hBridge23 : ((q11EdgeS002G019082F02LogY ^ 2) * q11EdgeS002G019082F02LogH1) = N3.frac (16678626182596652287654307161614866458552360106950179436853581631372133924806403200960020410127628165398151612813669370783667) (2392112845470316182950230121400845225265296650092914942351805444596795150585854624666863515275191635796170787280784801738113785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2392112845470316182950230121400845225265296650092914942351805444596795150585854624666863515275191635796170787280784801738113785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2392112845470316182950230121400845225265296650092914942351805444596795150585854624666863515275191635796170787280784801738113785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2392112845470316182950230121400845225265296650092914942351805444596795150585854624666863515275191635796170787280784801738113785 + (16678626182596652287654307161614866458552360106950179436853581631372133924806403200960020410127628165398151612813669370783667 : Int) * 1) * (2392112845470316182950230121400845225265296650092914942351805444596795150585854624666863515275191635796170787280784801738113785 : Int) = (2408791471652912835237884428562460091723849010199865121788659026228167284510661027867823535685319263961568938893598471108897452 : Int) * 1 * 2392112845470316182950230121400845225265296650092914942351805444596795150585854624666863515275191635796170787280784801738113785 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G019082F02LogY ^ 2) * q11EdgeS002G019082F02LogH1)) = N3.frac (2408791471652912835237884428562460091723849010199865121788659026228167284510661027867823535685319263961568938893598471108897452) (2392112845470316182950230121400845225265296650092914942351805444596795150585854624666863515275191635796170787280784801738113785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2392112845470316182950230121400845225265296650092914942351805444596795150585854624666863515275191635796170787280784801738113785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2392112845470316182950230121400845225265296650092914942351805444596795150585854624666863515275191635796170787280784801738113785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2408791471652912835237884428562460091723849010199865121788659026228167284510661027867823535685319263961568938893598471108897452 : Int) * 2392112845470316182950230121400845225265296650092914942351805444596795150585854624666863515275191635796170787280784801738113785 = (2408791471652912835237884428562460091723849010199865121788659026228167284510661027867823535685319263961568938893598471108897452 : Int) * 2392112845470316182950230121400845225265296650092914942351805444596795150585854624666863515275191635796170787280784801738113785 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G019082F02LogY ^ 2) * q11EdgeS002G019082F02LogH1)) = q11EdgeS002G019082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G019082F02LogY ^ 2) 0 5 q11EdgeS002G019082F02LogH1 q11EdgeS002G019082F02LogH0 q11EdgeS002G019082F02LogH1_exact hBridge32
theorem q11EdgeS002G019082F02LogP0_exact : (q11EdgeS002G019082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G019082F02LogP0 := by
  have hBridge1 : q11EdgeS002G019082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G019082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G019082F02LogP1_exact : (q11EdgeS002G019082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G019082F02LogP1 := by
  have hBridge1 : q11EdgeS002G019082F02LogP1 = N3.frac (76363555006979224373041) (3696712575149021823502129) := rfl
  have hBridge2 : q11EdgeS002G019082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G019082F02LogY = N3.frac (-276339564679) (1922683690873) := rfl
  have hInt4 : (1922683690873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1922683690873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3696712575149021823502129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-276339564679 : Int) * (-276339564679 : Int) * (3696712575149021823502129 : Int) = (76363555006979224373041 : Int) * 1922683690873 * 1922683690873 := rfl
  have hBridge8 : (q11EdgeS002G019082F02LogY * q11EdgeS002G019082F02LogY) = N3.frac (76363555006979224373041) (3696712575149021823502129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G019082F02LogY ^ 2) = (q11EdgeS002G019082F02LogY * q11EdgeS002G019082F02LogY) := pow_two q11EdgeS002G019082F02LogY
  have hBridge10 : (q11EdgeS002G019082F02LogY ^ 2) = N3.frac (76363555006979224373041) (3696712575149021823502129) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3696712575149021823502129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3696712575149021823502129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (76363555006979224373041 : Int) * (3696712575149021823502129 : Int) = (76363555006979224373041 : Int) * 1 * 3696712575149021823502129 := rfl
  have hBridge15 : (q11EdgeS002G019082F02LogP0 * (q11EdgeS002G019082F02LogY ^ 2)) = N3.frac (76363555006979224373041) (3696712575149021823502129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3696712575149021823502129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3696712575149021823502129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (76363555006979224373041 : Int) * 3696712575149021823502129 = (76363555006979224373041 : Int) * 3696712575149021823502129 := rfl
  have hBridge19 : (q11EdgeS002G019082F02LogP0 * (q11EdgeS002G019082F02LogY ^ 2)) = q11EdgeS002G019082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G019082F02LogY ^ 2) 0 q11EdgeS002G019082F02LogP0 q11EdgeS002G019082F02LogP1 q11EdgeS002G019082F02LogP0_exact hBridge19
theorem q11EdgeS002G019082F02LogP2_exact : (q11EdgeS002G019082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G019082F02LogP2 := by
  have hBridge1 : q11EdgeS002G019082F02LogP2 = N3.frac (5831392533303941768584823414359249539527587681) (13665683863264912322801709131024249687174467532641) := rfl
  have hBridge2 : q11EdgeS002G019082F02LogP1 = N3.frac (76363555006979224373041) (3696712575149021823502129) := rfl
  have hBridge3 : q11EdgeS002G019082F02LogY = N3.frac (-276339564679) (1922683690873) := rfl
  have hInt4 : (1922683690873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1922683690873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3696712575149021823502129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-276339564679 : Int) * (-276339564679 : Int) * (3696712575149021823502129 : Int) = (76363555006979224373041 : Int) * 1922683690873 * 1922683690873 := rfl
  have hBridge8 : (q11EdgeS002G019082F02LogY * q11EdgeS002G019082F02LogY) = N3.frac (76363555006979224373041) (3696712575149021823502129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G019082F02LogY ^ 2) = (q11EdgeS002G019082F02LogY * q11EdgeS002G019082F02LogY) := pow_two q11EdgeS002G019082F02LogY
  have hBridge10 : (q11EdgeS002G019082F02LogY ^ 2) = N3.frac (76363555006979224373041) (3696712575149021823502129) := hBridge9.trans hBridge8
  have hInt11 : (3696712575149021823502129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3696712575149021823502129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13665683863264912322801709131024249687174467532641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (76363555006979224373041 : Int) * (76363555006979224373041 : Int) * (13665683863264912322801709131024249687174467532641 : Int) = (5831392533303941768584823414359249539527587681 : Int) * 3696712575149021823502129 * 3696712575149021823502129 := rfl
  have hBridge15 : (q11EdgeS002G019082F02LogP1 * (q11EdgeS002G019082F02LogY ^ 2)) = N3.frac (5831392533303941768584823414359249539527587681) (13665683863264912322801709131024249687174467532641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13665683863264912322801709131024249687174467532641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13665683863264912322801709131024249687174467532641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5831392533303941768584823414359249539527587681 : Int) * 13665683863264912322801709131024249687174467532641 = (5831392533303941768584823414359249539527587681 : Int) * 13665683863264912322801709131024249687174467532641 := rfl
  have hBridge19 : (q11EdgeS002G019082F02LogP1 * (q11EdgeS002G019082F02LogY ^ 2)) = q11EdgeS002G019082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G019082F02LogY ^ 2) 1 q11EdgeS002G019082F02LogP1 q11EdgeS002G019082F02LogP2 q11EdgeS002G019082F02LogP1_exact hBridge19
theorem q11EdgeS002G019082F02LogP3_exact : (q11EdgeS002G019082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G019082F02LogP3 := by
  have hBridge1 : q11EdgeS002G019082F02LogP3 = N3.frac (445305864484243485859328606669855728874348746219614651080250380107921) (50518105385342467068680893515006088770474749296685202002514702032240492689) := rfl
  have hBridge2 : q11EdgeS002G019082F02LogP2 = N3.frac (5831392533303941768584823414359249539527587681) (13665683863264912322801709131024249687174467532641) := rfl
  have hBridge3 : q11EdgeS002G019082F02LogY = N3.frac (-276339564679) (1922683690873) := rfl
  have hInt4 : (1922683690873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1922683690873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3696712575149021823502129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-276339564679 : Int) * (-276339564679 : Int) * (3696712575149021823502129 : Int) = (76363555006979224373041 : Int) * 1922683690873 * 1922683690873 := rfl
  have hBridge8 : (q11EdgeS002G019082F02LogY * q11EdgeS002G019082F02LogY) = N3.frac (76363555006979224373041) (3696712575149021823502129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G019082F02LogY ^ 2) = (q11EdgeS002G019082F02LogY * q11EdgeS002G019082F02LogY) := pow_two q11EdgeS002G019082F02LogY
  have hBridge10 : (q11EdgeS002G019082F02LogY ^ 2) = N3.frac (76363555006979224373041) (3696712575149021823502129) := hBridge9.trans hBridge8
  have hInt11 : (13665683863264912322801709131024249687174467532641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3696712575149021823502129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (50518105385342467068680893515006088770474749296685202002514702032240492689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5831392533303941768584823414359249539527587681 : Int) * (76363555006979224373041 : Int) * (50518105385342467068680893515006088770474749296685202002514702032240492689 : Int) = (445305864484243485859328606669855728874348746219614651080250380107921 : Int) * 13665683863264912322801709131024249687174467532641 * 3696712575149021823502129 := rfl
  have hBridge15 : (q11EdgeS002G019082F02LogP2 * (q11EdgeS002G019082F02LogY ^ 2)) = N3.frac (445305864484243485859328606669855728874348746219614651080250380107921) (50518105385342467068680893515006088770474749296685202002514702032240492689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (50518105385342467068680893515006088770474749296685202002514702032240492689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (50518105385342467068680893515006088770474749296685202002514702032240492689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (445305864484243485859328606669855728874348746219614651080250380107921 : Int) * 50518105385342467068680893515006088770474749296685202002514702032240492689 = (445305864484243485859328606669855728874348746219614651080250380107921 : Int) * 50518105385342467068680893515006088770474749296685202002514702032240492689 := rfl
  have hBridge19 : (q11EdgeS002G019082F02LogP2 * (q11EdgeS002G019082F02LogY ^ 2)) = q11EdgeS002G019082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G019082F02LogY ^ 2) 2 q11EdgeS002G019082F02LogP2 q11EdgeS002G019082F02LogP3 q11EdgeS002G019082F02LogP2_exact hBridge19
theorem q11EdgeS002G019082F02LogP4_exact : (q11EdgeS002G019082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G019082F02LogP4 := by
  have hBridge1 : q11EdgeS002G019082F02LogP4 = N3.frac (34005138877472963608677087069926655837968038511349584195574283797224309651641006879142957761) (186750915450699018878712505380087880162985048029501060123000992674094720025088851986679838400434881) := rfl
  have hBridge2 : q11EdgeS002G019082F02LogP3 = N3.frac (445305864484243485859328606669855728874348746219614651080250380107921) (50518105385342467068680893515006088770474749296685202002514702032240492689) := rfl
  have hBridge3 : q11EdgeS002G019082F02LogY = N3.frac (-276339564679) (1922683690873) := rfl
  have hInt4 : (1922683690873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1922683690873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3696712575149021823502129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-276339564679 : Int) * (-276339564679 : Int) * (3696712575149021823502129 : Int) = (76363555006979224373041 : Int) * 1922683690873 * 1922683690873 := rfl
  have hBridge8 : (q11EdgeS002G019082F02LogY * q11EdgeS002G019082F02LogY) = N3.frac (76363555006979224373041) (3696712575149021823502129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G019082F02LogY ^ 2) = (q11EdgeS002G019082F02LogY * q11EdgeS002G019082F02LogY) := pow_two q11EdgeS002G019082F02LogY
  have hBridge10 : (q11EdgeS002G019082F02LogY ^ 2) = N3.frac (76363555006979224373041) (3696712575149021823502129) := hBridge9.trans hBridge8
  have hInt11 : (50518105385342467068680893515006088770474749296685202002514702032240492689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3696712575149021823502129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (186750915450699018878712505380087880162985048029501060123000992674094720025088851986679838400434881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (445305864484243485859328606669855728874348746219614651080250380107921 : Int) * (76363555006979224373041 : Int) * (186750915450699018878712505380087880162985048029501060123000992674094720025088851986679838400434881 : Int) = (34005138877472963608677087069926655837968038511349584195574283797224309651641006879142957761 : Int) * 50518105385342467068680893515006088770474749296685202002514702032240492689 * 3696712575149021823502129 := rfl
  have hBridge15 : (q11EdgeS002G019082F02LogP3 * (q11EdgeS002G019082F02LogY ^ 2)) = N3.frac (34005138877472963608677087069926655837968038511349584195574283797224309651641006879142957761) (186750915450699018878712505380087880162985048029501060123000992674094720025088851986679838400434881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (186750915450699018878712505380087880162985048029501060123000992674094720025088851986679838400434881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (186750915450699018878712505380087880162985048029501060123000992674094720025088851986679838400434881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (34005138877472963608677087069926655837968038511349584195574283797224309651641006879142957761 : Int) * 186750915450699018878712505380087880162985048029501060123000992674094720025088851986679838400434881 = (34005138877472963608677087069926655837968038511349584195574283797224309651641006879142957761 : Int) * 186750915450699018878712505380087880162985048029501060123000992674094720025088851986679838400434881 := rfl
  have hBridge19 : (q11EdgeS002G019082F02LogP3 * (q11EdgeS002G019082F02LogY ^ 2)) = q11EdgeS002G019082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G019082F02LogY ^ 2) 3 q11EdgeS002G019082F02LogP3 q11EdgeS002G019082F02LogP4 q11EdgeS002G019082F02LogP3_exact hBridge19
theorem q11EdgeS002G019082F02LogP5_exact : (q11EdgeS002G019082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G019082F02LogP5 := by
  have hBridge1 : q11EdgeS002G019082F02LogP5 = N3.frac (2596753293189874411606514594664330580921774429420158363008637922055080390581744306375329859197692832438925570121201) (690364457567190817590254003290287222298786912003727256089987141297776378235455880134736945245365551456326345535580029361649) := rfl
  have hBridge2 : q11EdgeS002G019082F02LogP4 = N3.frac (34005138877472963608677087069926655837968038511349584195574283797224309651641006879142957761) (186750915450699018878712505380087880162985048029501060123000992674094720025088851986679838400434881) := rfl
  have hBridge3 : q11EdgeS002G019082F02LogY = N3.frac (-276339564679) (1922683690873) := rfl
  have hInt4 : (1922683690873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1922683690873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3696712575149021823502129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-276339564679 : Int) * (-276339564679 : Int) * (3696712575149021823502129 : Int) = (76363555006979224373041 : Int) * 1922683690873 * 1922683690873 := rfl
  have hBridge8 : (q11EdgeS002G019082F02LogY * q11EdgeS002G019082F02LogY) = N3.frac (76363555006979224373041) (3696712575149021823502129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G019082F02LogY ^ 2) = (q11EdgeS002G019082F02LogY * q11EdgeS002G019082F02LogY) := pow_two q11EdgeS002G019082F02LogY
  have hBridge10 : (q11EdgeS002G019082F02LogY ^ 2) = N3.frac (76363555006979224373041) (3696712575149021823502129) := hBridge9.trans hBridge8
  have hInt11 : (186750915450699018878712505380087880162985048029501060123000992674094720025088851986679838400434881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3696712575149021823502129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (690364457567190817590254003290287222298786912003727256089987141297776378235455880134736945245365551456326345535580029361649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (34005138877472963608677087069926655837968038511349584195574283797224309651641006879142957761 : Int) * (76363555006979224373041 : Int) * (690364457567190817590254003290287222298786912003727256089987141297776378235455880134736945245365551456326345535580029361649 : Int) = (2596753293189874411606514594664330580921774429420158363008637922055080390581744306375329859197692832438925570121201 : Int) * 186750915450699018878712505380087880162985048029501060123000992674094720025088851986679838400434881 * 3696712575149021823502129 := rfl
  have hBridge15 : (q11EdgeS002G019082F02LogP4 * (q11EdgeS002G019082F02LogY ^ 2)) = N3.frac (2596753293189874411606514594664330580921774429420158363008637922055080390581744306375329859197692832438925570121201) (690364457567190817590254003290287222298786912003727256089987141297776378235455880134736945245365551456326345535580029361649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (690364457567190817590254003290287222298786912003727256089987141297776378235455880134736945245365551456326345535580029361649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (690364457567190817590254003290287222298786912003727256089987141297776378235455880134736945245365551456326345535580029361649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2596753293189874411606514594664330580921774429420158363008637922055080390581744306375329859197692832438925570121201 : Int) * 690364457567190817590254003290287222298786912003727256089987141297776378235455880134736945245365551456326345535580029361649 = (2596753293189874411606514594664330580921774429420158363008637922055080390581744306375329859197692832438925570121201 : Int) * 690364457567190817590254003290287222298786912003727256089987141297776378235455880134736945245365551456326345535580029361649 := rfl
  have hBridge19 : (q11EdgeS002G019082F02LogP4 * (q11EdgeS002G019082F02LogY ^ 2)) = q11EdgeS002G019082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G019082F02LogY ^ 2) 4 q11EdgeS002G019082F02LogP4 q11EdgeS002G019082F02LogP5 q11EdgeS002G019082F02LogP4_exact hBridge19
theorem q11EdgeS002G019082F02LogP6_exact : (q11EdgeS002G019082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G019082F02LogP6 := by
  have hBridge1 : q11EdgeS002G019082F02LogP6 = N3.frac (198297312944059423948411968903266320449939251181099615720355217692174738323632758801056080153907805438844261480608949008607802531606942241) (2552078971724567573158144106747212226682889237328317103419104388658629056176928437955471073326368505382502049203706020341930819931476724829462450721) := rfl
  have hBridge2 : q11EdgeS002G019082F02LogP5 = N3.frac (2596753293189874411606514594664330580921774429420158363008637922055080390581744306375329859197692832438925570121201) (690364457567190817590254003290287222298786912003727256089987141297776378235455880134736945245365551456326345535580029361649) := rfl
  have hBridge3 : q11EdgeS002G019082F02LogY = N3.frac (-276339564679) (1922683690873) := rfl
  have hInt4 : (1922683690873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1922683690873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3696712575149021823502129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-276339564679 : Int) * (-276339564679 : Int) * (3696712575149021823502129 : Int) = (76363555006979224373041 : Int) * 1922683690873 * 1922683690873 := rfl
  have hBridge8 : (q11EdgeS002G019082F02LogY * q11EdgeS002G019082F02LogY) = N3.frac (76363555006979224373041) (3696712575149021823502129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G019082F02LogY ^ 2) = (q11EdgeS002G019082F02LogY * q11EdgeS002G019082F02LogY) := pow_two q11EdgeS002G019082F02LogY
  have hBridge10 : (q11EdgeS002G019082F02LogY ^ 2) = N3.frac (76363555006979224373041) (3696712575149021823502129) := hBridge9.trans hBridge8
  have hInt11 : (690364457567190817590254003290287222298786912003727256089987141297776378235455880134736945245365551456326345535580029361649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3696712575149021823502129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2552078971724567573158144106747212226682889237328317103419104388658629056176928437955471073326368505382502049203706020341930819931476724829462450721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2596753293189874411606514594664330580921774429420158363008637922055080390581744306375329859197692832438925570121201 : Int) * (76363555006979224373041 : Int) * (2552078971724567573158144106747212226682889237328317103419104388658629056176928437955471073326368505382502049203706020341930819931476724829462450721 : Int) = (198297312944059423948411968903266320449939251181099615720355217692174738323632758801056080153907805438844261480608949008607802531606942241 : Int) * 690364457567190817590254003290287222298786912003727256089987141297776378235455880134736945245365551456326345535580029361649 * 3696712575149021823502129 := rfl
  have hBridge15 : (q11EdgeS002G019082F02LogP5 * (q11EdgeS002G019082F02LogY ^ 2)) = N3.frac (198297312944059423948411968903266320449939251181099615720355217692174738323632758801056080153907805438844261480608949008607802531606942241) (2552078971724567573158144106747212226682889237328317103419104388658629056176928437955471073326368505382502049203706020341930819931476724829462450721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2552078971724567573158144106747212226682889237328317103419104388658629056176928437955471073326368505382502049203706020341930819931476724829462450721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2552078971724567573158144106747212226682889237328317103419104388658629056176928437955471073326368505382502049203706020341930819931476724829462450721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (198297312944059423948411968903266320449939251181099615720355217692174738323632758801056080153907805438844261480608949008607802531606942241 : Int) * 2552078971724567573158144106747212226682889237328317103419104388658629056176928437955471073326368505382502049203706020341930819931476724829462450721 = (198297312944059423948411968903266320449939251181099615720355217692174738323632758801056080153907805438844261480608949008607802531606942241 : Int) * 2552078971724567573158144106747212226682889237328317103419104388658629056176928437955471073326368505382502049203706020341930819931476724829462450721 := rfl
  have hBridge19 : (q11EdgeS002G019082F02LogP5 * (q11EdgeS002G019082F02LogY ^ 2)) = q11EdgeS002G019082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G019082F02LogY ^ 2) 5 q11EdgeS002G019082F02LogP5 q11EdgeS002G019082F02LogP6 q11EdgeS002G019082F02LogP5_exact hBridge19
def q11EdgeS002G019082F02LogPositive : QI := ⟨((3492356533933 : Rat) / 1099511627776), ((3492356533985 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G019082F02LogPositive_exact : logPos q11EdgeS002G019082F02LogArgument q11EdgeS002G019082F02LogK = q11EdgeS002G019082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G019082F02LogArgument q11EdgeS002G019082F02LogK q11EdgeS002G019082F02LogDown q11EdgeS002G019082F02LogUp q11EdgeS002G019082F02LogY q11EdgeS002G019082F02LogH0 q11EdgeS002G019082F02LogP6 q11EdgeS002G019082F02LogPositive
    q11EdgeS002G019082F02LogDown_exact q11EdgeS002G019082F02LogUp_exact q11EdgeS002G019082F02LogY_exact q11EdgeS002G019082F02LogH0_exact q11EdgeS002G019082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G019082F02LogDown = N3.frac (823172063097) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G019082F02LogUp = N3.frac (411586031549) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G019082F02LogY = N3.frac (-276339564679) (1922683690873) := rfl
  have hBridge7 : q11EdgeS002G019082F02LogH0 = N3.frac (2408791471652912835237884428562460091723849010199865121788659026228167284510661027867823535685319263961568938893598471108897452) (2392112845470316182950230121400845225265296650092914942351805444596795150585854624666863515275191635796170787280784801738113785) := rfl
  have hBridge8 : q11EdgeS002G019082F02LogP6 = N3.frac (198297312944059423948411968903266320449939251181099615720355217692174738323632758801056080153907805438844261480608949008607802531606942241) (2552078971724567573158144106747212226682889237328317103419104388658629056176928437955471073326368505382502049203706020341930819931476724829462450721) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (823172063097 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 823172063096 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G019082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1922683690873 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1922683690872 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-276339564679 : Int) * 1 < (0 : Int) * 1922683690873 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 276339564678 rfl
  have hBridge16 : q11EdgeS002G019082F02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G019082F02LogY) = N3.frac (276339564679) (1922683690873) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-276339564679) (1922683690873))
  have hInt18 : (1922683690873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2392112845470316182950230121400845225265296650092914942351805444596795150585854624666863515275191635796170787280784801738113785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4599276354713581818197049563879675962814899673801888519748221315052582815435518798019501251609848668604960035209281485997880157701039984305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-276339564679 : Int) * (2408791471652912835237884428562460091723849010199865121788659026228167284510661027867823535685319263961568938893598471108897452 : Int) * (4599276354713581818197049563879675962814899673801888519748221315052582815435518798019501251609848668604960035209281485997880157701039984305 : Int) = (-665644386679053701471968634397862895508278846160955758539593353147055790729665607975525043402471747334272653559704953406052680289332297908 : Int) * 1922683690873 * 2392112845470316182950230121400845225265296650092914942351805444596795150585854624666863515275191635796170787280784801738113785 := rfl
  have hBridge22 : (q11EdgeS002G019082F02LogY * q11EdgeS002G019082F02LogH0) = N3.frac (-665644386679053701471968634397862895508278846160955758539593353147055790729665607975525043402471747334272653559704953406052680289332297908) (4599276354713581818197049563879675962814899673801888519748221315052582815435518798019501251609848668604960035209281485997880157701039984305) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (4599276354713581818197049563879675962814899673801888519748221315052582815435518798019501251609848668604960035209281485997880157701039984305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4599276354713581818197049563879675962814899673801888519748221315052582815435518798019501251609848668604960035209281485997880157701039984305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-665644386679053701471968634397862895508278846160955758539593353147055790729665607975525043402471747334272653559704953406052680289332297908 : Int) * (4599276354713581818197049563879675962814899673801888519748221315052582815435518798019501251609848668604960035209281485997880157701039984305 : Int) = (-1331288773358107402943937268795725791016557692321911517079186706294111581459331215951050086804943494668545307119409906812105360578664595816 : Int) * 1 * 4599276354713581818197049563879675962814899673801888519748221315052582815435518798019501251609848668604960035209281485997880157701039984305 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G019082F02LogY * q11EdgeS002G019082F02LogH0)) = N3.frac (-1331288773358107402943937268795725791016557692321911517079186706294111581459331215951050086804943494668545307119409906812105360578664595816) (4599276354713581818197049563879675962814899673801888519748221315052582815435518798019501251609848668604960035209281485997880157701039984305) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1922683690873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2552078971724567573158144106747212226682889237328317103419104388658629056176928437955471073326368505382502049203706020341930819931476724829462450721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4906840616754762187529592956079543706402090212581856774079576073766245195370457227996619705286529019242533606594467341821073966349082822244404666244816159969433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (276339564679 : Int) * (198297312944059423948411968903266320449939251181099615720355217692174738323632758801056080153907805438844261480608949008607802531606942241 : Int) * (4906840616754762187529592956079543706402090212581856774079576073766245195370457227996619705286529019242533606594467341821073966349082822244404666244816159969433 : Int) = (54797393135976813093011670840081900054338328083380304400697145856301846213153414784947643155197014275670451774428724968870388775427056557212236705639 : Int) * 1922683690873 * 2552078971724567573158144106747212226682889237328317103419104388658629056176928437955471073326368505382502049203706020341930819931476724829462450721 := rfl
  have hBridge32 : ((-q11EdgeS002G019082F02LogY) * q11EdgeS002G019082F02LogP6) = N3.frac (54797393135976813093011670840081900054338328083380304400697145856301846213153414784947643155197014275670451774428724968870388775427056557212236705639) (4906840616754762187529592956079543706402090212581856774079576073766245195370457227996619705286529019242533606594467341821073966349082822244404666244816159969433) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1922683690873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1922683690873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3696712575149021823502129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-276339564679 : Int) * (-276339564679 : Int) * (3696712575149021823502129 : Int) = (76363555006979224373041 : Int) * 1922683690873 * 1922683690873 := rfl
  have hBridge37 : (q11EdgeS002G019082F02LogY * q11EdgeS002G019082F02LogY) = N3.frac (76363555006979224373041) (3696712575149021823502129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G019082F02LogY ^ 2) = (q11EdgeS002G019082F02LogY * q11EdgeS002G019082F02LogY) := pow_two q11EdgeS002G019082F02LogY
  have hBridge39 : (q11EdgeS002G019082F02LogY ^ 2) = N3.frac (76363555006979224373041) (3696712575149021823502129) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3696712575149021823502129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3696712575149021823502129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3696712575149021823502129 - (76363555006979224373041 : Int) * 1) * (3696712575149021823502129 : Int) = (3620349020142042599129088 : Int) * 1 * 3696712575149021823502129 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G019082F02LogY ^ 2)) = N3.frac (3620349020142042599129088) (3696712575149021823502129) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (4906840616754762187529592956079543706402090212581856774079576073766245195370457227996619705286529019242533606594467341821073966349082822244404666244816159969433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3696712575149021823502129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4805479262380889317095521213164887022749548313588785596796146005840914231106882087009000148518751893446877069859231773553161351581305135559683136874722441035776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3620349020142042599129088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (54797393135976813093011670840081900054338328083380304400697145856301846213153414784947643155197014275670451774428724968870388775427056557212236705639 : Int) * 3696712575149021823502129 * (4805479262380889317095521213164887022749548313588785596796146005840914231106882087009000148518751893446877069859231773553161351581305135559683136874722441035776 : Int) = (54797393135976813093011670840081900054338328083380304400697145856301846213153414784947643155197014275670451774428724968870388775427056557212236705639 : Int) * 4906840616754762187529592956079543706402090212581856774079576073766245195370457227996619705286529019242533606594467341821073966349082822244404666244816159969433 * (3620349020142042599129088 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G019082F02LogY) * q11EdgeS002G019082F02LogP6) / ((1 : Rat) - (q11EdgeS002G019082F02LogY ^ 2))) = N3.frac (54797393135976813093011670840081900054338328083380304400697145856301846213153414784947643155197014275670451774428724968870388775427056557212236705639) (4805479262380889317095521213164887022749548313588785596796146005840914231106882087009000148518751893446877069859231773553161351581305135559683136874722441035776) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4805479262380889317095521213164887022749548313588785596796146005840914231106882087009000148518751893446877069859231773553161351581305135559683136874722441035776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2402739631190444658547760606582443511374774156794392798398073002920457115553441043504500074259375946723438534929615886776580675790652567779841568437361220517888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (54797393135976813093011670840081900054338328083380304400697145856301846213153414784947643155197014275670451774428724968870388775427056557212236705639 : Int) * (2402739631190444658547760606582443511374774156794392798398073002920457115553441043504500074259375946723438534929615886776580675790652567779841568437361220517888 : Int) = (54797393135976813093011670840081900054338328083380304400697145856301846213153414784947643155197014275670451774428724968870388775427056557212236705639 : Int) * 1 * 4805479262380889317095521213164887022749548313588785596796146005840914231106882087009000148518751893446877069859231773553161351581305135559683136874722441035776 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G019082F02LogY) * q11EdgeS002G019082F02LogP6) / ((1 : Rat) - (q11EdgeS002G019082F02LogY ^ 2)))) = N3.frac (54797393135976813093011670840081900054338328083380304400697145856301846213153414784947643155197014275670451774428724968870388775427056557212236705639) (2402739631190444658547760606582443511374774156794392798398073002920457115553441043504500074259375946723438534929615886776580675790652567779841568437361220517888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge61 : (q11EdgeS002G019082F02LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS002G019082F02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G019082F02LogK : Rat) = N3.frac (5) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G019082F02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((411586031549 : Int) * 1099511627776 - (823172063097 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS002G019082F02LogUp - q11EdgeS002G019082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (823172063097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (823172063097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (823172063097 : Int) = (1 : Int) * 1099511627776 * (823172063097 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G019082F02LogUp - q11EdgeS002G019082F02LogDown) / q11EdgeS002G019082F02LogDown) = N3.frac (1) (823172063097) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (4599276354713581818197049563879675962814899673801888519748221315052582815435518798019501251609848668604960035209281485997880157701039984305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2402739631190444658547760606582443511374774156794392798398073002920457115553441043504500074259375946723438534929615886776580675790652567779841568437361220517888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (2775164274024963580622663500602722255637864151097523682149774318373127968464224405247697585769579218465571507843706349226950680538203715785717011545152209698160640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-1331288773358107402943937268795725791016557692321911517079186706294111581459331215951050086804943494668545307119409906812105360578664595816 : Int) * 2402739631190444658547760606582443511374774156794392798398073002920457115553441043504500074259375946723438534929615886776580675790652567779841568437361220517888 - (54797393135976813093011670840081900054338328083380304400697145856301846213153414784947643155197014275670451774428724968870388775427056557212236705639 : Int) * 4599276354713581818197049563879675962814899673801888519748221315052582815435518798019501251609848668604960035209281485997880157701039984305) * (2775164274024963580622663500602722255637864151097523682149774318373127968464224405247697585769579218465571507843706349226950680538203715785717011545152209698160640 : Int) = (-803288334422145316215718109861866966000203413024880642760627403324359566496015842124920601456303139709632911670348379119092565576226072118974653697808103583129013 : Int) * 4599276354713581818197049563879675962814899673801888519748221315052582815435518798019501251609848668604960035209281485997880157701039984305 * 2402739631190444658547760606582443511374774156794392798398073002920457115553441043504500074259375946723438534929615886776580675790652567779841568437361220517888 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G019082F02LogY * q11EdgeS002G019082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G019082F02LogY) * q11EdgeS002G019082F02LogP6) / ((1 : Rat) - (q11EdgeS002G019082F02LogY ^ 2))))) = N3.frac (-803288334422145316215718109861866966000203413024880642760627403324359566496015842124920601456303139709632911670348379119092565576226072118974653697808103583129013) (2775164274024963580622663500602722255637864151097523682149774318373127968464224405247697585769579218465571507843706349226950680538203715785717011545152209698160640) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G019082F02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (2775164274024963580622663500602722255637864151097523682149774318373127968464224405247697585769579218465571507843706349226950680538203715785717011545152209698160640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (52932057838916083919957418453268475640065463087034677165027128570044097298893440346673919406310638779937200695871474251307500468029093089784946661856693452800000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-803288334422145316215718109861866966000203413024880642760627403324359566496015842124920601456303139709632911670348379119092565576226072118974653697808103583129013 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 2775164274024963580622663500602722255637864151097523682149774318373127968464224405247697585769579218465571507843706349226950680538203715785717011545152209698160640) * (52932057838916083919957418453268475640065463087034677165027128570044097298893440346673919406310638779937200695871474251307500468029093089784946661856693452800000000000000000000 : Int) = (168127024197260085141188682145428216742157710492803795957615076455662199617296630603739873473079315215557018944334100609991161851202385998531293851470996418502207901839545034463 : Int) * 2775164274024963580622663500602722255637864151097523682149774318373127968464224405247697585769579218465571507843706349226950680538203715785717011545152209698160640 * 200000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G019082F02LogY * q11EdgeS002G019082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G019082F02LogY) * q11EdgeS002G019082F02LogP6) / ((1 : Rat) - (q11EdgeS002G019082F02LogY ^ 2))))) + ((q11EdgeS002G019082F02LogK : Rat) * L2.lo)) = N3.frac (168127024197260085141188682145428216742157710492803795957615076455662199617296630603739873473079315215557018944334100609991161851202385998531293851470996418502207901839545034463) (52932057838916083919957418453268475640065463087034677165027128570044097298893440346673919406310638779937200695871474251307500468029093089784946661856693452800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (4599276354713581818197049563879675962814899673801888519748221315052582815435518798019501251609848668604960035209281485997880157701039984305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2402739631190444658547760606582443511374774156794392798398073002920457115553441043504500074259375946723438534929615886776580675790652567779841568437361220517888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (2775164274024963580622663500602722255637864151097523682149774318373127968464224405247697585769579218465571507843706349226950680538203715785717011545152209698160640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-1331288773358107402943937268795725791016557692321911517079186706294111581459331215951050086804943494668545307119409906812105360578664595816 : Int) * 2402739631190444658547760606582443511374774156794392798398073002920457115553441043504500074259375946723438534929615886776580675790652567779841568437361220517888 + (54797393135976813093011670840081900054338328083380304400697145856301846213153414784947643155197014275670451774428724968870388775427056557212236705639 : Int) * 4599276354713581818197049563879675962814899673801888519748221315052582815435518798019501251609848668604960035209281485997880157701039984305) * (2775164274024963580622663500602722255637864151097523682149774318373127968464224405247697585769579218465571507843706349226950680538203715785717011545152209698160640 : Int) = (-803288334295563338071611671617010006359614223899359104888018900158749159567958577372536213303074084021127808693549635520162210898135474047738153050647836793102923 : Int) * 4599276354713581818197049563879675962814899673801888519748221315052582815435518798019501251609848668604960035209281485997880157701039984305 * 2402739631190444658547760606582443511374774156794392798398073002920457115553441043504500074259375946723438534929615886776580675790652567779841568437361220517888 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G019082F02LogY * q11EdgeS002G019082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G019082F02LogY) * q11EdgeS002G019082F02LogP6) / ((1 : Rat) - (q11EdgeS002G019082F02LogY ^ 2))))) = N3.frac (-803288334295563338071611671617010006359614223899359104888018900158749159567958577372536213303074084021127808693549635520162210898135474047738153050647836793102923) (2775164274024963580622663500602722255637864151097523682149774318373127968464224405247697585769579218465571507843706349226950680538203715785717011545152209698160640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (2775164274024963580622663500602722255637864151097523682149774318373127968464224405247697585769579218465571507843706349226950680538203715785717011545152209698160640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (823172063097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (2775164274024963580622663500602722255637864151097523682149774318373127968464224405247697585769579218465571507843706349226950680538203715785717011545152209698160640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-803288334295563338071611671617010006359614223899359104888018900158749159567958577372536213303074084021127808693549635520162210898135474047738153050647836793102923 : Int) * 823172063097 + (1 : Int) * 2775164274024963580622663500602722255637864151097523682149774318373127968464224405247697585769579218465571507843706349226950680538203715785717011545152209698160640) * (2775164274024963580622663500602722255637864151097523682149774318373127968464224405247697585769579218465571507843706349226950680538203715785717011545152209698160640 : Int) = (-803288334292192032850703139673555875917279628291573751296466869579488323608095800930914511801755771497028332660155724856548621991806867805151991680573668765065803 : Int) * 2775164274024963580622663500602722255637864151097523682149774318373127968464224405247697585769579218465571507843706349226950680538203715785717011545152209698160640 * 823172063097 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G019082F02LogY * q11EdgeS002G019082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G019082F02LogY) * q11EdgeS002G019082F02LogP6) / ((1 : Rat) - (q11EdgeS002G019082F02LogY ^ 2))))) + ((q11EdgeS002G019082F02LogUp - q11EdgeS002G019082F02LogDown) / q11EdgeS002G019082F02LogDown)) = N3.frac (-803288334292192032850703139673555875917279628291573751296466869579488323608095800930914511801755771497028332660155724856548621991806867805151991680573668765065803) (2775164274024963580622663500602722255637864151097523682149774318373127968464224405247697585769579218465571507843706349226950680538203715785717011545152209698160640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G019082F02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (2775164274024963580622663500602722255637864151097523682149774318373127968464224405247697585769579218465571507843706349226950680538203715785717011545152209698160640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (52932057838916083919957418453268475640065463087034677165027128570044097298893440346673919406310638779937200695871474251307500468029093089784946661856693452800000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-803288334292192032850703139673555875917279628291573751296466869579488323608095800930914511801755771497028332660155724856548621991806867805151991680573668765065803 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 2775164274024963580622663500602722255637864151097523682149774318373127968464224405247697585769579218465571507843706349226950680538203715785717011545152209698160640) * (52932057838916083919957418453268475640065463087034677165027128570044097298893440346673919406310638779937200695871474251307500468029093089784946661856693452800000000000000000000 : Int) = (168127024199738747315010909462445503195138459665707247929476912974910377361182985294022155911297784649128702197413334739989784766921184370036218919752655609576422742875879282977 : Int) * 2775164274024963580622663500602722255637864151097523682149774318373127968464224405247697585769579218465571507843706349226950680538203715785717011545152209698160640 * 100000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G019082F02LogY * q11EdgeS002G019082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G019082F02LogY) * q11EdgeS002G019082F02LogP6) / ((1 : Rat) - (q11EdgeS002G019082F02LogY ^ 2))))) + ((q11EdgeS002G019082F02LogUp - q11EdgeS002G019082F02LogDown) / q11EdgeS002G019082F02LogDown)) + ((q11EdgeS002G019082F02LogK : Rat) * L2.hi)) = N3.frac (168127024199738747315010909462445503195138459665707247929476912974910377361182985294022155911297784649128702197413334739989784766921184370036218919752655609576422742875879282977) (52932057838916083919957418453268475640065463087034677165027128570044097298893440346673919406310638779937200695871474251307500468029093089784946661856693452800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (52932057838916083919957418453268475640065463087034677165027128570044097298893440346673919406310638779937200695871474251307500468029093089784946661856693452800000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (3492356533933 : Int) * 52932057838916083919957418453268475640065463087034677165027128570044097298893440346673919406310638779937200695871474251307500468029093089784946661856693452800000000000000000000 ≤ (168127024197260085141188682145428216742157710492803795957615076455662199617296630603739873473079315215557018944334100609991161851202385998531293851470996418502207901839545034463 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6318652472472974860859025297295614595077372517356037809075537477159714338178812870512811207844056386558614933218368097150109213456155545135118983326600139167785609671148044288 rfl
  have hInt115 : (168127024197260085141188682145428216742157710492803795957615076455662199617296630603739873473079315215557018944334100609991161851202385998531293851470996418502207901839545034463 : Int) * 1099511627776 < ((3492356533933 : Int)+1) * 52932057838916083919957418453268475640065463087034677165027128570044097298893440346673919406310638779937200695871474251307500468029093089784946661856693452800000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 46613405366443109059098393155972861044988090569678639355951591092884382960714627476161108198466582393378585762653106154157391254572937544649827678530093313632214390328851955711 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G019082F02LogY * q11EdgeS002G019082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G019082F02LogY) * q11EdgeS002G019082F02LogP6) / ((1 : Rat) - (q11EdgeS002G019082F02LogY ^ 2))))) + ((q11EdgeS002G019082F02LogK : Rat) * L2.lo))) = N3.frac (3492356533933) 1099511627776 := root129_rdn_cert (3492356533933 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (52932057838916083919957418453268475640065463087034677165027128570044097298893440346673919406310638779937200695871474251307500468029093089784946661856693452800000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((3492356533985 : Int)-1) * 52932057838916083919957418453268475640065463087034677165027128570044097298893440346673919406310638779937200695871474251307500468029093089784946661856693452800000000000000000000 < (168127024199738747315010909462445503195138459665707247929476912974910377361182985294022155911297784649128702197413334739989784766921184370036218919752655609576422742875879282977 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32101584133828507926600497227940167242778904749832323044057847307171829961778047768310401899703633783189062021974255980858839880090544593377883652716603935364737953316997169151 rfl
  have hInt119 : (168127024199738747315010909462445503195138459665707247929476912974910377361182985294022155911297784649128702197413334739989784766921184370036218919752655609576422742875879282977 : Int) * 1099511627776 ≤ (3492356533985 : Int) * 52932057838916083919957418453268475640065463087034677165027128570044097298893440346673919406310638779937200695871474251307500468029093089784946661856693452800000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20830473705087575993356921225328308397286558337202354120969281262872267337115392578363517506607004996748138673897218270448660587938548496407063009140089517435262046683002830848 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G019082F02LogY * q11EdgeS002G019082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G019082F02LogY) * q11EdgeS002G019082F02LogP6) / ((1 : Rat) - (q11EdgeS002G019082F02LogY ^ 2))))) + ((q11EdgeS002G019082F02LogUp - q11EdgeS002G019082F02LogDown) / q11EdgeS002G019082F02LogDown)) + ((q11EdgeS002G019082F02LogK : Rat) * L2.hi))) = N3.frac (3492356533985) 1099511627776 := root129_rup_cert (3492356533985 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G019082F02LogPositive.lo = N3.frac (3492356533933) (1099511627776) := rfl
  have hBridge122 : q11EdgeS002G019082F02LogPositive.hi = N3.frac (3492356533985) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (3492356533933 : Int) * 1099511627776 = (3492356533933 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G019082F02LogY * q11EdgeS002G019082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G019082F02LogY) * q11EdgeS002G019082F02LogP6) / ((1 : Rat) - (q11EdgeS002G019082F02LogY ^ 2))))) + ((q11EdgeS002G019082F02LogK : Rat) * L2.lo))) = q11EdgeS002G019082F02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (3492356533985 : Int) * 1099511627776 = (3492356533985 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G019082F02LogY * q11EdgeS002G019082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G019082F02LogY) * q11EdgeS002G019082F02LogP6) / ((1 : Rat) - (q11EdgeS002G019082F02LogY ^ 2))))) + ((q11EdgeS002G019082F02LogUp - q11EdgeS002G019082F02LogDown) / q11EdgeS002G019082F02LogDown)) + ((q11EdgeS002G019082F02LogK : Rat) * L2.hi))) = q11EdgeS002G019082F02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G019082F02LogValue : QI := ⟨((3492356533933 : Rat) / 1099511627776), ((3492356533985 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G019082F02LogValue_exact : logI q11EdgeS002G019082F02LogArgument = q11EdgeS002G019082F02LogValue := by
  refine q11LogI082_exact q11EdgeS002G019082F02LogArgument q11EdgeS002G019082F02LogK q11EdgeS002G019082F02LogPositive q11EdgeS002G019082F02LogValue q11EdgeS002G019082F02LogK_exact q11EdgeS002G019082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G019082F02LogArgument = N3.frac (37872540173261570130726557609133427087054841) (1580824508048140089032503051281396025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1580824508048140089032503051281396025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1580824508048140089032503051281396024999999 rfl
  have hInt7 : (0 : Int) * 1580824508048140089032503051281396025000000 < (37872540173261570130726557609133427087054841 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37872540173261570130726557609133427087054840 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G019082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G019082F02LogPositive.lo = N3.frac (3492356533933) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G019082F02LogPositive.hi = N3.frac (3492356533985) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G019082F02LogValue.lo = N3.frac (3492356533933) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G019082F02LogValue.hi = N3.frac (3492356533985) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3492356533933 : Int) * 1099511627776 = (3492356533933 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G019082F02LogPositive.lo = q11EdgeS002G019082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3492356533985 : Int) * 1099511627776 = (3492356533985 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G019082F02LogPositive.hi = q11EdgeS002G019082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G019082F02AtanMagnitude : Rat := ((6150173367408819543221 : Rat) / 218878331675000000000)
def q11EdgeS002G019082F02AtanReduced : Rat := ((218878331675000000000 : Rat) / 6150173367408819543221)
def q11EdgeS002G019082F02AtanRatio : Rat := ((218878331675000000000 : Rat) / 6150173367408819543221)
def q11EdgeS002G019082F02AtanDown : Rat := ((39130485657 : Rat) / 1099511627776)
def q11EdgeS002G019082F02AtanUp : Rat := ((19565242829 : Rat) / 549755813888)
def q11EdgeS002G019082F02AtanIndex : Nat := 0
theorem q11EdgeS002G019082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G019082F02AtanArgument = q11EdgeS002G019082F02AtanMagnitude := by
  have hBridge1 : q11EdgeS002G019082F02AtanArgument = N3.frac (6150173367408819543221) (218878331675000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (218878331675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 218878331674999999999 rfl
  have hInt5 : (0 : Int) * 218878331675000000000 ≤ (6150173367408819543221 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6150173367408819543221 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G019082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G019082F02AtanMagnitude = N3.frac (6150173367408819543221) (218878331675000000000) := rfl
  have hInt8 : (218878331675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (218878331675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (6150173367408819543221 : Int) * 218878331675000000000 = (6150173367408819543221 : Int) * 218878331675000000000 := rfl
  have hBridge11 : q11EdgeS002G019082F02AtanArgument = q11EdgeS002G019082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G019082F02AtanReduced_exact : q11AtanPArg082 q11EdgeS002G019082F02AtanMagnitude = q11EdgeS002G019082F02AtanReduced := by
  have hBridge1 : q11EdgeS002G019082F02AtanMagnitude = N3.frac (6150173367408819543221) (218878331675000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (218878331675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 218878331674999999999 rfl
  have hInt5 : (1 : Int) * 218878331675000000000 < (6150173367408819543221 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5931295035733819543220 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G019082F02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (218878331675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (6150173367408819543221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (6150173367408819543221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 218878331675000000000 * (6150173367408819543221 : Int) = (218878331675000000000 : Int) * 1 * (6150173367408819543221 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G019082F02AtanMagnitude) = N3.frac (218878331675000000000) (6150173367408819543221) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G019082F02AtanReduced = N3.frac (218878331675000000000) (6150173367408819543221) := rfl
  have hInt14 : (6150173367408819543221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (6150173367408819543221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (218878331675000000000 : Int) * 6150173367408819543221 = (218878331675000000000 : Int) * 6150173367408819543221 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G019082F02AtanMagnitude) = q11EdgeS002G019082F02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G019082F02AtanIndex_exact : atIdx q11EdgeS002G019082F02AtanReduced = q11EdgeS002G019082F02AtanIndex := by
  have hBridge1 : q11EdgeS002G019082F02AtanReduced = N3.frac (218878331675000000000) (6150173367408819543221) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (6150173367408819543221 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6150173367408819543220 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (218878331675000000000 : Int) * 8 < (1 : Int) * 6150173367408819543221 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4399146714008819543220 rfl
  have hBridge13 : q11EdgeS002G019082F02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G019082F02AtanIndex]
theorem q11EdgeS002G019082F02AtanRatio_exact : (q11EdgeS002G019082F02AtanReduced - (q11EdgeS002G019082F02AtanIndex : Rat) / 4) / (1 + q11EdgeS002G019082F02AtanReduced * ((q11EdgeS002G019082F02AtanIndex : Rat) / 4)) = q11EdgeS002G019082F02AtanRatio := by
  have hBridge1 : q11EdgeS002G019082F02AtanReduced = N3.frac (218878331675000000000) (6150173367408819543221) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G019082F02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G019082F02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G019082F02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G019082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (6150173367408819543221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6150173367408819543221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((218878331675000000000 : Int) * 1 - (0 : Int) * 6150173367408819543221) * (6150173367408819543221 : Int) = (218878331675000000000 : Int) * 6150173367408819543221 * 1 := rfl
  have hBridge16 : (q11EdgeS002G019082F02AtanReduced - ((q11EdgeS002G019082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (218878331675000000000) (6150173367408819543221) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (6150173367408819543221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (218878331675000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 6150173367408819543221 * 1 := rfl
  have hBridge22 : (q11EdgeS002G019082F02AtanReduced * ((q11EdgeS002G019082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G019082F02AtanReduced * ((q11EdgeS002G019082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (6150173367408819543221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6150173367408819543221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (218878331675000000000 : Int) * 1 * (6150173367408819543221 : Int) = (218878331675000000000 : Int) * 6150173367408819543221 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G019082F02AtanReduced - ((q11EdgeS002G019082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G019082F02AtanReduced * ((q11EdgeS002G019082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (218878331675000000000) (6150173367408819543221) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G019082F02AtanRatio = N3.frac (218878331675000000000) (6150173367408819543221) := rfl
  have hInt35 : (6150173367408819543221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (6150173367408819543221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (218878331675000000000 : Int) * 6150173367408819543221 = (218878331675000000000 : Int) * 6150173367408819543221 := rfl
  have hBridge38 : ((q11EdgeS002G019082F02AtanReduced - ((q11EdgeS002G019082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G019082F02AtanReduced * ((q11EdgeS002G019082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G019082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G019082F02AtanDown_exact : rdn q11EdgeS002G019082F02AtanRatio = q11EdgeS002G019082F02AtanDown := by
  have hBridge1 : q11EdgeS002G019082F02AtanRatio = N3.frac (218878331675000000000) (6150173367408819543221) := rfl
  have hInt2 : 0 < (6150173367408819543221 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (39130485657 : Int) * 6150173367408819543221 ≤ (218878331675000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3420266213489367918803 rfl
  have hInt4 : (218878331675000000000 : Int) * 1099511627776 < ((39130485657 : Int)+1) * 6150173367408819543221 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2729907153919451624417 rfl
  have hBridge5 : (rdn q11EdgeS002G019082F02AtanRatio) = N3.frac (39130485657) 1099511627776 := root129_rdn_cert (39130485657 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G019082F02AtanDown = N3.frac (39130485657) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (39130485657 : Int) * 1099511627776 = (39130485657 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G019082F02AtanRatio) = q11EdgeS002G019082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G019082F02AtanUp_exact : rup q11EdgeS002G019082F02AtanRatio = q11EdgeS002G019082F02AtanUp := by
  have hBridge1 : q11EdgeS002G019082F02AtanRatio = N3.frac (218878331675000000000) (6150173367408819543221) := rfl
  have hInt2 : 0 < (6150173367408819543221 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((39130485658 : Int)-1) * 6150173367408819543221 < (218878331675000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3420266213489367918802 rfl
  have hInt4 : (218878331675000000000 : Int) * 1099511627776 ≤ (39130485658 : Int) * 6150173367408819543221 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2729907153919451624418 rfl
  have hBridge5 : (rup q11EdgeS002G019082F02AtanRatio) = N3.frac (39130485658) 1099511627776 := root129_rup_cert (39130485658 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G019082F02AtanUp = N3.frac (19565242829) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (39130485658 : Int) * 549755813888 = (19565242829 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G019082F02AtanRatio) = q11EdgeS002G019082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G019082F02AtanH0 : Rat := ((993746793145130419883652421581829127998186331718309652424907766261498345993268388045332316612470750009789174425106538575437 : Rat) / (385 * 2 ^ 400))
def q11EdgeS002G019082F02AtanH1 : Rat := ((821730629208302973525060308817960868193527985956079490911986594895029270289638587872020380422320681 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS002G019082F02AtanH2 : Rat := ((135924263698909290848356121260957208771679932241798849958209995423505125357 : Rat) / (385 * 2 ^ 240))
def q11EdgeS002G019082F02AtanH3 : Rat := ((16060697224596957605324036368443213572488369957671 : Rat) / (77 * 2 ^ 160))
def q11EdgeS002G019082F02AtanH4 : Rat := ((13284403261591146777273095 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G019082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G019082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G019082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G019082F02AtanP1 : Rat := ((1531194907752682721649 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G019082F02AtanP2 : Rat := ((2344557845527746549518226162754946013279201 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G019082F02AtanP3 : Rat := ((3589975034003686424044471199721773642506177341340358104004122449 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G019082F02AtanP4 : Rat := ((5496951491025708650967792661271104515229878297906218796982404220279283532629179198401 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G019082F02AtanP5 : Rat := ((8416904131222081701465483730009653758112157286347388553718216692982143659654042356413031639432400828883249 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G019082F02AtanP6 : Rat := ((12887920744769769496568791415188625900990739659338061644686147960112978192709155166008626589318438463507737251850970386585757601 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G019082F02AtanH6_exact : hsum (-q11EdgeS002G019082F02AtanDown ^ 2) 6 0 = q11EdgeS002G019082F02AtanH6 := by
  have hBridge1 : q11EdgeS002G019082F02AtanDown = N3.frac (39130485657) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (39130485657 : Int) * (39130485657 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1531194907752682721649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G019082F02AtanDown * q11EdgeS002G019082F02AtanDown) = N3.frac (1531194907752682721649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082F02AtanDown ^ 2) = (q11EdgeS002G019082F02AtanDown * q11EdgeS002G019082F02AtanDown) := pow_two q11EdgeS002G019082F02AtanDown
  have hBridge8 : (q11EdgeS002G019082F02AtanDown ^ 2) = N3.frac (1531194907752682721649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G019082F02AtanDown ^ 2)) = N3.frac (-1531194907752682721649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1531194907752682721649) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G019082F02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G019082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G019082F02AtanH5_exact : hsum (-q11EdgeS002G019082F02AtanDown ^ 2) 5 1 = q11EdgeS002G019082F02AtanH5 := by
  have hBridge1 : q11EdgeS002G019082F02AtanDown = N3.frac (39130485657) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (39130485657 : Int) * (39130485657 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1531194907752682721649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G019082F02AtanDown * q11EdgeS002G019082F02AtanDown) = N3.frac (1531194907752682721649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082F02AtanDown ^ 2) = (q11EdgeS002G019082F02AtanDown * q11EdgeS002G019082F02AtanDown) := pow_two q11EdgeS002G019082F02AtanDown
  have hBridge8 : (q11EdgeS002G019082F02AtanDown ^ 2) = N3.frac (1531194907752682721649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G019082F02AtanDown ^ 2)) = N3.frac (-1531194907752682721649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1531194907752682721649) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G019082F02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G019082F02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1531194907752682721649 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G019082F02AtanDown ^ 2)) * q11EdgeS002G019082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G019082F02AtanDown ^ 2)) * q11EdgeS002G019082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G019082F02AtanDown ^ 2)) * q11EdgeS002G019082F02AtanH6)) = q11EdgeS002G019082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G019082F02AtanDown ^ 2) 5 0 q11EdgeS002G019082F02AtanH6 q11EdgeS002G019082F02AtanH5 q11EdgeS002G019082F02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_9f328695b480e7cc : q11EdgeS002G019082F02AtanH4 = N3.frac (13284403261591146777273095) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G019082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G019082F02AtanH4_exact : hsum (-q11EdgeS002G019082F02AtanDown ^ 2) 4 2 = q11EdgeS002G019082F02AtanH4 := by
  have hBridge1 : q11EdgeS002G019082F02AtanDown = N3.frac (39130485657) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (39130485657 : Int) * (39130485657 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1531194907752682721649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G019082F02AtanDown * q11EdgeS002G019082F02AtanDown) = N3.frac (1531194907752682721649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082F02AtanDown ^ 2) = (q11EdgeS002G019082F02AtanDown * q11EdgeS002G019082F02AtanDown) := pow_two q11EdgeS002G019082F02AtanDown
  have hBridge8 : (q11EdgeS002G019082F02AtanDown ^ 2) = N3.frac (1531194907752682721649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G019082F02AtanDown ^ 2)) = N3.frac (-1531194907752682721649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1531194907752682721649) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G019082F02AtanH4 = N3.frac (13284403261591146777273095) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9f328695b480e7cc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G019082F02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1531194907752682721649 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-1531194907752682721649 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G019082F02AtanDown ^ 2)) * q11EdgeS002G019082F02AtanH5) = N3.frac (-1531194907752682721649) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-1531194907752682721649 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13284403261591146777273095 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G019082F02AtanDown ^ 2)) * q11EdgeS002G019082F02AtanH5)) = N3.frac (13284403261591146777273095) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13284403261591146777273095 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13284403261591146777273095 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G019082F02AtanDown ^ 2)) * q11EdgeS002G019082F02AtanH5)) = q11EdgeS002G019082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G019082F02AtanDown ^ 2) 4 1 q11EdgeS002G019082F02AtanH5 q11EdgeS002G019082F02AtanH4 q11EdgeS002G019082F02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_cd01e61706ba7607 : q11EdgeS002G019082F02AtanH3 = N3.frac (16060697224596957605324036368443213572488369957671) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G019082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G019082F02AtanH3_exact : hsum (-q11EdgeS002G019082F02AtanDown ^ 2) 3 3 = q11EdgeS002G019082F02AtanH3 := by
  have hBridge1 : q11EdgeS002G019082F02AtanDown = N3.frac (39130485657) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (39130485657 : Int) * (39130485657 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1531194907752682721649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G019082F02AtanDown * q11EdgeS002G019082F02AtanDown) = N3.frac (1531194907752682721649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082F02AtanDown ^ 2) = (q11EdgeS002G019082F02AtanDown * q11EdgeS002G019082F02AtanDown) := pow_two q11EdgeS002G019082F02AtanDown
  have hBridge8 : (q11EdgeS002G019082F02AtanDown ^ 2) = N3.frac (1531194907752682721649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G019082F02AtanDown ^ 2)) = N3.frac (-1531194907752682721649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1531194907752682721649) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G019082F02AtanH3 = N3.frac (16060697224596957605324036368443213572488369957671) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_cd01e61706ba7607
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G019082F02AtanH4 = N3.frac (13284403261591146777273095) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9f328695b480e7cc
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1531194907752682721649 : Int) * (13284403261591146777273095 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-2260112291853499273785255919414234818126859295 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G019082F02AtanDown ^ 2)) * q11EdgeS002G019082F02AtanH4) = N3.frac (-2260112291853499273785255919414234818126859295) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-2260112291853499273785255919414234818126859295 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16060697224596957605324036368443213572488369957671 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G019082F02AtanDown ^ 2)) * q11EdgeS002G019082F02AtanH4)) = N3.frac (16060697224596957605324036368443213572488369957671) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16060697224596957605324036368443213572488369957671 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16060697224596957605324036368443213572488369957671 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G019082F02AtanDown ^ 2)) * q11EdgeS002G019082F02AtanH4)) = q11EdgeS002G019082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G019082F02AtanDown ^ 2) 3 2 q11EdgeS002G019082F02AtanH4 q11EdgeS002G019082F02AtanH3 q11EdgeS002G019082F02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_d53cf2bcb6956e13 : q11EdgeS002G019082F02AtanH2 = N3.frac (135924263698909290848356121260957208771679932241798849958209995423505125357) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G019082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G019082F02AtanH2_exact : hsum (-q11EdgeS002G019082F02AtanDown ^ 2) 2 4 = q11EdgeS002G019082F02AtanH2 := by
  have hBridge1 : q11EdgeS002G019082F02AtanDown = N3.frac (39130485657) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (39130485657 : Int) * (39130485657 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1531194907752682721649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G019082F02AtanDown * q11EdgeS002G019082F02AtanDown) = N3.frac (1531194907752682721649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082F02AtanDown ^ 2) = (q11EdgeS002G019082F02AtanDown * q11EdgeS002G019082F02AtanDown) := pow_two q11EdgeS002G019082F02AtanDown
  have hBridge8 : (q11EdgeS002G019082F02AtanDown ^ 2) = N3.frac (1531194907752682721649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G019082F02AtanDown ^ 2)) = N3.frac (-1531194907752682721649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1531194907752682721649) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G019082F02AtanH2 = N3.frac (135924263698909290848356121260957208771679932241798849958209995423505125357) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d53cf2bcb6956e13
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G019082F02AtanH3 = N3.frac (16060697224596957605324036368443213572488369957671) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_cd01e61706ba7607
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-1531194907752682721649 : Int) * (16060697224596957605324036368443213572488369957671 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-24592057805260505911557259249503389407265563524761963430736415205319479 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G019082F02AtanDown ^ 2)) * q11EdgeS002G019082F02AtanH3) = N3.frac (-24592057805260505911557259249503389407265563524761963430736415205319479) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-24592057805260505911557259249503389407265563524761963430736415205319479 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135924263698909290848356121260957208771679932241798849958209995423505125357 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G019082F02AtanDown ^ 2)) * q11EdgeS002G019082F02AtanH3)) = N3.frac (135924263698909290848356121260957208771679932241798849958209995423505125357) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135924263698909290848356121260957208771679932241798849958209995423505125357 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135924263698909290848356121260957208771679932241798849958209995423505125357 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G019082F02AtanDown ^ 2)) * q11EdgeS002G019082F02AtanH3)) = q11EdgeS002G019082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G019082F02AtanDown ^ 2) 2 3 q11EdgeS002G019082F02AtanH3 q11EdgeS002G019082F02AtanH2 q11EdgeS002G019082F02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_a9579396eeb5d7d8 : q11EdgeS002G019082F02AtanH1 = N3.frac (821730629208302973525060308817960868193527985956079490911986594895029270289638587872020380422320681) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G019082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G019082F02AtanH1_exact : hsum (-q11EdgeS002G019082F02AtanDown ^ 2) 1 5 = q11EdgeS002G019082F02AtanH1 := by
  have hBridge1 : q11EdgeS002G019082F02AtanDown = N3.frac (39130485657) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (39130485657 : Int) * (39130485657 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1531194907752682721649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G019082F02AtanDown * q11EdgeS002G019082F02AtanDown) = N3.frac (1531194907752682721649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082F02AtanDown ^ 2) = (q11EdgeS002G019082F02AtanDown * q11EdgeS002G019082F02AtanDown) := pow_two q11EdgeS002G019082F02AtanDown
  have hBridge8 : (q11EdgeS002G019082F02AtanDown ^ 2) = N3.frac (1531194907752682721649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G019082F02AtanDown ^ 2)) = N3.frac (-1531194907752682721649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1531194907752682721649) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G019082F02AtanH1 = N3.frac (821730629208302973525060308817960868193527985956079490911986594895029270289638587872020380422320681) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a9579396eeb5d7d8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G019082F02AtanH2 = N3.frac (135924263698909290848356121260957208771679932241798849958209995423505125357) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d53cf2bcb6956e13
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-1531194907752682721649 : Int) * (135924263698909290848356121260957208771679932241798849958209995423505125357 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-208126540415802732341016019105565309504418383743941839208141372175108045302674628940007682753693 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G019082F02AtanDown ^ 2)) * q11EdgeS002G019082F02AtanH2) = N3.frac (-208126540415802732341016019105565309504418383743941839208141372175108045302674628940007682753693) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-208126540415802732341016019105565309504418383743941839208141372175108045302674628940007682753693 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (821730629208302973525060308817960868193527985956079490911986594895029270289638587872020380422320681 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G019082F02AtanDown ^ 2)) * q11EdgeS002G019082F02AtanH2)) = N3.frac (821730629208302973525060308817960868193527985956079490911986594895029270289638587872020380422320681) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (821730629208302973525060308817960868193527985956079490911986594895029270289638587872020380422320681 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (821730629208302973525060308817960868193527985956079490911986594895029270289638587872020380422320681 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G019082F02AtanDown ^ 2)) * q11EdgeS002G019082F02AtanH2)) = q11EdgeS002G019082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G019082F02AtanDown ^ 2) 1 4 q11EdgeS002G019082F02AtanH2 q11EdgeS002G019082F02AtanH1 q11EdgeS002G019082F02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_2ec2b68e0043a67d : q11EdgeS002G019082F02AtanH0 = N3.frac (993746793145130419883652421581829127998186331718309652424907766261498345993268388045332316612470750009789174425106538575437) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G019082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G019082F02AtanH0_exact : hsum (-q11EdgeS002G019082F02AtanDown ^ 2) 0 6 = q11EdgeS002G019082F02AtanH0 := by
  have hBridge1 : q11EdgeS002G019082F02AtanDown = N3.frac (39130485657) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (39130485657 : Int) * (39130485657 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1531194907752682721649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G019082F02AtanDown * q11EdgeS002G019082F02AtanDown) = N3.frac (1531194907752682721649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082F02AtanDown ^ 2) = (q11EdgeS002G019082F02AtanDown * q11EdgeS002G019082F02AtanDown) := pow_two q11EdgeS002G019082F02AtanDown
  have hBridge8 : (q11EdgeS002G019082F02AtanDown ^ 2) = N3.frac (1531194907752682721649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G019082F02AtanDown ^ 2)) = N3.frac (-1531194907752682721649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1531194907752682721649) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G019082F02AtanH0 = N3.frac (993746793145130419883652421581829127998186331718309652424907766261498345993268388045332316612470750009789174425106538575437) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2ec2b68e0043a67d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G019082F02AtanH1 = N3.frac (821730629208302973525060308817960868193527985956079490911986594895029270289638587872020380422320681) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a9579396eeb5d7d8
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-1531194907752682721649 : Int) * (821730629208302973525060308817960868193527985956079490911986594895029270289638587872020380422320681 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-419409918329387133876459639330443618750398520941400014896086006650988483215471887081144400382315093033546784401246374323 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G019082F02AtanDown ^ 2)) * q11EdgeS002G019082F02AtanH1) = N3.frac (-419409918329387133876459639330443618750398520941400014896086006650988483215471887081144400382315093033546784401246374323) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-419409918329387133876459639330443618750398520941400014896086006650988483215471887081144400382315093033546784401246374323 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (993746793145130419883652421581829127998186331718309652424907766261498345993268388045332316612470750009789174425106538575437 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G019082F02AtanDown ^ 2)) * q11EdgeS002G019082F02AtanH1)) = N3.frac (993746793145130419883652421581829127998186331718309652424907766261498345993268388045332316612470750009789174425106538575437) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (993746793145130419883652421581829127998186331718309652424907766261498345993268388045332316612470750009789174425106538575437 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (993746793145130419883652421581829127998186331718309652424907766261498345993268388045332316612470750009789174425106538575437 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G019082F02AtanDown ^ 2)) * q11EdgeS002G019082F02AtanH1)) = q11EdgeS002G019082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G019082F02AtanDown ^ 2) 0 5 q11EdgeS002G019082F02AtanH1 q11EdgeS002G019082F02AtanH0 q11EdgeS002G019082F02AtanH1_exact hBridge33
theorem q11EdgeS002G019082F02AtanP0_exact : (q11EdgeS002G019082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G019082F02AtanP0 := by
  have hBridge1 : q11EdgeS002G019082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G019082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_0fdc2c4f58957508 : q11EdgeS002G019082F02AtanP1 = N3.frac (1531194907752682721649) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G019082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G019082F02AtanP1_exact : (q11EdgeS002G019082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G019082F02AtanP1 := by
  have hBridge1 : q11EdgeS002G019082F02AtanP1 = N3.frac (1531194907752682721649) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0fdc2c4f58957508
  have hBridge2 : q11EdgeS002G019082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G019082F02AtanDown = N3.frac (39130485657) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (39130485657 : Int) * (39130485657 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1531194907752682721649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G019082F02AtanDown * q11EdgeS002G019082F02AtanDown) = N3.frac (1531194907752682721649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G019082F02AtanDown ^ 2) = (q11EdgeS002G019082F02AtanDown * q11EdgeS002G019082F02AtanDown) := pow_two q11EdgeS002G019082F02AtanDown
  have hBridge10 : (q11EdgeS002G019082F02AtanDown ^ 2) = N3.frac (1531194907752682721649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1531194907752682721649 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1531194907752682721649 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G019082F02AtanP0 * (q11EdgeS002G019082F02AtanDown ^ 2)) = N3.frac (1531194907752682721649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1531194907752682721649 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (1531194907752682721649 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G019082F02AtanP0 * (q11EdgeS002G019082F02AtanDown ^ 2)) = q11EdgeS002G019082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G019082F02AtanDown ^ 2) 0 q11EdgeS002G019082F02AtanP0 q11EdgeS002G019082F02AtanP1 q11EdgeS002G019082F02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_e1af708bc90059f7 : q11EdgeS002G019082F02AtanP2 = N3.frac (2344557845527746549518226162754946013279201) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G019082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G019082F02AtanP2_exact : (q11EdgeS002G019082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G019082F02AtanP2 := by
  have hBridge1 : q11EdgeS002G019082F02AtanP2 = N3.frac (2344557845527746549518226162754946013279201) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e1af708bc90059f7
  have hBridge2 : q11EdgeS002G019082F02AtanP1 = N3.frac (1531194907752682721649) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0fdc2c4f58957508
  have hBridge3 : q11EdgeS002G019082F02AtanDown = N3.frac (39130485657) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (39130485657 : Int) * (39130485657 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1531194907752682721649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G019082F02AtanDown * q11EdgeS002G019082F02AtanDown) = N3.frac (1531194907752682721649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G019082F02AtanDown ^ 2) = (q11EdgeS002G019082F02AtanDown * q11EdgeS002G019082F02AtanDown) := pow_two q11EdgeS002G019082F02AtanDown
  have hBridge10 : (q11EdgeS002G019082F02AtanDown ^ 2) = N3.frac (1531194907752682721649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1531194907752682721649 : Int) * (1531194907752682721649 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (2344557845527746549518226162754946013279201 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G019082F02AtanP1 * (q11EdgeS002G019082F02AtanDown ^ 2)) = N3.frac (2344557845527746549518226162754946013279201) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2344557845527746549518226162754946013279201 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (2344557845527746549518226162754946013279201 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G019082F02AtanP1 * (q11EdgeS002G019082F02AtanDown ^ 2)) = q11EdgeS002G019082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G019082F02AtanDown ^ 2) 1 q11EdgeS002G019082F02AtanP1 q11EdgeS002G019082F02AtanP2 q11EdgeS002G019082F02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_2cf786f86613127a : q11EdgeS002G019082F02AtanP3 = N3.frac (3589975034003686424044471199721773642506177341340358104004122449) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G019082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G019082F02AtanP3_exact : (q11EdgeS002G019082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G019082F02AtanP3 := by
  have hBridge1 : q11EdgeS002G019082F02AtanP3 = N3.frac (3589975034003686424044471199721773642506177341340358104004122449) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2cf786f86613127a
  have hBridge2 : q11EdgeS002G019082F02AtanP2 = N3.frac (2344557845527746549518226162754946013279201) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e1af708bc90059f7
  have hBridge3 : q11EdgeS002G019082F02AtanDown = N3.frac (39130485657) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (39130485657 : Int) * (39130485657 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1531194907752682721649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G019082F02AtanDown * q11EdgeS002G019082F02AtanDown) = N3.frac (1531194907752682721649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G019082F02AtanDown ^ 2) = (q11EdgeS002G019082F02AtanDown * q11EdgeS002G019082F02AtanDown) := pow_two q11EdgeS002G019082F02AtanDown
  have hBridge10 : (q11EdgeS002G019082F02AtanDown ^ 2) = N3.frac (1531194907752682721649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2344557845527746549518226162754946013279201 : Int) * (1531194907752682721649 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (3589975034003686424044471199721773642506177341340358104004122449 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G019082F02AtanP2 * (q11EdgeS002G019082F02AtanDown ^ 2)) = N3.frac (3589975034003686424044471199721773642506177341340358104004122449) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3589975034003686424044471199721773642506177341340358104004122449 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (3589975034003686424044471199721773642506177341340358104004122449 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G019082F02AtanP2 * (q11EdgeS002G019082F02AtanDown ^ 2)) = q11EdgeS002G019082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G019082F02AtanDown ^ 2) 2 q11EdgeS002G019082F02AtanP2 q11EdgeS002G019082F02AtanP3 q11EdgeS002G019082F02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_4156bf22862c3fff : q11EdgeS002G019082F02AtanP4 = N3.frac (5496951491025708650967792661271104515229878297906218796982404220279283532629179198401) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G019082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G019082F02AtanP4_exact : (q11EdgeS002G019082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G019082F02AtanP4 := by
  have hBridge1 : q11EdgeS002G019082F02AtanP4 = N3.frac (5496951491025708650967792661271104515229878297906218796982404220279283532629179198401) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4156bf22862c3fff
  have hBridge2 : q11EdgeS002G019082F02AtanP3 = N3.frac (3589975034003686424044471199721773642506177341340358104004122449) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2cf786f86613127a
  have hBridge3 : q11EdgeS002G019082F02AtanDown = N3.frac (39130485657) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (39130485657 : Int) * (39130485657 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1531194907752682721649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G019082F02AtanDown * q11EdgeS002G019082F02AtanDown) = N3.frac (1531194907752682721649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G019082F02AtanDown ^ 2) = (q11EdgeS002G019082F02AtanDown * q11EdgeS002G019082F02AtanDown) := pow_two q11EdgeS002G019082F02AtanDown
  have hBridge10 : (q11EdgeS002G019082F02AtanDown ^ 2) = N3.frac (1531194907752682721649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3589975034003686424044471199721773642506177341340358104004122449 : Int) * (1531194907752682721649 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (5496951491025708650967792661271104515229878297906218796982404220279283532629179198401 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G019082F02AtanP3 * (q11EdgeS002G019082F02AtanDown ^ 2)) = N3.frac (5496951491025708650967792661271104515229878297906218796982404220279283532629179198401) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5496951491025708650967792661271104515229878297906218796982404220279283532629179198401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (5496951491025708650967792661271104515229878297906218796982404220279283532629179198401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G019082F02AtanP3 * (q11EdgeS002G019082F02AtanDown ^ 2)) = q11EdgeS002G019082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G019082F02AtanDown ^ 2) 3 q11EdgeS002G019082F02AtanP3 q11EdgeS002G019082F02AtanP4 q11EdgeS002G019082F02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_f54f96ab572b45b3 : q11EdgeS002G019082F02AtanP5 = N3.frac (8416904131222081701465483730009653758112157286347388553718216692982143659654042356413031639432400828883249) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G019082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G019082F02AtanP5_exact : (q11EdgeS002G019082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G019082F02AtanP5 := by
  have hBridge1 : q11EdgeS002G019082F02AtanP5 = N3.frac (8416904131222081701465483730009653758112157286347388553718216692982143659654042356413031639432400828883249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f54f96ab572b45b3
  have hBridge2 : q11EdgeS002G019082F02AtanP4 = N3.frac (5496951491025708650967792661271104515229878297906218796982404220279283532629179198401) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4156bf22862c3fff
  have hBridge3 : q11EdgeS002G019082F02AtanDown = N3.frac (39130485657) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (39130485657 : Int) * (39130485657 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1531194907752682721649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G019082F02AtanDown * q11EdgeS002G019082F02AtanDown) = N3.frac (1531194907752682721649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G019082F02AtanDown ^ 2) = (q11EdgeS002G019082F02AtanDown * q11EdgeS002G019082F02AtanDown) := pow_two q11EdgeS002G019082F02AtanDown
  have hBridge10 : (q11EdgeS002G019082F02AtanDown ^ 2) = N3.frac (1531194907752682721649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5496951491025708650967792661271104515229878297906218796982404220279283532629179198401 : Int) * (1531194907752682721649 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (8416904131222081701465483730009653758112157286347388553718216692982143659654042356413031639432400828883249 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G019082F02AtanP4 * (q11EdgeS002G019082F02AtanDown ^ 2)) = N3.frac (8416904131222081701465483730009653758112157286347388553718216692982143659654042356413031639432400828883249) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8416904131222081701465483730009653758112157286347388553718216692982143659654042356413031639432400828883249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (8416904131222081701465483730009653758112157286347388553718216692982143659654042356413031639432400828883249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G019082F02AtanP4 * (q11EdgeS002G019082F02AtanDown ^ 2)) = q11EdgeS002G019082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G019082F02AtanDown ^ 2) 4 q11EdgeS002G019082F02AtanP4 q11EdgeS002G019082F02AtanP5 q11EdgeS002G019082F02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_254e530fb4bcef78 : q11EdgeS002G019082F02AtanP6 = N3.frac (12887920744769769496568791415188625900990739659338061644686147960112978192709155166008626589318438463507737251850970386585757601) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G019082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G019082F02AtanP6_exact : (q11EdgeS002G019082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G019082F02AtanP6 := by
  have hBridge1 : q11EdgeS002G019082F02AtanP6 = N3.frac (12887920744769769496568791415188625900990739659338061644686147960112978192709155166008626589318438463507737251850970386585757601) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_254e530fb4bcef78
  have hBridge2 : q11EdgeS002G019082F02AtanP5 = N3.frac (8416904131222081701465483730009653758112157286347388553718216692982143659654042356413031639432400828883249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f54f96ab572b45b3
  have hBridge3 : q11EdgeS002G019082F02AtanDown = N3.frac (39130485657) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (39130485657 : Int) * (39130485657 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1531194907752682721649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G019082F02AtanDown * q11EdgeS002G019082F02AtanDown) = N3.frac (1531194907752682721649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G019082F02AtanDown ^ 2) = (q11EdgeS002G019082F02AtanDown * q11EdgeS002G019082F02AtanDown) := pow_two q11EdgeS002G019082F02AtanDown
  have hBridge10 : (q11EdgeS002G019082F02AtanDown ^ 2) = N3.frac (1531194907752682721649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8416904131222081701465483730009653758112157286347388553718216692982143659654042356413031639432400828883249 : Int) * (1531194907752682721649 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (12887920744769769496568791415188625900990739659338061644686147960112978192709155166008626589318438463507737251850970386585757601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G019082F02AtanP5 * (q11EdgeS002G019082F02AtanDown ^ 2)) = N3.frac (12887920744769769496568791415188625900990739659338061644686147960112978192709155166008626589318438463507737251850970386585757601) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12887920744769769496568791415188625900990739659338061644686147960112978192709155166008626589318438463507737251850970386585757601 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (12887920744769769496568791415188625900990739659338061644686147960112978192709155166008626589318438463507737251850970386585757601 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G019082F02AtanP5 * (q11EdgeS002G019082F02AtanDown ^ 2)) = q11EdgeS002G019082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G019082F02AtanDown ^ 2) 5 q11EdgeS002G019082F02AtanP5 q11EdgeS002G019082F02AtanP6 q11EdgeS002G019082F02AtanP5_exact hBridge19
def q11EdgeS002G019082F02AtanSeries : QI := ⟨((611130534969727306220564535902516825903369689720850530495202634628693125494073377377843919744839652693346996131049906640879922456405000568058027481116675557447 : Rat) / (5005 * 2 ^ 520)), ((611130534985351658103215237366441711789049013534236972680798582292496003299209683055867986650948505950167546299232209421626068044397542614978679764009764108217 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS002G019082F02AtanShifted : QI := ⟨((611130534969727306220564535902516825903369689720850530495202634628693125494073377377843919744839652693346996131049906640879922456405000568058027481116675557447 : Rat) / (5005 * 2 ^ 520)), ((611130534985351658103215237366441711789049013534236972680798582292496003299209683055867986650948505950167546299232209421626068044397542614978679764009764108217 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS002G019082F02AtanPositive : QI := ⟨((503040787395379332151422327641440296422388136760302025412475173036995353743173578163474197434944649253788902448616363055861516498776462413366496467985351477152581600465874923 : Rat) / (95462799072265625 * 2 ^ 520)), ((503040787395677343015080211899449427662172193568046859832043802432610854894071262827458175248443566349144967772864843907986676061541172768803014968461035510669939093465763861 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS002G019082F02AtanValue : QI := ⟨((1687994848539 : Rat) / 1099511627776), ((1687994848541 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_bece1adb4c09a669 : q11EdgeS002G019082F02AtanSeries.lo = N3.frac (611130534969727306220564535902516825903369689720850530495202634628693125494073377377843919744839652693346996131049906640879922456405000568058027481116675557447) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G019082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_48822588c2101bfa : q11EdgeS002G019082F02AtanSeries.hi = N3.frac (611130534985351658103215237366441711789049013534236972680798582292496003299209683055867986650948505950167546299232209421626068044397542614978679764009764108217) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G019082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G019082F02AtanSeries_exact : atser q11EdgeS002G019082F02AtanRatio = q11EdgeS002G019082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G019082F02AtanRatio q11EdgeS002G019082F02AtanDown q11EdgeS002G019082F02AtanUp q11EdgeS002G019082F02AtanH0 q11EdgeS002G019082F02AtanP6 q11EdgeS002G019082F02AtanSeries
    q11EdgeS002G019082F02AtanDown_exact q11EdgeS002G019082F02AtanUp_exact q11EdgeS002G019082F02AtanH0_exact q11EdgeS002G019082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G019082F02AtanDown = N3.frac (39130485657) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G019082F02AtanUp = N3.frac (19565242829) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G019082F02AtanH0 = N3.frac (993746793145130419883652421581829127998186331718309652424907766261498345993268388045332316612470750009789174425106538575437) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2ec2b68e0043a67d
  have hBridge7 : q11EdgeS002G019082F02AtanP6 = N3.frac (12887920744769769496568791415188625900990739659338061644686147960112978192709155166008626589318438463507737251850970386585757601) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_254e530fb4bcef78
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (39130485657 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 39130485657 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G019082F02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (39130485657 : Int) * (993746793145130419883652421581829127998186331718309652424907766261498345993268388045332316612470750009789174425106538575437 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (38885794635855271814651648691481081944957847375316760018497508617243469539218812076959386481002869510590087899435502628423054741007109 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G019082F02AtanDown * q11EdgeS002G019082F02AtanH0) = N3.frac (38885794635855271814651648691481081944957847375316760018497508617243469539218812076959386481002869510590087899435502628423054741007109) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (39130485657 : Int) * (12887920744769769496568791415188625900990739659338061644686147960112978192709155166008626589318438463507737251850970386585757601 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (504310597851766223052681203185863257768256840329549087301573143019780701269359378196088016691593985701926630442078993413825733006409228857 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G019082F02AtanDown * q11EdgeS002G019082F02AtanP6) = N3.frac (504310597851766223052681203185863257768256840329549087301573143019780701269359378196088016691593985701926630442078993413825733006409228857) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (504310597851766223052681203185863257768256840329549087301573143019780701269359378196088016691593985701926630442078993413825733006409228857 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (504310597851766223052681203185863257768256840329549087301573143019780701269359378196088016691593985701926630442078993413825733006409228857 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G019082F02AtanDown * q11EdgeS002G019082F02AtanP6) / (13 : Rat)) = N3.frac (504310597851766223052681203185863257768256840329549087301573143019780701269359378196088016691593985701926630442078993413825733006409228857) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((38885794635855271814651648691481081944957847375316760018497508617243469539218812076959386481002869510590087899435502628423054741007109 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (504310597851766223052681203185863257768256840329549087301573143019780701269359378196088016691593985701926630442078993413825733006409228857 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (611130534969727306220564535902516825903369689720850530495202634628693125494073377377843919744839652693346996131049906640879922456405000568058027481116675557447 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G019082F02AtanDown * q11EdgeS002G019082F02AtanH0) - ((q11EdgeS002G019082F02AtanDown * q11EdgeS002G019082F02AtanP6) / (13 : Rat))) = N3.frac (611130534969727306220564535902516825903369689720850530495202634628693125494073377377843919744839652693346996131049906640879922456405000568058027481116675557447) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((38885794635855271814651648691481081944957847375316760018497508617243469539218812076959386481002869510590087899435502628423054741007109 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (504310597851766223052681203185863257768256840329549087301573143019780701269359378196088016691593985701926630442078993413825733006409228857 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (611130534969727306608883696248376817653934216173965238976760401682445922716284697503075059722246373904334768983577275631363427896805825496703841896051781777337 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G019082F02AtanDown * q11EdgeS002G019082F02AtanH0) + ((q11EdgeS002G019082F02AtanDown * q11EdgeS002G019082F02AtanP6) / (13 : Rat))) = N3.frac (611130534969727306608883696248376817653934216173965238976760401682445922716284697503075059722246373904334768983577275631363427896805825496703841896051781777337) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((19565242829 : Int) * 1099511627776 - (39130485657 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G019082F02AtanUp - q11EdgeS002G019082F02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((611130534969727306608883696248376817653934216173965238976760401682445922716284697503075059722246373904334768983577275631363427896805825496703841896051781777337 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (611130534985351658103215237366441711789049013534236972680798582292496003299209683055867986650948505950167546299232209421626068044397542614978679764009764108217 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G019082F02AtanDown * q11EdgeS002G019082F02AtanH0) + ((q11EdgeS002G019082F02AtanDown * q11EdgeS002G019082F02AtanP6) / (13 : Rat))) + (q11EdgeS002G019082F02AtanUp - q11EdgeS002G019082F02AtanDown)) = N3.frac (611130534985351658103215237366441711789049013534236972680798582292496003299209683055867986650948505950167546299232209421626068044397542614978679764009764108217) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G019082F02AtanSeries.lo = N3.frac (611130534969727306220564535902516825903369689720850530495202634628693125494073377377843919744839652693346996131049906640879922456405000568058027481116675557447) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bece1adb4c09a669
  have hBridge52 : q11EdgeS002G019082F02AtanSeries.hi = N3.frac (611130534985351658103215237366441711789049013534236972680798582292496003299209683055867986650948505950167546299232209421626068044397542614978679764009764108217) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_48822588c2101bfa
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (611130534969727306220564535902516825903369689720850530495202634628693125494073377377843919744839652693346996131049906640879922456405000568058027481116675557447 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (611130534969727306220564535902516825903369689720850530495202634628693125494073377377843919744839652693346996131049906640879922456405000568058027481116675557447 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G019082F02AtanDown * q11EdgeS002G019082F02AtanH0) - ((q11EdgeS002G019082F02AtanDown * q11EdgeS002G019082F02AtanP6) / (13 : Rat))) = q11EdgeS002G019082F02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (611130534985351658103215237366441711789049013534236972680798582292496003299209683055867986650948505950167546299232209421626068044397542614978679764009764108217 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (611130534985351658103215237366441711789049013534236972680798582292496003299209683055867986650948505950167546299232209421626068044397542614978679764009764108217 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G019082F02AtanDown * q11EdgeS002G019082F02AtanH0) + ((q11EdgeS002G019082F02AtanDown * q11EdgeS002G019082F02AtanP6) / (13 : Rat))) + (q11EdgeS002G019082F02AtanUp - q11EdgeS002G019082F02AtanDown)) = q11EdgeS002G019082F02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_411e0ae385544b24 : q11EdgeS002G019082F02AtanShifted.lo = N3.frac (611130534969727306220564535902516825903369689720850530495202634628693125494073377377843919744839652693346996131049906640879922456405000568058027481116675557447) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G019082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3a99946a27371d1c : q11EdgeS002G019082F02AtanShifted.hi = N3.frac (611130534985351658103215237366441711789049013534236972680798582292496003299209683055867986650948505950167546299232209421626068044397542614978679764009764108217) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G019082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G019082F02AtanShifted_exact : atanS q11EdgeS002G019082F02AtanReduced = q11EdgeS002G019082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G019082F02AtanReduced q11EdgeS002G019082F02AtanRatio q11EdgeS002G019082F02AtanIndex q11EdgeS002G019082F02AtanSeries q11EdgeS002G019082F02AtanShifted
    q11EdgeS002G019082F02AtanIndex_exact q11EdgeS002G019082F02AtanRatio_exact q11EdgeS002G019082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G019082F02AtanSeries.lo = N3.frac (611130534969727306220564535902516825903369689720850530495202634628693125494073377377843919744839652693346996131049906640879922456405000568058027481116675557447) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bece1adb4c09a669
  have hBridge5 : q11EdgeS002G019082F02AtanSeries.hi = N3.frac (611130534985351658103215237366441711789049013534236972680798582292496003299209683055867986650948505950167546299232209421626068044397542614978679764009764108217) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_48822588c2101bfa
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (611130534969727306220564535902516825903369689720850530495202634628693125494073377377843919744839652693346996131049906640879922456405000568058027481116675557447 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (611130534969727306220564535902516825903369689720850530495202634628693125494073377377843919744839652693346996131049906640879922456405000568058027481116675557447 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G019082F02AtanSeries.lo) = N3.frac (611130534969727306220564535902516825903369689720850530495202634628693125494073377377843919744839652693346996131049906640879922456405000568058027481116675557447) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (611130534985351658103215237366441711789049013534236972680798582292496003299209683055867986650948505950167546299232209421626068044397542614978679764009764108217 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (611130534985351658103215237366441711789049013534236972680798582292496003299209683055867986650948505950167546299232209421626068044397542614978679764009764108217 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G019082F02AtanSeries.hi) = N3.frac (611130534985351658103215237366441711789049013534236972680798582292496003299209683055867986650948505950167546299232209421626068044397542614978679764009764108217) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G019082F02AtanShifted.lo = N3.frac (611130534969727306220564535902516825903369689720850530495202634628693125494073377377843919744839652693346996131049906640879922456405000568058027481116675557447) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_411e0ae385544b24
  have hBridge17 : q11EdgeS002G019082F02AtanShifted.hi = N3.frac (611130534985351658103215237366441711789049013534236972680798582292496003299209683055867986650948505950167546299232209421626068044397542614978679764009764108217) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3a99946a27371d1c
  have hInt18 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (611130534969727306220564535902516825903369689720850530495202634628693125494073377377843919744839652693346996131049906640879922456405000568058027481116675557447 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (611130534969727306220564535902516825903369689720850530495202634628693125494073377377843919744839652693346996131049906640879922456405000568058027481116675557447 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G019082F02AtanSeries.lo) = q11EdgeS002G019082F02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (611130534985351658103215237366441711789049013534236972680798582292496003299209683055867986650948505950167546299232209421626068044397542614978679764009764108217 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (611130534985351658103215237366441711789049013534236972680798582292496003299209683055867986650948505950167546299232209421626068044397542614978679764009764108217 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G019082F02AtanSeries.hi) = q11EdgeS002G019082F02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G019082F02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_956778928c37042f : q11EdgeS002G019082F02AtanPositive.lo = N3.frac (503040787395379332151422327641440296422388136760302025412475173036995353743173578163474197434944649253788902448616363055861516498776462413366496467985351477152581600465874923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G019082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_23ea99402bd32482 : q11EdgeS002G019082F02AtanPositive.hi = N3.frac (503040787395677343015080211899449427662172193568046859832043802432610854894071262827458175248443566349144967772864843907986676061541172768803014968461035510669939093465763861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G019082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G019082F02AtanPositive_exact : atanP q11EdgeS002G019082F02AtanMagnitude = q11EdgeS002G019082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G019082F02AtanMagnitude q11EdgeS002G019082F02AtanReduced q11EdgeS002G019082F02AtanShifted q11EdgeS002G019082F02AtanPositive
    q11EdgeS002G019082F02AtanReduced_exact q11EdgeS002G019082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G019082F02AtanMagnitude = N3.frac (6150173367408819543221) (218878331675000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (218878331675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 218878331674999999999 rfl
  have hInt7 : (1 : Int) * 218878331675000000000 < (6150173367408819543221 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5931295035733819543220 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G019082F02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G019082F02AtanShifted.lo = N3.frac (611130534969727306220564535902516825903369689720850530495202634628693125494073377377843919744839652693346996131049906640879922456405000568058027481116675557447) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_411e0ae385544b24
  have hBridge24 : q11EdgeS002G019082F02AtanShifted.hi = N3.frac (611130534985351658103215237366441711789049013534236972680798582292496003299209683055867986650948505950167546299232209421626068044397542614978679764009764108217) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3a99946a27371d1c
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (611130534985351658103215237366441711789049013534236972680798582292496003299209683055867986650948505950167546299232209421626068044397542614978679764009764108217 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (503040787395379332151422327641440296422388136760302025412475173036995353743173578163474197434944649253788902448616363055861516498776462413366496467985351477152581600465874923 : Int) * 100000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G019082F02AtanShifted.hi) = N3.frac (503040787395379332151422327641440296422388136760302025412475173036995353743173578163474197434944649253788902448616363055861516498776462413366496467985351477152581600465874923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (611130534969727306220564535902516825903369689720850530495202634628693125494073377377843919744839652693346996131049906640879922456405000568058027481116675557447 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (503040787395677343015080211899449427662172193568046859832043802432610854894071262827458175248443566349144967772864843907986676061541172768803014968461035510669939093465763861 : Int) * 200000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G019082F02AtanShifted.lo) = N3.frac (503040787395677343015080211899449427662172193568046859832043802432610854894071262827458175248443566349144967772864843907986676061541172768803014968461035510669939093465763861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G019082F02AtanPositive.lo = N3.frac (503040787395379332151422327641440296422388136760302025412475173036995353743173578163474197434944649253788902448616363055861516498776462413366496467985351477152581600465874923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_956778928c37042f
  have hBridge46 : q11EdgeS002G019082F02AtanPositive.hi = N3.frac (503040787395677343015080211899449427662172193568046859832043802432610854894071262827458175248443566349144967772864843907986676061541172768803014968461035510669939093465763861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_23ea99402bd32482
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (503040787395379332151422327641440296422388136760302025412475173036995353743173578163474197434944649253788902448616363055861516498776462413366496467985351477152581600465874923 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (503040787395379332151422327641440296422388136760302025412475173036995353743173578163474197434944649253788902448616363055861516498776462413366496467985351477152581600465874923 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G019082F02AtanShifted.hi) = q11EdgeS002G019082F02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (503040787395677343015080211899449427662172193568046859832043802432610854894071262827458175248443566349144967772864843907986676061541172768803014968461035510669939093465763861 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (503040787395677343015080211899449427662172193568046859832043802432610854894071262827458175248443566349144967772864843907986676061541172768803014968461035510669939093465763861 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G019082F02AtanShifted.lo) = q11EdgeS002G019082F02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G019082F02AtanValue_exact : atanI q11EdgeS002G019082F02AtanArgument = q11EdgeS002G019082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G019082F02AtanArgument q11EdgeS002G019082F02AtanMagnitude q11EdgeS002G019082F02AtanPositive q11EdgeS002G019082F02AtanValue
    q11EdgeS002G019082F02AtanMagnitude_exact q11EdgeS002G019082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G019082F02AtanArgument = N3.frac (6150173367408819543221) (218878331675000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (218878331675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 218878331674999999999 rfl
  have hInt7 : (0 : Int) * 218878331675000000000 ≤ (6150173367408819543221 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6150173367408819543221 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G019082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G019082F02AtanPositive.lo = N3.frac (503040787395379332151422327641440296422388136760302025412475173036995353743173578163474197434944649253788902448616363055861516498776462413366496467985351477152581600465874923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_956778928c37042f
  have hBridge10 : q11EdgeS002G019082F02AtanPositive.hi = N3.frac (503040787395677343015080211899449427662172193568046859832043802432610854894071262827458175248443566349144967772864843907986676061541172768803014968461035510669939093465763861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_23ea99402bd32482
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1687994848539 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (503040787395379332151422327641440296422388136760302025412475173036995353743173578163474197434944649253788902448616363055861516498776462413366496467985351477152581600465874923 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 12496149929561718970085362432286286364597517779540793734016470501588003656431942769812454483063510203034530874626063210284773369830266705262421024802502648901416527748661248 rfl
  have hInt13 : (503040787395379332151422327641440296422388136760302025412475173036995353743173578163474197434944649253788902448616363055861516498776462413366496467985351477152581600465874923 : Int) * 1099511627776 < ((1687994848539 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 315170249920842082218234926220156388772288351029369991693260995444834989363675980174002881758759495927769226206542699897737874010412861139375764586894034951098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS002G019082F02AtanPositive.lo) = N3.frac (1687994848539) 1099511627776 := root129_rdn_cert (1687994848539 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1687994848541 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (503040787395677343015080211899449427662172193568046859832043802432610854894071262827458175248443566349144967772864843907986676061541172768803014968461035510669939093465763861 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 12496159874569839881590928306424882644088825286125862825221752396679679162899066729660799769461699051267199408759039841421247784757126352982217412829044927319828135344603135 rfl
  have hInt17 : (503040787395677343015080211899449427662172193568046859832043802432610854894071262827458175248443566349144967772864843907986676061541172768803014968461035510669939093465763861 : Int) * 1099511627776 ≤ (1687994848541 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 315170239975833961306729360346017792492797043522784922602055713549743313857208856214154536472361307079536557672409723266601399595486001491655968198867492672680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS002G019082F02AtanPositive.hi) = N3.frac (1687994848541) 1099511627776 := root129_rup_cert (1687994848541 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G019082F02AtanValue.lo = N3.frac (1687994848539) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G019082F02AtanValue.hi = N3.frac (1687994848541) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1687994848539 : Int) * 1099511627776 = (1687994848539 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G019082F02AtanPositive.lo) = q11EdgeS002G019082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1687994848541 : Int) * 1099511627776 = (1687994848541 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G019082F02AtanPositive.hi) = q11EdgeS002G019082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G019082F02 : EV := ⟨⟨((1728524722811 : Rat) / 549755813888), ((3457049445751 : Rat) / 1099511627776)⟩, ⟨((3492356533933 : Rat) / 2199023255552), ((3492356533985 : Rat) / 2199023255552)⟩, ⟨((1687994848539 : Rat) / 1099511627776), ((1687994848541 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G019082F02AtU_exact : edge q11EdgeS002G019082F02U q11EdgeS002G019082Y = q11EdgeS002G019082F02 := by
  refine q11Edge082_exact q11EdgeS002G019082F02U q11EdgeS002G019082Y q11EdgeS002G019082F02LogArgument q11EdgeS002G019082F02AtanArgument q11EdgeS002G019082F02LogValue q11EdgeS002G019082F02AtanValue q11EdgeS002G019082F02
    q11EdgeS002G019082F02LogArgument_exact q11EdgeS002G019082F02AtanArgument_exact q11EdgeS002G019082F02LogValue_exact q11EdgeS002G019082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G019082F02U = N3.frac (6150173367408819543221) (1257308437913362645000) := rfl
  have hBridge5 : q11EdgeS002G019082Y = N3.frac (43775666335000000) (251461687582672529) := rfl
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
  have hInt17 : 0 < (1257308437913362645000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1257308437913362644999 rfl
  have hInt18 : (0 : Int) * 1257308437913362645000 ≤ (6150173367408819543221 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6150173367408819543221 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G019082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (251461687582672529 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 251461687582672528 rfl
  have hInt22 : (0 : Int) * 251461687582672529 ≤ (43775666335000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 43775666335000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G019082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G019082F02LogValue.lo = N3.frac (3492356533933) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G019082F02LogValue.hi = N3.frac (3492356533985) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (3492356533933 : Int) * (2199023255552 : Int) = (3492356533933 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G019082F02LogValue.lo) = N3.frac (3492356533933) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (3492356533985 : Int) * (2199023255552 : Int) = (3492356533985 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G019082F02LogValue.hi) = N3.frac (3492356533985) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G019082F02AtanValue.lo = N3.frac (1687994848539) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G019082F02AtanValue.hi = N3.frac (1687994848541) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((3492356533933 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1293333278381 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G019082F02LogValue.lo) - (1 : Rat)) = N3.frac (1293333278381) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1257308437913362645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2764850494373242389331485655040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (6150173367408819543221 : Int) * (1293333278381 : Int) * (2764850494373242389331485655040000 : Int) = (7954223883882362998927238854405201 : Int) * 1257308437913362645000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G019082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G019082F02LogValue.lo) - (1 : Rat))) = N3.frac (7954223883882362998927238854405201) (2764850494373242389331485655040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (251461687582672529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4320078897458191233330446336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (43775666335000000 : Int) * (1687994848539 : Int) * (4320078897458191233330446336 : Int) = (1154579676013158222415078125 : Int) * 251461687582672529 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G019082Y * q11EdgeS002G019082F02AtanValue.lo) = N3.frac (1154579676013158222415078125) (4320078897458191233330446336) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2764850494373242389331485655040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4320078897458191233330446336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2764850494373242389331485655040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((7954223883882362998927238854405201 : Int) * 4320078897458191233330446336 + (1154579676013158222415078125 : Int) * 2764850494373242389331485655040000) * (2764850494373242389331485655040000 : Int) = (8693154876530784261272888854405201 : Int) * 2764850494373242389331485655040000 * 4320078897458191233330446336 := rfl
  have hBridge57 : ((q11EdgeS002G019082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G019082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G019082Y * q11EdgeS002G019082F02AtanValue.lo)) = N3.frac (8693154876530784261272888854405201) (2764850494373242389331485655040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((3492356533985 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1293333278433 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G019082F02LogValue.hi) - (1 : Rat)) = N3.frac (1293333278433) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1257308437913362645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2764850494373242389331485655040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (6150173367408819543221 : Int) * (1293333278433 : Int) * (2764850494373242389331485655040000 : Int) = (7954223884202172014032497470652693 : Int) * 1257308437913362645000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G019082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G019082F02LogValue.hi) - (1 : Rat))) = N3.frac (7954223884202172014032497470652693) (2764850494373242389331485655040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (251461687582672529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (116758889120491654954876928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (43775666335000000 : Int) * (1687994848541 : Int) * (116758889120491654954876928 : Int) = (31204856108500708432109375 : Int) * 251461687582672529 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G019082Y * q11EdgeS002G019082F02AtanValue.hi) = N3.frac (31204856108500708432109375) (116758889120491654954876928) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2764850494373242389331485655040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (116758889120491654954876928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2764850494373242389331485655040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((7954223884202172014032497470652693 : Int) * 116758889120491654954876928 + (31204856108500708432109375 : Int) * 2764850494373242389331485655040000) * (2764850494373242389331485655040000 : Int) = (8693154876851468789704847470652693 : Int) * 2764850494373242389331485655040000 * 116758889120491654954876928 := rfl
  have hBridge77 : ((q11EdgeS002G019082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G019082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G019082Y * q11EdgeS002G019082F02AtanValue.hi)) = N3.frac (8693154876851468789704847470652693) (2764850494373242389331485655040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2764850494373242389331485655040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (3457049445622 : Int) * 2764850494373242389331485655040000 ≤ (8693154876530784261272888854405201 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2504670496992531099312889555582976 rfl
  have hInt80 : (8693154876530784261272888854405201 : Int) * 1099511627776 < ((3457049445622 : Int)+1) * 2764850494373242389331485655040000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 260179997380711290018596099457023 rfl
  have hBridge81 : (rdn ((q11EdgeS002G019082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G019082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G019082Y * q11EdgeS002G019082F02AtanValue.lo))) = N3.frac (3457049445622) 1099511627776 := root129_rdn_cert (3457049445622 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2764850494373242389331485655040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((3457049445751 : Int)-1) * 2764850494373242389331485655040000 < (8693154876851468789704847470652693 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1200175076019276275031175508000767 rfl
  have hInt84 : (8693154876851468789704847470652693 : Int) * 1099511627776 ≤ (3457049445751 : Int) * 2764850494373242389331485655040000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1564675418353966114300310147039232 rfl
  have hBridge85 : (rup ((q11EdgeS002G019082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G019082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G019082Y * q11EdgeS002G019082F02AtanValue.hi))) = N3.frac (3457049445751) 1099511627776 := root129_rup_cert (3457049445751 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G019082F02.g.lo = N3.frac (1728524722811) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3457049445622 : Int) * 549755813888 = (1728524722811 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G019082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G019082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G019082Y * q11EdgeS002G019082F02AtanValue.lo))) = q11EdgeS002G019082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G019082F02.g.hi = N3.frac (3457049445751) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3457049445751 : Int) * 1099511627776 = (3457049445751 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G019082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G019082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G019082Y * q11EdgeS002G019082F02AtanValue.hi))) = q11EdgeS002G019082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G019082F02.l.lo = N3.frac (3492356533933) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3492356533933 : Int) * 2199023255552 = (3492356533933 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G019082F02LogValue.lo) = q11EdgeS002G019082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G019082F02.l.hi = N3.frac (3492356533985) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (3492356533985 : Int) * 2199023255552 = (3492356533985 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G019082F02LogValue.hi) = q11EdgeS002G019082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G019082F02.a.lo = N3.frac (1687994848539) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1687994848539 : Int) * 1099511627776 = (1687994848539 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G019082F02AtanValue.lo = q11EdgeS002G019082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G019082F02.a.hi = N3.frac (1687994848541) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1687994848541 : Int) * 1099511627776 = (1687994848541 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G019082F02AtanValue.hi = q11EdgeS002G019082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G019082F02_exact : edge (q11EdgeS002G019082X + frequencyEdge 2) q11EdgeS002G019082Y = q11EdgeS002G019082F02 := by
  rw [q11EdgeS002G019082F02U_exact]
  exact q11EdgeS002G019082F02AtU_exact

end Li2Lean.P0.Q11Data
end
