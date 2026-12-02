/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G008.Coordinates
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
def q11EdgeS003G008082F03U : Rat := ((118798502777490189 : Rat) / 20200162032805000)
def q11EdgeS003G008082F03LogArgument : Rat := ((14134077656497998160284749991255721 : Rat) / 408046546151576629896168025000000)
def q11EdgeS003G008082F03AtanArgument : Rat := ((118798502777490189 : Rat) / 4581854900000000)
theorem q11EdgeS003G008082F03U_exact : q11EdgeS003G008082X + frequencyEdge 3 = q11EdgeS003G008082F03U := by
  have hBridge1 : q11EdgeS003G008082X = N3.frac (48097935662672689) (20200162032805000) := rfl
  have hBridge2 : frequencyEdge 3 = N3.frac (7) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (20200162032805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (20200162032805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((48097935662672689 : Int) * 2 + (7 : Int) * 20200162032805000) * (20200162032805000 : Int) = (118798502777490189 : Int) * 20200162032805000 * 2 := rfl
  have hBridge7 : (q11EdgeS003G008082X + frequencyEdge 3) = N3.frac (118798502777490189) (20200162032805000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G008082F03U = N3.frac (118798502777490189) (20200162032805000) := rfl
  have hInt9 : (20200162032805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (20200162032805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (118798502777490189 : Int) * 20200162032805000 = (118798502777490189 : Int) * 20200162032805000 := rfl
  have hBridge12 : (q11EdgeS003G008082X + frequencyEdge 3) = q11EdgeS003G008082F03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G008082F03LogArgument_exact : q11EdgeS003G008082F03U ^ 2 + q11EdgeS003G008082Y ^ 2 = q11EdgeS003G008082F03LogArgument := by
  have hBridge1 : q11EdgeS003G008082F03U = N3.frac (118798502777490189) (20200162032805000) := rfl
  have hInt2 : (20200162032805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (20200162032805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (408046546151576629896168025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (118798502777490189 : Int) * (118798502777490189 : Int) * (408046546151576629896168025000000 : Int) = (14113084262173344150284749991255721 : Int) * 20200162032805000 * 20200162032805000 := rfl
  have hBridge6 : (q11EdgeS003G008082F03U * q11EdgeS003G008082F03U) = N3.frac (14113084262173344150284749991255721) (408046546151576629896168025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082F03U ^ 2) = (q11EdgeS003G008082F03U * q11EdgeS003G008082F03U) := pow_two q11EdgeS003G008082F03U
  have hBridge8 : (q11EdgeS003G008082F03U ^ 2) = N3.frac (14113084262173344150284749991255721) (408046546151576629896168025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G008082Y = N3.frac (916370980000) (4040032406561) := rfl
  have hInt10 : (4040032406561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (4040032406561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (16321861846063065195846721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (916370980000 : Int) * (916370980000 : Int) * (16321861846063065195846721 : Int) = (839735772986160400000000 : Int) * 4040032406561 * 4040032406561 := rfl
  have hBridge14 : (q11EdgeS003G008082Y * q11EdgeS003G008082Y) = N3.frac (839735772986160400000000) (16321861846063065195846721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G008082Y ^ 2) = (q11EdgeS003G008082Y * q11EdgeS003G008082Y) := pow_two q11EdgeS003G008082Y
  have hBridge16 : (q11EdgeS003G008082Y ^ 2) = N3.frac (839735772986160400000000) (16321861846063065195846721) := hBridge15.trans hBridge14
  have hInt17 : (408046546151576629896168025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (16321861846063065195846721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (408046546151576629896168025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((14113084262173344150284749991255721 : Int) * 16321861846063065195846721 + (839735772986160400000000 : Int) * 408046546151576629896168025000000) * (408046546151576629896168025000000 : Int) = (14134077656497998160284749991255721 : Int) * 408046546151576629896168025000000 * 16321861846063065195846721 := rfl
  have hBridge21 : ((q11EdgeS003G008082F03U ^ 2) + (q11EdgeS003G008082Y ^ 2)) = N3.frac (14134077656497998160284749991255721) (408046546151576629896168025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G008082F03LogArgument = N3.frac (14134077656497998160284749991255721) (408046546151576629896168025000000) := rfl
  have hInt23 : (408046546151576629896168025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (408046546151576629896168025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14134077656497998160284749991255721 : Int) * 408046546151576629896168025000000 = (14134077656497998160284749991255721 : Int) * 408046546151576629896168025000000 := rfl
  have hBridge26 : ((q11EdgeS003G008082F03U ^ 2) + (q11EdgeS003G008082Y ^ 2)) = q11EdgeS003G008082F03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G008082F03AtanArgument_exact : q11EdgeS003G008082F03U / q11EdgeS003G008082Y = q11EdgeS003G008082F03AtanArgument := by
  have hBridge1 : q11EdgeS003G008082F03U = N3.frac (118798502777490189) (20200162032805000) := rfl
  have hBridge2 : q11EdgeS003G008082Y = N3.frac (916370980000) (4040032406561) := rfl
  have hInt3 : (20200162032805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4040032406561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4581854900000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (916370980000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (118798502777490189 : Int) * 4040032406561 * (4581854900000000 : Int) = (118798502777490189 : Int) * 20200162032805000 * (916370980000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G008082F03U / q11EdgeS003G008082Y) = N3.frac (118798502777490189) (4581854900000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G008082F03AtanArgument = N3.frac (118798502777490189) (4581854900000000) := rfl
  have hInt10 : (4581854900000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (4581854900000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (118798502777490189 : Int) * 4581854900000000 = (118798502777490189 : Int) * 4581854900000000 := rfl
  have hBridge13 : (q11EdgeS003G008082F03U / q11EdgeS003G008082Y) = q11EdgeS003G008082F03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G008082F03LogK : Int := 5
def q11EdgeS003G008082F03LogDown : Rat := ((595083103791 : Rat) / 549755813888)
def q11EdgeS003G008082F03LogUp : Rat := ((1190166207583 : Rat) / 1099511627776)
def q11EdgeS003G008082F03LogY : Rat := ((45327289903 : Rat) / 1144838917679)
theorem q11EdgeS003G008082F03LogK_exact : logRed q11EdgeS003G008082F03LogArgument = q11EdgeS003G008082F03LogK := by
  have hBridge1 : q11EdgeS003G008082F03LogArgument = N3.frac (14134077656497998160284749991255721) (408046546151576629896168025000000) := rfl
  have hInt2 : (408046546151576629896168025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (81328275091475089412630951574681 : Int) * 14134077656497998160284749991255721 + (-2817080959643601812806218103823420 : Int) * 408046546151576629896168025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G008082F03LogArgument.num = (14134077656497998160284749991255721 : Int) ∧ q11EdgeS003G008082F03LogArgument.den = (408046546151576629896168025000000 : Nat) := N3.canonical hInt2 (81328275091475089412630951574681) (-2817080959643601812806218103823420) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 113 ≤ 14134077656497998160284749991255721 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (14134077656497998160284749991255721 : Nat) < 2 ^ (113 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 14134077656497998160284749991255721 = 113 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 108 ≤ 408046546151576629896168025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (408046546151576629896168025000000 : Nat) < 2 ^ (108 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 408046546151576629896168025000000 = 108 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (408046546151576629896168025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (13057489476850452156677376800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14134077656497998160284749991255721 : Int) * 1 * (13057489476850452156677376800000000 : Int) = (14134077656497998160284749991255721 : Int) * 408046546151576629896168025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS003G008082F03LogArgument / pow2z (5 : Int)) = N3.frac (14134077656497998160284749991255721) (13057489476850452156677376800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (13057489476850452156677376800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13057489476850452156677376799999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (14134077656497998160284749991255721 : Int) * 3 ≤ (4 : Int) * 13057489476850452156677376800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9827724937907814145855257226232837 rfl
  have hBridge42 : (q11EdgeS003G008082F03LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (13057489476850452156677376800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13057489476850452156677376799999999 rfl
  have hInt45 : (2 : Int) * 13057489476850452156677376800000000 ≤ (14134077656497998160284749991255721 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16287254015793090167499496373767163 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G008082F03LogArgument / pow2z (5 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (113 : Int) - 108 = 5 := rfl
  have he : (Nat.log2 q11EdgeS003G008082F03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G008082F03LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 14134077656497998160284749991255721 : Int) - (Nat.log2 408046546151576629896168025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G008082F03LogArgument (5) he hBridge42 hBridge46
theorem q11EdgeS003G008082F03LogDown_exact : rdn (q11EdgeS003G008082F03LogArgument / pow2z q11EdgeS003G008082F03LogK) = q11EdgeS003G008082F03LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G008082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS003G008082F03LogK]
  have hBridge8 : pow2z q11EdgeS003G008082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G008082F03LogArgument = N3.frac (14134077656497998160284749991255721) (408046546151576629896168025000000) := rfl
  have hInt10 : (408046546151576629896168025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (13057489476850452156677376800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14134077656497998160284749991255721 : Int) * 1 * (13057489476850452156677376800000000 : Int) = (14134077656497998160284749991255721 : Int) * 408046546151576629896168025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS003G008082F03LogArgument / pow2z q11EdgeS003G008082F03LogK) = N3.frac (14134077656497998160284749991255721) (13057489476850452156677376800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (13057489476850452156677376800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1190166207582 : Int) * 13057489476850452156677376800000000 ≤ (14134077656497998160284749991255721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3529515825492394602748665382506496 rfl
  have hInt18 : (14134077656497998160284749991255721 : Int) * 1099511627776 < ((1190166207582 : Int)+1) * 13057489476850452156677376800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9527973651358057553928711417493503 rfl
  have hBridge19 : (rdn (q11EdgeS003G008082F03LogArgument / pow2z q11EdgeS003G008082F03LogK)) = N3.frac (1190166207582) 1099511627776 := root129_rdn_cert (1190166207582 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G008082F03LogDown = N3.frac (595083103791) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1190166207582 : Int) * 549755813888 = (595083103791 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G008082F03LogArgument / pow2z q11EdgeS003G008082F03LogK)) = q11EdgeS003G008082F03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G008082F03LogUp_exact : rup (q11EdgeS003G008082F03LogArgument / pow2z q11EdgeS003G008082F03LogK) = q11EdgeS003G008082F03LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G008082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS003G008082F03LogK]
  have hBridge8 : pow2z q11EdgeS003G008082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G008082F03LogArgument = N3.frac (14134077656497998160284749991255721) (408046546151576629896168025000000) := rfl
  have hInt10 : (408046546151576629896168025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (13057489476850452156677376800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14134077656497998160284749991255721 : Int) * 1 * (13057489476850452156677376800000000 : Int) = (14134077656497998160284749991255721 : Int) * 408046546151576629896168025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS003G008082F03LogArgument / pow2z q11EdgeS003G008082F03LogK) = N3.frac (14134077656497998160284749991255721) (13057489476850452156677376800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (13057489476850452156677376800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1190166207583 : Int)-1) * 13057489476850452156677376800000000 < (14134077656497998160284749991255721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3529515825492394602748665382506495 rfl
  have hInt18 : (14134077656497998160284749991255721 : Int) * 1099511627776 ≤ (1190166207583 : Int) * 13057489476850452156677376800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9527973651358057553928711417493504 rfl
  have hBridge19 : (rup (q11EdgeS003G008082F03LogArgument / pow2z q11EdgeS003G008082F03LogK)) = N3.frac (1190166207583) 1099511627776 := root129_rup_cert (1190166207583 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G008082F03LogUp = N3.frac (1190166207583) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1190166207583 : Int) * 1099511627776 = (1190166207583 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G008082F03LogArgument / pow2z q11EdgeS003G008082F03LogK)) = q11EdgeS003G008082F03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G008082F03LogY_exact : logCoordinate q11EdgeS003G008082F03LogDown = q11EdgeS003G008082F03LogY := by
  have hBridge1 : q11EdgeS003G008082F03LogDown = N3.frac (595083103791) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((595083103791 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (45327289903 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS003G008082F03LogDown - (1 : Rat)) = N3.frac (45327289903) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((595083103791 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1144838917679 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS003G008082F03LogDown + (1 : Rat)) = N3.frac (1144838917679) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1144838917679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1144838917679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (45327289903 : Int) * 549755813888 * (1144838917679 : Int) = (45327289903 : Int) * 549755813888 * (1144838917679 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G008082F03LogDown - (1 : Rat)) / (q11EdgeS003G008082F03LogDown + (1 : Rat))) = N3.frac (45327289903) (1144838917679) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G008082F03LogDown = ((q11EdgeS003G008082F03LogDown - (1 : Rat)) / (q11EdgeS003G008082F03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G008082F03LogDown = N3.frac (45327289903) (1144838917679) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G008082F03LogY = N3.frac (45327289903) (1144838917679) := rfl
  have hInt23 : (1144838917679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1144838917679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (45327289903 : Int) * 1144838917679 = (45327289903 : Int) * 1144838917679 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G008082F03LogDown = q11EdgeS003G008082F03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G008082F03LogH0 : Rat := ((1915473413448113243168127663267298841597330717418897083300341038146261108088904944366727449778493660593691184186418741287604 : Rat) / 1914472106411826451610371918333284969050739968777415456771508706895601796595335196988570647196238204833914468582245029644495)
def q11EdgeS003G008082F03LogH1 : Rat := ((487357620070917274026804555231174000454732930799053661224762011127174524030195287574793670884719301 : Rat) / 1460697460704913330860882161741084057755257180301337250754791055629314607604406951502321006863011695)
def q11EdgeS003G008082F03LogH2 : Rat := ((223145484350346422528782844072907157733165850775095174954457276942689087904 : Rat) / 1114478014364347337354582960746741854147161366904284232575574715675054010895)
def q11EdgeS003G008082F03LogH3 : Rat := ((170271747675335589400530412882829800066973622972335 : Rat) / 1190448939004066193972730878878869696698004675186933)
def q11EdgeS003G008082F03LogH4 : Rat := ((14435708690646220977962132 : Rat) / 129754958595809989735957059)
def q11EdgeS003G008082F03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G008082F03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G008082F03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G008082F03LogP1 : Rat := ((2054563209950605749409 : Rat) / 1310656147432424138747041)
def q11EdgeS003G008082F03LogP2 : Rat := ((4221229983682536879902861077771446503849281 : Rat) / 1717819536802404320306970965193174165509386255681)
def q11EdgeS003G008082F03LogP3 : Rat := ((8672783825214536101300348676493641583478552959116327768190824929 : Rat) / 2251470736089590580514309011609579503327598721018756025405201445808189921)
def q11EdgeS003G008082F03LogP4 : Rat := ((17818782575140470573364311210372582212858776610244563452489620686972552724749964216961 : Rat) / 2950903961020026931032085175234513247990418546063307577282406172988514358796781720206709104773761)
def q11EdgeS003G008082F03LogP5 : Rat := ((36609815124992526010378887049295659569378777504719293457615648065341060661017673090559269024459145273526049 : Rat) / 3867620416993588791132064481481383775860080745004879710649512539183033932515828680784991206457046878452352461782313191201)
def q11EdgeS003G008082F03LogP6 : Rat := ((75217179278902881083518476675469578350161484437153339228945466369199485178602871599498033412431548056500088122175071097527855041 : Rat) / 5069120475467802836506463609916995903578177964990800179829788466534317005561191204546489750708558742022806746948799404411095523300442638405986241)
theorem q11EdgeS003G008082F03LogH6_exact : hsum (q11EdgeS003G008082F03LogY ^ 2) 6 0 = q11EdgeS003G008082F03LogH6 := by
  have hBridge1 : q11EdgeS003G008082F03LogY = N3.frac (45327289903) (1144838917679) := rfl
  have hInt2 : (1144838917679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1144838917679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1310656147432424138747041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (45327289903 : Int) * (45327289903 : Int) * (1310656147432424138747041 : Int) = (2054563209950605749409 : Int) * 1144838917679 * 1144838917679 := rfl
  have hBridge6 : (q11EdgeS003G008082F03LogY * q11EdgeS003G008082F03LogY) = N3.frac (2054563209950605749409) (1310656147432424138747041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082F03LogY ^ 2) = (q11EdgeS003G008082F03LogY * q11EdgeS003G008082F03LogY) := pow_two q11EdgeS003G008082F03LogY
  have hBridge8 : (q11EdgeS003G008082F03LogY ^ 2) = N3.frac (2054563209950605749409) (1310656147432424138747041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G008082F03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G008082F03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G008082F03LogH5_exact : hsum (q11EdgeS003G008082F03LogY ^ 2) 5 1 = q11EdgeS003G008082F03LogH5 := by
  have hBridge1 : q11EdgeS003G008082F03LogY = N3.frac (45327289903) (1144838917679) := rfl
  have hInt2 : (1144838917679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1144838917679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1310656147432424138747041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (45327289903 : Int) * (45327289903 : Int) * (1310656147432424138747041 : Int) = (2054563209950605749409 : Int) * 1144838917679 * 1144838917679 := rfl
  have hBridge6 : (q11EdgeS003G008082F03LogY * q11EdgeS003G008082F03LogY) = N3.frac (2054563209950605749409) (1310656147432424138747041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082F03LogY ^ 2) = (q11EdgeS003G008082F03LogY * q11EdgeS003G008082F03LogY) := pow_two q11EdgeS003G008082F03LogY
  have hBridge8 : (q11EdgeS003G008082F03LogY ^ 2) = N3.frac (2054563209950605749409) (1310656147432424138747041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G008082F03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G008082F03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1310656147432424138747041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2054563209950605749409 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1310656147432424138747041 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G008082F03LogY ^ 2) * q11EdgeS003G008082F03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G008082F03LogY ^ 2) * q11EdgeS003G008082F03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G008082F03LogY ^ 2) * q11EdgeS003G008082F03LogH6)) = q11EdgeS003G008082F03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G008082F03LogY ^ 2) 5 0 q11EdgeS003G008082F03LogH6 q11EdgeS003G008082F03LogH5 q11EdgeS003G008082F03LogH6_exact hBridge32
theorem q11EdgeS003G008082F03LogH4_exact : hsum (q11EdgeS003G008082F03LogY ^ 2) 4 2 = q11EdgeS003G008082F03LogH4 := by
  have hBridge1 : q11EdgeS003G008082F03LogY = N3.frac (45327289903) (1144838917679) := rfl
  have hInt2 : (1144838917679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1144838917679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1310656147432424138747041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (45327289903 : Int) * (45327289903 : Int) * (1310656147432424138747041 : Int) = (2054563209950605749409 : Int) * 1144838917679 * 1144838917679 := rfl
  have hBridge6 : (q11EdgeS003G008082F03LogY * q11EdgeS003G008082F03LogY) = N3.frac (2054563209950605749409) (1310656147432424138747041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082F03LogY ^ 2) = (q11EdgeS003G008082F03LogY * q11EdgeS003G008082F03LogY) := pow_two q11EdgeS003G008082F03LogY
  have hBridge8 : (q11EdgeS003G008082F03LogY ^ 2) = N3.frac (2054563209950605749409) (1310656147432424138747041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G008082F03LogH4 = N3.frac (14435708690646220977962132) (129754958595809989735957059) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G008082F03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1310656147432424138747041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14417217621756665526217451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2054563209950605749409 : Int) * (1 : Int) * (14417217621756665526217451 : Int) = (2054563209950605749409 : Int) * 1310656147432424138747041 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G008082F03LogY ^ 2) * q11EdgeS003G008082F03LogH5) = N3.frac (2054563209950605749409) (14417217621756665526217451) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14417217621756665526217451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (129754958595809989735957059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 14417217621756665526217451 + (2054563209950605749409 : Int) * 9) * (129754958595809989735957059 : Int) = (14435708690646220977962132 : Int) * 9 * 14417217621756665526217451 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G008082F03LogY ^ 2) * q11EdgeS003G008082F03LogH5)) = N3.frac (14435708690646220977962132) (129754958595809989735957059) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (129754958595809989735957059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (129754958595809989735957059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (14435708690646220977962132 : Int) * 129754958595809989735957059 = (14435708690646220977962132 : Int) * 129754958595809989735957059 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G008082F03LogY ^ 2) * q11EdgeS003G008082F03LogH5)) = q11EdgeS003G008082F03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G008082F03LogY ^ 2) 4 1 q11EdgeS003G008082F03LogH5 q11EdgeS003G008082F03LogH4 q11EdgeS003G008082F03LogH5_exact hBridge32
theorem q11EdgeS003G008082F03LogH3_exact : hsum (q11EdgeS003G008082F03LogY ^ 2) 3 3 = q11EdgeS003G008082F03LogH3 := by
  have hBridge1 : q11EdgeS003G008082F03LogY = N3.frac (45327289903) (1144838917679) := rfl
  have hInt2 : (1144838917679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1144838917679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1310656147432424138747041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (45327289903 : Int) * (45327289903 : Int) * (1310656147432424138747041 : Int) = (2054563209950605749409 : Int) * 1144838917679 * 1144838917679 := rfl
  have hBridge6 : (q11EdgeS003G008082F03LogY * q11EdgeS003G008082F03LogY) = N3.frac (2054563209950605749409) (1310656147432424138747041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082F03LogY ^ 2) = (q11EdgeS003G008082F03LogY * q11EdgeS003G008082F03LogY) := pow_two q11EdgeS003G008082F03LogY
  have hBridge8 : (q11EdgeS003G008082F03LogY ^ 2) = N3.frac (2054563209950605749409) (1310656147432424138747041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G008082F03LogH3 = N3.frac (170271747675335589400530412882829800066973622972335) (1190448939004066193972730878878869696698004675186933) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G008082F03LogH4 = N3.frac (14435708690646220977962132) (129754958595809989735957059) := rfl
  have hInt19 : (1310656147432424138747041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (129754958595809989735957059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (170064134143438027710390125554124242385429239312419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2054563209950605749409 : Int) * (14435708690646220977962132 : Int) * (170064134143438027710390125554124242385429239312419 : Int) = (29659075985365955734326761243651097363483379988 : Int) * 1310656147432424138747041 * 129754958595809989735957059 := rfl
  have hBridge23 : ((q11EdgeS003G008082F03LogY ^ 2) * q11EdgeS003G008082F03LogH4) = N3.frac (29659075985365955734326761243651097363483379988) (170064134143438027710390125554124242385429239312419) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (170064134143438027710390125554124242385429239312419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1190448939004066193972730878878869696698004675186933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 170064134143438027710390125554124242385429239312419 + (29659075985365955734326761243651097363483379988 : Int) * 7) * (1190448939004066193972730878878869696698004675186933 : Int) = (170271747675335589400530412882829800066973622972335 : Int) * 7 * 170064134143438027710390125554124242385429239312419 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G008082F03LogY ^ 2) * q11EdgeS003G008082F03LogH4)) = N3.frac (170271747675335589400530412882829800066973622972335) (1190448939004066193972730878878869696698004675186933) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1190448939004066193972730878878869696698004675186933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1190448939004066193972730878878869696698004675186933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (170271747675335589400530412882829800066973622972335 : Int) * 1190448939004066193972730878878869696698004675186933 = (170271747675335589400530412882829800066973622972335 : Int) * 1190448939004066193972730878878869696698004675186933 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G008082F03LogY ^ 2) * q11EdgeS003G008082F03LogH4)) = q11EdgeS003G008082F03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G008082F03LogY ^ 2) 3 2 q11EdgeS003G008082F03LogH4 q11EdgeS003G008082F03LogH3 q11EdgeS003G008082F03LogH4_exact hBridge32
theorem q11EdgeS003G008082F03LogH2_exact : hsum (q11EdgeS003G008082F03LogY ^ 2) 2 4 = q11EdgeS003G008082F03LogH2 := by
  have hBridge1 : q11EdgeS003G008082F03LogY = N3.frac (45327289903) (1144838917679) := rfl
  have hInt2 : (1144838917679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1144838917679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1310656147432424138747041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (45327289903 : Int) * (45327289903 : Int) * (1310656147432424138747041 : Int) = (2054563209950605749409 : Int) * 1144838917679 * 1144838917679 := rfl
  have hBridge6 : (q11EdgeS003G008082F03LogY * q11EdgeS003G008082F03LogY) = N3.frac (2054563209950605749409) (1310656147432424138747041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082F03LogY ^ 2) = (q11EdgeS003G008082F03LogY * q11EdgeS003G008082F03LogY) := pow_two q11EdgeS003G008082F03LogY
  have hBridge8 : (q11EdgeS003G008082F03LogY ^ 2) = N3.frac (2054563209950605749409) (1310656147432424138747041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G008082F03LogH2 = N3.frac (223145484350346422528782844072907157733165850775095174954457276942689087904) (1114478014364347337354582960746741854147161366904284232575574715675054010895) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G008082F03LogH3 = N3.frac (170271747675335589400530412882829800066973622972335) (1190448939004066193972730878878869696698004675186933) := rfl
  have hInt19 : (1310656147432424138747041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1190448939004066193972730878878869696698004675186933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (222895602872869467470916592149348370829432273380856846515114943135010802179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2054563209950605749409 : Int) * (170271747675335589400530412882829800066973622972335 : Int) * (222895602872869467470916592149348370829432273380856846515114943135010802179 : Int) = (49976295495391011573250384711757380746715478847665687868466761535657145 : Int) * 1310656147432424138747041 * 1190448939004066193972730878878869696698004675186933 := rfl
  have hBridge23 : ((q11EdgeS003G008082F03LogY ^ 2) * q11EdgeS003G008082F03LogH3) = N3.frac (49976295495391011573250384711757380746715478847665687868466761535657145) (222895602872869467470916592149348370829432273380856846515114943135010802179) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (222895602872869467470916592149348370829432273380856846515114943135010802179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1114478014364347337354582960746741854147161366904284232575574715675054010895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 222895602872869467470916592149348370829432273380856846515114943135010802179 + (49976295495391011573250384711757380746715478847665687868466761535657145 : Int) * 5) * (1114478014364347337354582960746741854147161366904284232575574715675054010895 : Int) = (223145484350346422528782844072907157733165850775095174954457276942689087904 : Int) * 5 * 222895602872869467470916592149348370829432273380856846515114943135010802179 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G008082F03LogY ^ 2) * q11EdgeS003G008082F03LogH3)) = N3.frac (223145484350346422528782844072907157733165850775095174954457276942689087904) (1114478014364347337354582960746741854147161366904284232575574715675054010895) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1114478014364347337354582960746741854147161366904284232575574715675054010895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1114478014364347337354582960746741854147161366904284232575574715675054010895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (223145484350346422528782844072907157733165850775095174954457276942689087904 : Int) * 1114478014364347337354582960746741854147161366904284232575574715675054010895 = (223145484350346422528782844072907157733165850775095174954457276942689087904 : Int) * 1114478014364347337354582960746741854147161366904284232575574715675054010895 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G008082F03LogY ^ 2) * q11EdgeS003G008082F03LogH3)) = q11EdgeS003G008082F03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G008082F03LogY ^ 2) 2 3 q11EdgeS003G008082F03LogH3 q11EdgeS003G008082F03LogH2 q11EdgeS003G008082F03LogH3_exact hBridge32
theorem q11EdgeS003G008082F03LogH1_exact : hsum (q11EdgeS003G008082F03LogY ^ 2) 1 5 = q11EdgeS003G008082F03LogH1 := by
  have hBridge1 : q11EdgeS003G008082F03LogY = N3.frac (45327289903) (1144838917679) := rfl
  have hInt2 : (1144838917679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1144838917679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1310656147432424138747041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (45327289903 : Int) * (45327289903 : Int) * (1310656147432424138747041 : Int) = (2054563209950605749409 : Int) * 1144838917679 * 1144838917679 := rfl
  have hBridge6 : (q11EdgeS003G008082F03LogY * q11EdgeS003G008082F03LogY) = N3.frac (2054563209950605749409) (1310656147432424138747041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082F03LogY ^ 2) = (q11EdgeS003G008082F03LogY * q11EdgeS003G008082F03LogY) := pow_two q11EdgeS003G008082F03LogY
  have hBridge8 : (q11EdgeS003G008082F03LogY ^ 2) = N3.frac (2054563209950605749409) (1310656147432424138747041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G008082F03LogH1 = N3.frac (487357620070917274026804555231174000454732930799053661224762011127174524030195287574793670884719301) (1460697460704913330860882161741084057755257180301337250754791055629314607604406951502321006863011695) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G008082F03LogH2 = N3.frac (223145484350346422528782844072907157733165850775095174954457276942689087904) (1114478014364347337354582960746741854147161366904284232575574715675054010895) := rfl
  have hInt19 : (1310656147432424138747041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1114478014364347337354582960746741854147161366904284232575574715675054010895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1460697460704913330860882161741084057755257180301337250754791055629314607604406951502321006863011695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2054563209950605749409 : Int) * (223145484350346422528782844072907157733165850775095174954457276942689087904 : Int) * (1460697460704913330860882161741084057755257180301337250754791055629314607604406951502321006863011695 : Int) = (458466502612830406510501317479314536313870698607910973164992584069654828726303740686668597048736 : Int) * 1310656147432424138747041 * 1114478014364347337354582960746741854147161366904284232575574715675054010895 := rfl
  have hBridge23 : ((q11EdgeS003G008082F03LogY ^ 2) * q11EdgeS003G008082F03LogH2) = N3.frac (458466502612830406510501317479314536313870698607910973164992584069654828726303740686668597048736) (1460697460704913330860882161741084057755257180301337250754791055629314607604406951502321006863011695) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1460697460704913330860882161741084057755257180301337250754791055629314607604406951502321006863011695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1460697460704913330860882161741084057755257180301337250754791055629314607604406951502321006863011695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1460697460704913330860882161741084057755257180301337250754791055629314607604406951502321006863011695 + (458466502612830406510501317479314536313870698607910973164992584069654828726303740686668597048736 : Int) * 3) * (1460697460704913330860882161741084057755257180301337250754791055629314607604406951502321006863011695 : Int) = (487357620070917274026804555231174000454732930799053661224762011127174524030195287574793670884719301 : Int) * 3 * 1460697460704913330860882161741084057755257180301337250754791055629314607604406951502321006863011695 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G008082F03LogY ^ 2) * q11EdgeS003G008082F03LogH2)) = N3.frac (487357620070917274026804555231174000454732930799053661224762011127174524030195287574793670884719301) (1460697460704913330860882161741084057755257180301337250754791055629314607604406951502321006863011695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1460697460704913330860882161741084057755257180301337250754791055629314607604406951502321006863011695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1460697460704913330860882161741084057755257180301337250754791055629314607604406951502321006863011695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (487357620070917274026804555231174000454732930799053661224762011127174524030195287574793670884719301 : Int) * 1460697460704913330860882161741084057755257180301337250754791055629314607604406951502321006863011695 = (487357620070917274026804555231174000454732930799053661224762011127174524030195287574793670884719301 : Int) * 1460697460704913330860882161741084057755257180301337250754791055629314607604406951502321006863011695 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G008082F03LogY ^ 2) * q11EdgeS003G008082F03LogH2)) = q11EdgeS003G008082F03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G008082F03LogY ^ 2) 1 4 q11EdgeS003G008082F03LogH2 q11EdgeS003G008082F03LogH1 q11EdgeS003G008082F03LogH2_exact hBridge32
theorem q11EdgeS003G008082F03LogH0_exact : hsum (q11EdgeS003G008082F03LogY ^ 2) 0 6 = q11EdgeS003G008082F03LogH0 := by
  have hBridge1 : q11EdgeS003G008082F03LogY = N3.frac (45327289903) (1144838917679) := rfl
  have hInt2 : (1144838917679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1144838917679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1310656147432424138747041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (45327289903 : Int) * (45327289903 : Int) * (1310656147432424138747041 : Int) = (2054563209950605749409 : Int) * 1144838917679 * 1144838917679 := rfl
  have hBridge6 : (q11EdgeS003G008082F03LogY * q11EdgeS003G008082F03LogY) = N3.frac (2054563209950605749409) (1310656147432424138747041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082F03LogY ^ 2) = (q11EdgeS003G008082F03LogY * q11EdgeS003G008082F03LogY) := pow_two q11EdgeS003G008082F03LogY
  have hBridge8 : (q11EdgeS003G008082F03LogY ^ 2) = N3.frac (2054563209950605749409) (1310656147432424138747041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G008082F03LogH0 = N3.frac (1915473413448113243168127663267298841597330717418897083300341038146261108088904944366727449778493660593691184186418741287604) (1914472106411826451610371918333284969050739968777415456771508706895601796595335196988570647196238204833914468582245029644495) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G008082F03LogH1 = N3.frac (487357620070917274026804555231174000454732930799053661224762011127174524030195287574793670884719301) (1460697460704913330860882161741084057755257180301337250754791055629314607604406951502321006863011695) := rfl
  have hInt19 : (1310656147432424138747041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1460697460704913330860882161741084057755257180301337250754791055629314607604406951502321006863011695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1914472106411826451610371918333284969050739968777415456771508706895601796595335196988570647196238204833914468582245029644495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2054563209950605749409 : Int) * (487357620070917274026804555231174000454732930799053661224762011127174524030195287574793670884719301 : Int) * (1914472106411826451610371918333284969050739968777415456771508706895601796595335196988570647196238204833914468582245029644495 : Int) = (1001307036286791557755744934013872546590748641481626528832331250659311493569747378156802582255455759776715604173711643109 : Int) * 1310656147432424138747041 * 1460697460704913330860882161741084057755257180301337250754791055629314607604406951502321006863011695 := rfl
  have hBridge23 : ((q11EdgeS003G008082F03LogY ^ 2) * q11EdgeS003G008082F03LogH1) = N3.frac (1001307036286791557755744934013872546590748641481626528832331250659311493569747378156802582255455759776715604173711643109) (1914472106411826451610371918333284969050739968777415456771508706895601796595335196988570647196238204833914468582245029644495) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1914472106411826451610371918333284969050739968777415456771508706895601796595335196988570647196238204833914468582245029644495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1914472106411826451610371918333284969050739968777415456771508706895601796595335196988570647196238204833914468582245029644495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1914472106411826451610371918333284969050739968777415456771508706895601796595335196988570647196238204833914468582245029644495 + (1001307036286791557755744934013872546590748641481626528832331250659311493569747378156802582255455759776715604173711643109 : Int) * 1) * (1914472106411826451610371918333284969050739968777415456771508706895601796595335196988570647196238204833914468582245029644495 : Int) = (1915473413448113243168127663267298841597330717418897083300341038146261108088904944366727449778493660593691184186418741287604 : Int) * 1 * 1914472106411826451610371918333284969050739968777415456771508706895601796595335196988570647196238204833914468582245029644495 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G008082F03LogY ^ 2) * q11EdgeS003G008082F03LogH1)) = N3.frac (1915473413448113243168127663267298841597330717418897083300341038146261108088904944366727449778493660593691184186418741287604) (1914472106411826451610371918333284969050739968777415456771508706895601796595335196988570647196238204833914468582245029644495) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1914472106411826451610371918333284969050739968777415456771508706895601796595335196988570647196238204833914468582245029644495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1914472106411826451610371918333284969050739968777415456771508706895601796595335196988570647196238204833914468582245029644495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1915473413448113243168127663267298841597330717418897083300341038146261108088904944366727449778493660593691184186418741287604 : Int) * 1914472106411826451610371918333284969050739968777415456771508706895601796595335196988570647196238204833914468582245029644495 = (1915473413448113243168127663267298841597330717418897083300341038146261108088904944366727449778493660593691184186418741287604 : Int) * 1914472106411826451610371918333284969050739968777415456771508706895601796595335196988570647196238204833914468582245029644495 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G008082F03LogY ^ 2) * q11EdgeS003G008082F03LogH1)) = q11EdgeS003G008082F03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G008082F03LogY ^ 2) 0 5 q11EdgeS003G008082F03LogH1 q11EdgeS003G008082F03LogH0 q11EdgeS003G008082F03LogH1_exact hBridge32
theorem q11EdgeS003G008082F03LogP0_exact : (q11EdgeS003G008082F03LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G008082F03LogP0 := by
  have hBridge1 : q11EdgeS003G008082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G008082F03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G008082F03LogP1_exact : (q11EdgeS003G008082F03LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G008082F03LogP1 := by
  have hBridge1 : q11EdgeS003G008082F03LogP1 = N3.frac (2054563209950605749409) (1310656147432424138747041) := rfl
  have hBridge2 : q11EdgeS003G008082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G008082F03LogY = N3.frac (45327289903) (1144838917679) := rfl
  have hInt4 : (1144838917679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1144838917679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1310656147432424138747041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (45327289903 : Int) * (45327289903 : Int) * (1310656147432424138747041 : Int) = (2054563209950605749409 : Int) * 1144838917679 * 1144838917679 := rfl
  have hBridge8 : (q11EdgeS003G008082F03LogY * q11EdgeS003G008082F03LogY) = N3.frac (2054563209950605749409) (1310656147432424138747041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G008082F03LogY ^ 2) = (q11EdgeS003G008082F03LogY * q11EdgeS003G008082F03LogY) := pow_two q11EdgeS003G008082F03LogY
  have hBridge10 : (q11EdgeS003G008082F03LogY ^ 2) = N3.frac (2054563209950605749409) (1310656147432424138747041) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1310656147432424138747041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1310656147432424138747041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (2054563209950605749409 : Int) * (1310656147432424138747041 : Int) = (2054563209950605749409 : Int) * 1 * 1310656147432424138747041 := rfl
  have hBridge15 : (q11EdgeS003G008082F03LogP0 * (q11EdgeS003G008082F03LogY ^ 2)) = N3.frac (2054563209950605749409) (1310656147432424138747041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1310656147432424138747041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1310656147432424138747041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2054563209950605749409 : Int) * 1310656147432424138747041 = (2054563209950605749409 : Int) * 1310656147432424138747041 := rfl
  have hBridge19 : (q11EdgeS003G008082F03LogP0 * (q11EdgeS003G008082F03LogY ^ 2)) = q11EdgeS003G008082F03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G008082F03LogY ^ 2) 0 q11EdgeS003G008082F03LogP0 q11EdgeS003G008082F03LogP1 q11EdgeS003G008082F03LogP0_exact hBridge19
theorem q11EdgeS003G008082F03LogP2_exact : (q11EdgeS003G008082F03LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G008082F03LogP2 := by
  have hBridge1 : q11EdgeS003G008082F03LogP2 = N3.frac (4221229983682536879902861077771446503849281) (1717819536802404320306970965193174165509386255681) := rfl
  have hBridge2 : q11EdgeS003G008082F03LogP1 = N3.frac (2054563209950605749409) (1310656147432424138747041) := rfl
  have hBridge3 : q11EdgeS003G008082F03LogY = N3.frac (45327289903) (1144838917679) := rfl
  have hInt4 : (1144838917679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1144838917679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1310656147432424138747041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (45327289903 : Int) * (45327289903 : Int) * (1310656147432424138747041 : Int) = (2054563209950605749409 : Int) * 1144838917679 * 1144838917679 := rfl
  have hBridge8 : (q11EdgeS003G008082F03LogY * q11EdgeS003G008082F03LogY) = N3.frac (2054563209950605749409) (1310656147432424138747041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G008082F03LogY ^ 2) = (q11EdgeS003G008082F03LogY * q11EdgeS003G008082F03LogY) := pow_two q11EdgeS003G008082F03LogY
  have hBridge10 : (q11EdgeS003G008082F03LogY ^ 2) = N3.frac (2054563209950605749409) (1310656147432424138747041) := hBridge9.trans hBridge8
  have hInt11 : (1310656147432424138747041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1310656147432424138747041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1717819536802404320306970965193174165509386255681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2054563209950605749409 : Int) * (2054563209950605749409 : Int) * (1717819536802404320306970965193174165509386255681 : Int) = (4221229983682536879902861077771446503849281 : Int) * 1310656147432424138747041 * 1310656147432424138747041 := rfl
  have hBridge15 : (q11EdgeS003G008082F03LogP1 * (q11EdgeS003G008082F03LogY ^ 2)) = N3.frac (4221229983682536879902861077771446503849281) (1717819536802404320306970965193174165509386255681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1717819536802404320306970965193174165509386255681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1717819536802404320306970965193174165509386255681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4221229983682536879902861077771446503849281 : Int) * 1717819536802404320306970965193174165509386255681 = (4221229983682536879902861077771446503849281 : Int) * 1717819536802404320306970965193174165509386255681 := rfl
  have hBridge19 : (q11EdgeS003G008082F03LogP1 * (q11EdgeS003G008082F03LogY ^ 2)) = q11EdgeS003G008082F03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G008082F03LogY ^ 2) 1 q11EdgeS003G008082F03LogP1 q11EdgeS003G008082F03LogP2 q11EdgeS003G008082F03LogP1_exact hBridge19
theorem q11EdgeS003G008082F03LogP3_exact : (q11EdgeS003G008082F03LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G008082F03LogP3 := by
  have hBridge1 : q11EdgeS003G008082F03LogP3 = N3.frac (8672783825214536101300348676493641583478552959116327768190824929) (2251470736089590580514309011609579503327598721018756025405201445808189921) := rfl
  have hBridge2 : q11EdgeS003G008082F03LogP2 = N3.frac (4221229983682536879902861077771446503849281) (1717819536802404320306970965193174165509386255681) := rfl
  have hBridge3 : q11EdgeS003G008082F03LogY = N3.frac (45327289903) (1144838917679) := rfl
  have hInt4 : (1144838917679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1144838917679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1310656147432424138747041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (45327289903 : Int) * (45327289903 : Int) * (1310656147432424138747041 : Int) = (2054563209950605749409 : Int) * 1144838917679 * 1144838917679 := rfl
  have hBridge8 : (q11EdgeS003G008082F03LogY * q11EdgeS003G008082F03LogY) = N3.frac (2054563209950605749409) (1310656147432424138747041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G008082F03LogY ^ 2) = (q11EdgeS003G008082F03LogY * q11EdgeS003G008082F03LogY) := pow_two q11EdgeS003G008082F03LogY
  have hBridge10 : (q11EdgeS003G008082F03LogY ^ 2) = N3.frac (2054563209950605749409) (1310656147432424138747041) := hBridge9.trans hBridge8
  have hInt11 : (1717819536802404320306970965193174165509386255681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1310656147432424138747041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2251470736089590580514309011609579503327598721018756025405201445808189921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4221229983682536879902861077771446503849281 : Int) * (2054563209950605749409 : Int) * (2251470736089590580514309011609579503327598721018756025405201445808189921 : Int) = (8672783825214536101300348676493641583478552959116327768190824929 : Int) * 1717819536802404320306970965193174165509386255681 * 1310656147432424138747041 := rfl
  have hBridge15 : (q11EdgeS003G008082F03LogP2 * (q11EdgeS003G008082F03LogY ^ 2)) = N3.frac (8672783825214536101300348676493641583478552959116327768190824929) (2251470736089590580514309011609579503327598721018756025405201445808189921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2251470736089590580514309011609579503327598721018756025405201445808189921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2251470736089590580514309011609579503327598721018756025405201445808189921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8672783825214536101300348676493641583478552959116327768190824929 : Int) * 2251470736089590580514309011609579503327598721018756025405201445808189921 = (8672783825214536101300348676493641583478552959116327768190824929 : Int) * 2251470736089590580514309011609579503327598721018756025405201445808189921 := rfl
  have hBridge19 : (q11EdgeS003G008082F03LogP2 * (q11EdgeS003G008082F03LogY ^ 2)) = q11EdgeS003G008082F03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G008082F03LogY ^ 2) 2 q11EdgeS003G008082F03LogP2 q11EdgeS003G008082F03LogP3 q11EdgeS003G008082F03LogP2_exact hBridge19
theorem q11EdgeS003G008082F03LogP4_exact : (q11EdgeS003G008082F03LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G008082F03LogP4 := by
  have hBridge1 : q11EdgeS003G008082F03LogP4 = N3.frac (17818782575140470573364311210372582212858776610244563452489620686972552724749964216961) (2950903961020026931032085175234513247990418546063307577282406172988514358796781720206709104773761) := rfl
  have hBridge2 : q11EdgeS003G008082F03LogP3 = N3.frac (8672783825214536101300348676493641583478552959116327768190824929) (2251470736089590580514309011609579503327598721018756025405201445808189921) := rfl
  have hBridge3 : q11EdgeS003G008082F03LogY = N3.frac (45327289903) (1144838917679) := rfl
  have hInt4 : (1144838917679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1144838917679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1310656147432424138747041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (45327289903 : Int) * (45327289903 : Int) * (1310656147432424138747041 : Int) = (2054563209950605749409 : Int) * 1144838917679 * 1144838917679 := rfl
  have hBridge8 : (q11EdgeS003G008082F03LogY * q11EdgeS003G008082F03LogY) = N3.frac (2054563209950605749409) (1310656147432424138747041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G008082F03LogY ^ 2) = (q11EdgeS003G008082F03LogY * q11EdgeS003G008082F03LogY) := pow_two q11EdgeS003G008082F03LogY
  have hBridge10 : (q11EdgeS003G008082F03LogY ^ 2) = N3.frac (2054563209950605749409) (1310656147432424138747041) := hBridge9.trans hBridge8
  have hInt11 : (2251470736089590580514309011609579503327598721018756025405201445808189921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1310656147432424138747041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2950903961020026931032085175234513247990418546063307577282406172988514358796781720206709104773761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8672783825214536101300348676493641583478552959116327768190824929 : Int) * (2054563209950605749409 : Int) * (2950903961020026931032085175234513247990418546063307577282406172988514358796781720206709104773761 : Int) = (17818782575140470573364311210372582212858776610244563452489620686972552724749964216961 : Int) * 2251470736089590580514309011609579503327598721018756025405201445808189921 * 1310656147432424138747041 := rfl
  have hBridge15 : (q11EdgeS003G008082F03LogP3 * (q11EdgeS003G008082F03LogY ^ 2)) = N3.frac (17818782575140470573364311210372582212858776610244563452489620686972552724749964216961) (2950903961020026931032085175234513247990418546063307577282406172988514358796781720206709104773761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2950903961020026931032085175234513247990418546063307577282406172988514358796781720206709104773761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2950903961020026931032085175234513247990418546063307577282406172988514358796781720206709104773761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (17818782575140470573364311210372582212858776610244563452489620686972552724749964216961 : Int) * 2950903961020026931032085175234513247990418546063307577282406172988514358796781720206709104773761 = (17818782575140470573364311210372582212858776610244563452489620686972552724749964216961 : Int) * 2950903961020026931032085175234513247990418546063307577282406172988514358796781720206709104773761 := rfl
  have hBridge19 : (q11EdgeS003G008082F03LogP3 * (q11EdgeS003G008082F03LogY ^ 2)) = q11EdgeS003G008082F03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G008082F03LogY ^ 2) 3 q11EdgeS003G008082F03LogP3 q11EdgeS003G008082F03LogP4 q11EdgeS003G008082F03LogP3_exact hBridge19
theorem q11EdgeS003G008082F03LogP5_exact : (q11EdgeS003G008082F03LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G008082F03LogP5 := by
  have hBridge1 : q11EdgeS003G008082F03LogP5 = N3.frac (36609815124992526010378887049295659569378777504719293457615648065341060661017673090559269024459145273526049) (3867620416993588791132064481481383775860080745004879710649512539183033932515828680784991206457046878452352461782313191201) := rfl
  have hBridge2 : q11EdgeS003G008082F03LogP4 = N3.frac (17818782575140470573364311210372582212858776610244563452489620686972552724749964216961) (2950903961020026931032085175234513247990418546063307577282406172988514358796781720206709104773761) := rfl
  have hBridge3 : q11EdgeS003G008082F03LogY = N3.frac (45327289903) (1144838917679) := rfl
  have hInt4 : (1144838917679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1144838917679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1310656147432424138747041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (45327289903 : Int) * (45327289903 : Int) * (1310656147432424138747041 : Int) = (2054563209950605749409 : Int) * 1144838917679 * 1144838917679 := rfl
  have hBridge8 : (q11EdgeS003G008082F03LogY * q11EdgeS003G008082F03LogY) = N3.frac (2054563209950605749409) (1310656147432424138747041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G008082F03LogY ^ 2) = (q11EdgeS003G008082F03LogY * q11EdgeS003G008082F03LogY) := pow_two q11EdgeS003G008082F03LogY
  have hBridge10 : (q11EdgeS003G008082F03LogY ^ 2) = N3.frac (2054563209950605749409) (1310656147432424138747041) := hBridge9.trans hBridge8
  have hInt11 : (2950903961020026931032085175234513247990418546063307577282406172988514358796781720206709104773761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1310656147432424138747041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3867620416993588791132064481481383775860080745004879710649512539183033932515828680784991206457046878452352461782313191201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (17818782575140470573364311210372582212858776610244563452489620686972552724749964216961 : Int) * (2054563209950605749409 : Int) * (3867620416993588791132064481481383775860080745004879710649512539183033932515828680784991206457046878452352461782313191201 : Int) = (36609815124992526010378887049295659569378777504719293457615648065341060661017673090559269024459145273526049 : Int) * 2950903961020026931032085175234513247990418546063307577282406172988514358796781720206709104773761 * 1310656147432424138747041 := rfl
  have hBridge15 : (q11EdgeS003G008082F03LogP4 * (q11EdgeS003G008082F03LogY ^ 2)) = N3.frac (36609815124992526010378887049295659569378777504719293457615648065341060661017673090559269024459145273526049) (3867620416993588791132064481481383775860080745004879710649512539183033932515828680784991206457046878452352461782313191201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3867620416993588791132064481481383775860080745004879710649512539183033932515828680784991206457046878452352461782313191201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3867620416993588791132064481481383775860080745004879710649512539183033932515828680784991206457046878452352461782313191201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (36609815124992526010378887049295659569378777504719293457615648065341060661017673090559269024459145273526049 : Int) * 3867620416993588791132064481481383775860080745004879710649512539183033932515828680784991206457046878452352461782313191201 = (36609815124992526010378887049295659569378777504719293457615648065341060661017673090559269024459145273526049 : Int) * 3867620416993588791132064481481383775860080745004879710649512539183033932515828680784991206457046878452352461782313191201 := rfl
  have hBridge19 : (q11EdgeS003G008082F03LogP4 * (q11EdgeS003G008082F03LogY ^ 2)) = q11EdgeS003G008082F03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G008082F03LogY ^ 2) 4 q11EdgeS003G008082F03LogP4 q11EdgeS003G008082F03LogP5 q11EdgeS003G008082F03LogP4_exact hBridge19
theorem q11EdgeS003G008082F03LogP6_exact : (q11EdgeS003G008082F03LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G008082F03LogP6 := by
  have hBridge1 : q11EdgeS003G008082F03LogP6 = N3.frac (75217179278902881083518476675469578350161484437153339228945466369199485178602871599498033412431548056500088122175071097527855041) (5069120475467802836506463609916995903578177964990800179829788466534317005561191204546489750708558742022806746948799404411095523300442638405986241) := rfl
  have hBridge2 : q11EdgeS003G008082F03LogP5 = N3.frac (36609815124992526010378887049295659569378777504719293457615648065341060661017673090559269024459145273526049) (3867620416993588791132064481481383775860080745004879710649512539183033932515828680784991206457046878452352461782313191201) := rfl
  have hBridge3 : q11EdgeS003G008082F03LogY = N3.frac (45327289903) (1144838917679) := rfl
  have hInt4 : (1144838917679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1144838917679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1310656147432424138747041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (45327289903 : Int) * (45327289903 : Int) * (1310656147432424138747041 : Int) = (2054563209950605749409 : Int) * 1144838917679 * 1144838917679 := rfl
  have hBridge8 : (q11EdgeS003G008082F03LogY * q11EdgeS003G008082F03LogY) = N3.frac (2054563209950605749409) (1310656147432424138747041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G008082F03LogY ^ 2) = (q11EdgeS003G008082F03LogY * q11EdgeS003G008082F03LogY) := pow_two q11EdgeS003G008082F03LogY
  have hBridge10 : (q11EdgeS003G008082F03LogY ^ 2) = N3.frac (2054563209950605749409) (1310656147432424138747041) := hBridge9.trans hBridge8
  have hInt11 : (3867620416993588791132064481481383775860080745004879710649512539183033932515828680784991206457046878452352461782313191201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1310656147432424138747041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5069120475467802836506463609916995903578177964990800179829788466534317005561191204546489750708558742022806746948799404411095523300442638405986241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (36609815124992526010378887049295659569378777504719293457615648065341060661017673090559269024459145273526049 : Int) * (2054563209950605749409 : Int) * (5069120475467802836506463609916995903578177964990800179829788466534317005561191204546489750708558742022806746948799404411095523300442638405986241 : Int) = (75217179278902881083518476675469578350161484437153339228945466369199485178602871599498033412431548056500088122175071097527855041 : Int) * 3867620416993588791132064481481383775860080745004879710649512539183033932515828680784991206457046878452352461782313191201 * 1310656147432424138747041 := rfl
  have hBridge15 : (q11EdgeS003G008082F03LogP5 * (q11EdgeS003G008082F03LogY ^ 2)) = N3.frac (75217179278902881083518476675469578350161484437153339228945466369199485178602871599498033412431548056500088122175071097527855041) (5069120475467802836506463609916995903578177964990800179829788466534317005561191204546489750708558742022806746948799404411095523300442638405986241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5069120475467802836506463609916995903578177964990800179829788466534317005561191204546489750708558742022806746948799404411095523300442638405986241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5069120475467802836506463609916995903578177964990800179829788466534317005561191204546489750708558742022806746948799404411095523300442638405986241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (75217179278902881083518476675469578350161484437153339228945466369199485178602871599498033412431548056500088122175071097527855041 : Int) * 5069120475467802836506463609916995903578177964990800179829788466534317005561191204546489750708558742022806746948799404411095523300442638405986241 = (75217179278902881083518476675469578350161484437153339228945466369199485178602871599498033412431548056500088122175071097527855041 : Int) * 5069120475467802836506463609916995903578177964990800179829788466534317005561191204546489750708558742022806746948799404411095523300442638405986241 := rfl
  have hBridge19 : (q11EdgeS003G008082F03LogP5 * (q11EdgeS003G008082F03LogY ^ 2)) = q11EdgeS003G008082F03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G008082F03LogY ^ 2) 5 q11EdgeS003G008082F03LogP5 q11EdgeS003G008082F03LogP6 q11EdgeS003G008082F03LogP5_exact hBridge19
def q11EdgeS003G008082F03LogPositive : QI := ⟨((1948863889491 : Rat) / 549755813888), ((487215972373 : Rat) / 137438953472)⟩
theorem q11EdgeS003G008082F03LogPositive_exact : logPos q11EdgeS003G008082F03LogArgument q11EdgeS003G008082F03LogK = q11EdgeS003G008082F03LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G008082F03LogArgument q11EdgeS003G008082F03LogK q11EdgeS003G008082F03LogDown q11EdgeS003G008082F03LogUp q11EdgeS003G008082F03LogY q11EdgeS003G008082F03LogH0 q11EdgeS003G008082F03LogP6 q11EdgeS003G008082F03LogPositive
    q11EdgeS003G008082F03LogDown_exact q11EdgeS003G008082F03LogUp_exact q11EdgeS003G008082F03LogY_exact q11EdgeS003G008082F03LogH0_exact q11EdgeS003G008082F03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G008082F03LogDown = N3.frac (595083103791) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G008082F03LogUp = N3.frac (1190166207583) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G008082F03LogY = N3.frac (45327289903) (1144838917679) := rfl
  have hBridge7 : q11EdgeS003G008082F03LogH0 = N3.frac (1915473413448113243168127663267298841597330717418897083300341038146261108088904944366727449778493660593691184186418741287604) (1914472106411826451610371918333284969050739968777415456771508706895601796595335196988570647196238204833914468582245029644495) := rfl
  have hBridge8 : q11EdgeS003G008082F03LogP6 = N3.frac (75217179278902881083518476675469578350161484437153339228945466369199485178602871599498033412431548056500088122175071097527855041) (5069120475467802836506463609916995903578177964990800179829788466534317005561191204546489750708558742022806746948799404411095523300442638405986241) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (595083103791 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 595083103790 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G008082F03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1144838917679 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1144838917678 rfl
  have hInt15 : (0 : Int) * 1144838917679 ≤ (45327289903 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 45327289903 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G008082F03LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1144838917679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1914472106411826451610371918333284969050739968777415456771508706895601796595335196988570647196238204833914468582245029644495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2191762174231150711107201253595332941568728157889202564389219439606285604859571454060609479869369902342328546164555849334180925940527105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (45327289903 : Int) * (1915473413448113243168127663267298841597330717418897083300341038146261108088904944366727449778493660593691184186418741287604 : Int) * (2191762174231150711107201253595332941568728157889202564389219439606285604859571454060609479869369902342328546164555849334180925940527105 : Int) = (86823218712851607821455256762630818772818285019413319985275698254823558961879812711120741863497655288377927398473171481695582008262412 : Int) * 1144838917679 * 1914472106411826451610371918333284969050739968777415456771508706895601796595335196988570647196238204833914468582245029644495 := rfl
  have hBridge21 : (q11EdgeS003G008082F03LogY * q11EdgeS003G008082F03LogH0) = N3.frac (86823218712851607821455256762630818772818285019413319985275698254823558961879812711120741863497655288377927398473171481695582008262412) (2191762174231150711107201253595332941568728157889202564389219439606285604859571454060609479869369902342328546164555849334180925940527105) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (2191762174231150711107201253595332941568728157889202564389219439606285604859571454060609479869369902342328546164555849334180925940527105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2191762174231150711107201253595332941568728157889202564389219439606285604859571454060609479869369902342328546164555849334180925940527105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (86823218712851607821455256762630818772818285019413319985275698254823558961879812711120741863497655288377927398473171481695582008262412 : Int) * (2191762174231150711107201253595332941568728157889202564389219439606285604859571454060609479869369902342328546164555849334180925940527105 : Int) = (173646437425703215642910513525261637545636570038826639970551396509647117923759625422241483726995310576755854796946342963391164016524824 : Int) * 1 * 2191762174231150711107201253595332941568728157889202564389219439606285604859571454060609479869369902342328546164555849334180925940527105 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G008082F03LogY * q11EdgeS003G008082F03LogH0)) = N3.frac (173646437425703215642910513525261637545636570038826639970551396509647117923759625422241483726995310576755854796946342963391164016524824) (2191762174231150711107201253595332941568728157889202564389219439606285604859571454060609479869369902342328546164555849334180925940527105) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1144838917679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (5069120475467802836506463609916995903578177964990800179829788466534317005561191204546489750708558742022806746948799404411095523300442638405986241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (5803326398719017270558225988665172841279517904802914431068493594470664592758158362618977630239852913579383851310642345774478417273960876094332445941005654639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (45327289903 : Int) * (75217179278902881083518476675469578350161484437153339228945466369199485178602871599498033412431548056500088122175071097527855041 : Int) * (5803326398719017270558225988665172841279517904802914431068493594470664592758158362618977630239852913579383851310642345774478417273960876094332445941005654639 : Int) = (3409390890860755382654576747525953226534942051947672191294913643094241894728884093498732669763665142900055717858876330557281472061166951023 : Int) * 1144838917679 * 5069120475467802836506463609916995903578177964990800179829788466534317005561191204546489750708558742022806746948799404411095523300442638405986241 := rfl
  have hBridge31 : (q11EdgeS003G008082F03LogY * q11EdgeS003G008082F03LogP6) = N3.frac (3409390890860755382654576747525953226534942051947672191294913643094241894728884093498732669763665142900055717858876330557281472061166951023) (5803326398719017270558225988665172841279517904802914431068493594470664592758158362618977630239852913579383851310642345774478417273960876094332445941005654639) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1144838917679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1144838917679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1310656147432424138747041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (45327289903 : Int) * (45327289903 : Int) * (1310656147432424138747041 : Int) = (2054563209950605749409 : Int) * 1144838917679 * 1144838917679 := rfl
  have hBridge36 : (q11EdgeS003G008082F03LogY * q11EdgeS003G008082F03LogY) = N3.frac (2054563209950605749409) (1310656147432424138747041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G008082F03LogY ^ 2) = (q11EdgeS003G008082F03LogY * q11EdgeS003G008082F03LogY) := pow_two q11EdgeS003G008082F03LogY
  have hBridge38 : (q11EdgeS003G008082F03LogY ^ 2) = N3.frac (2054563209950605749409) (1310656147432424138747041) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1310656147432424138747041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1310656147432424138747041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1310656147432424138747041 - (2054563209950605749409 : Int) * 1) * (1310656147432424138747041 : Int) = (1308601584222473532997632 : Int) * 1 * 1310656147432424138747041 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G008082F03LogY ^ 2)) = N3.frac (1308601584222473532997632) (1310656147432424138747041) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (5803326398719017270558225988665172841279517904802914431068493594470664592758158362618977630239852913579383851310642345774478417273960876094332445941005654639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1310656147432424138747041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (5794229198864195711291687916744526105231712992995507756471015191852173097059899228751636249092883008492347521553509188441232747895421655357396752523201609728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1308601584222473532997632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3409390890860755382654576747525953226534942051947672191294913643094241894728884093498732669763665142900055717858876330557281472061166951023 : Int) * 1310656147432424138747041 * (5794229198864195711291687916744526105231712992995507756471015191852173097059899228751636249092883008492347521553509188441232747895421655357396752523201609728 : Int) = (3409390890860755382654576747525953226534942051947672191294913643094241894728884093498732669763665142900055717858876330557281472061166951023 : Int) * 5803326398719017270558225988665172841279517904802914431068493594470664592758158362618977630239852913579383851310642345774478417273960876094332445941005654639 * (1308601584222473532997632 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G008082F03LogY * q11EdgeS003G008082F03LogP6) / ((1 : Rat) - (q11EdgeS003G008082F03LogY ^ 2))) = N3.frac (3409390890860755382654576747525953226534942051947672191294913643094241894728884093498732669763665142900055717858876330557281472061166951023) (5794229198864195711291687916744526105231712992995507756471015191852173097059899228751636249092883008492347521553509188441232747895421655357396752523201609728) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (5794229198864195711291687916744526105231712992995507756471015191852173097059899228751636249092883008492347521553509188441232747895421655357396752523201609728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2897114599432097855645843958372263052615856496497753878235507595926086548529949614375818124546441504246173760776754594220616373947710827678698376261600804864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (3409390890860755382654576747525953226534942051947672191294913643094241894728884093498732669763665142900055717858876330557281472061166951023 : Int) * (2897114599432097855645843958372263052615856496497753878235507595926086548529949614375818124546441504246173760776754594220616373947710827678698376261600804864 : Int) = (3409390890860755382654576747525953226534942051947672191294913643094241894728884093498732669763665142900055717858876330557281472061166951023 : Int) * 1 * 5794229198864195711291687916744526105231712992995507756471015191852173097059899228751636249092883008492347521553509188441232747895421655357396752523201609728 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G008082F03LogY * q11EdgeS003G008082F03LogP6) / ((1 : Rat) - (q11EdgeS003G008082F03LogY ^ 2)))) = N3.frac (3409390890860755382654576747525953226534942051947672191294913643094241894728884093498732669763665142900055717858876330557281472061166951023) (2897114599432097855645843958372263052615856496497753878235507595926086548529949614375818124546441504246173760776754594220616373947710827678698376261600804864) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge60 : (q11EdgeS003G008082F03LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS003G008082F03LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS003G008082F03LogK : Rat) = N3.frac (5) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS003G008082F03LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1190166207583 : Int) * 549755813888 - (595083103791 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS003G008082F03LogUp - q11EdgeS003G008082F03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1190166207582 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (595083103791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1190166207582 : Int) = (1 : Int) * 1099511627776 * (595083103791 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G008082F03LogUp - q11EdgeS003G008082F03LogDown) / q11EdgeS003G008082F03LogDown) = N3.frac (1) (1190166207582) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (2191762174231150711107201253595332941568728157889202564389219439606285604859571454060609479869369902342328546164555849334180925940527105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (2897114599432097855645843958372263052615856496497753878235507595926086548529949614375818124546441504246173760776754594220616373947710827678698376261600804864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (43456718991481467834687659375583945789237847447466308173532613938891298227949244215637271868196622563692606411651318913309245609215662415180475643924012072960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((173646437425703215642910513525261637545636570038826639970551396509647117923759625422241483726995310576755854796946342963391164016524824 : Int) * 2897114599432097855645843958372263052615856496497753878235507595926086548529949614375818124546441504246173760776754594220616373947710827678698376261600804864 - (3409390890860755382654576747525953226534942051947672191294913643094241894728884093498732669763665142900055717858876330557281472061166951023 : Int) * 2191762174231150711107201253595332941568728157889202564389219439606285604859571454060609479869369902342328546164555849334180925940527105) * (43456718991481467834687659375583945789237847447466308173532613938891298227949244215637271868196622563692606411651318913309245609215662415180475643924012072960 : Int) = (3442939441058543081143298773439061775921056620432684624395458814676613091973286781823090648322125019522365280113744077174419139843587463478999944856617874303 : Int) * 2191762174231150711107201253595332941568728157889202564389219439606285604859571454060609479869369902342328546164555849334180925940527105 * 2897114599432097855645843958372263052615856496497753878235507595926086548529949614375818124546441504246173760776754594220616373947710827678698376261600804864 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G008082F03LogY * q11EdgeS003G008082F03LogH0)) - ((2 : Rat) * ((q11EdgeS003G008082F03LogY * q11EdgeS003G008082F03LogP6) / ((1 : Rat) - (q11EdgeS003G008082F03LogY ^ 2))))) = N3.frac (3442939441058543081143298773439061775921056620432684624395458814676613091973286781823090648322125019522365280113744077174419139843587463478999944856617874303) (43456718991481467834687659375583945789237847447466308173532613938891298227949244215637271868196622563692606411651318913309245609215662415180475643924012072960) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G008082F03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (43456718991481467834687659375583945789237847447466308173532613938891298227949244215637271868196622563692606411651318913309245609215662415180475643924012072960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (828871135549191815084222018729857364449269246053053058119442251947236980971321949303384244312221957467891815407778146997628128227532623580560219648819200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((3442939441058543081143298773439061775921056620432684624395458814676613091973286781823090648322125019522365280113744077174419139843587463478999944856617874303 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 43456718991481467834687659375583945789237847447466308173532613938891298227949244215637271868196622563692606411651318913309245609215662415180475643924012072960) * (828871135549191815084222018729857364449269246053053058119442251947236980971321949303384244312221957467891815407778146997628128227532623580560219648819200000000000000000000 : Int) = (2938317311624805262569029591139783827484145466955237134738229688226500888213154629110600316781478432228801826508522028991999409938147129027294981991461337075523520377123907 : Int) * 43456718991481467834687659375583945789237847447466308173532613938891298227949244215637271868196622563692606411651318913309245609215662415180475643924012072960 * 200000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G008082F03LogY * q11EdgeS003G008082F03LogH0)) - ((2 : Rat) * ((q11EdgeS003G008082F03LogY * q11EdgeS003G008082F03LogP6) / ((1 : Rat) - (q11EdgeS003G008082F03LogY ^ 2))))) + ((q11EdgeS003G008082F03LogK : Rat) * L2.lo)) = N3.frac (2938317311624805262569029591139783827484145466955237134738229688226500888213154629110600316781478432228801826508522028991999409938147129027294981991461337075523520377123907) (828871135549191815084222018729857364449269246053053058119442251947236980971321949303384244312221957467891815407778146997628128227532623580560219648819200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (2191762174231150711107201253595332941568728157889202564389219439606285604859571454060609479869369902342328546164555849334180925940527105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (2897114599432097855645843958372263052615856496497753878235507595926086548529949614375818124546441504246173760776754594220616373947710827678698376261600804864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (43456718991481467834687659375583945789237847447466308173532613938891298227949244215637271868196622563692606411651318913309245609215662415180475643924012072960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((173646437425703215642910513525261637545636570038826639970551396509647117923759625422241483726995310576755854796946342963391164016524824 : Int) * 2897114599432097855645843958372263052615856496497753878235507595926086548529949614375818124546441504246173760776754594220616373947710827678698376261600804864 + (3409390890860755382654576747525953226534942051947672191294913643094241894728884093498732669763665142900055717858876330557281472061166951023 : Int) * 2191762174231150711107201253595332941568728157889202564389219439606285604859571454060609479869369902342328546164555849334180925940527105) * (43456718991481467834687659375583945789237847447466308173532613938891298227949244215637271868196622563692606411651318913309245609215662415180475643924012072960 : Int) = (3442939441058543183425025499261723255558359046211281420443720373106778830820696074650347490188647824484345373023698364176090675609877380197444106691626404993 : Int) * 2191762174231150711107201253595332941568728157889202564389219439606285604859571454060609479869369902342328546164555849334180925940527105 * 2897114599432097855645843958372263052615856496497753878235507595926086548529949614375818124546441504246173760776754594220616373947710827678698376261600804864 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G008082F03LogY * q11EdgeS003G008082F03LogH0)) + ((2 : Rat) * ((q11EdgeS003G008082F03LogY * q11EdgeS003G008082F03LogP6) / ((1 : Rat) - (q11EdgeS003G008082F03LogY ^ 2))))) = N3.frac (3442939441058543183425025499261723255558359046211281420443720373106778830820696074650347490188647824484345373023698364176090675609877380197444106691626404993) (43456718991481467834687659375583945789237847447466308173532613938891298227949244215637271868196622563692606411651318913309245609215662415180475643924012072960) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (43456718991481467834687659375583945789237847447466308173532613938891298227949244215637271868196622563692606411651318913309245609215662415180475643924012072960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1190166207582 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (43456718991481467834687659375583945789237847447466308173532613938891298227949244215637271868196622563692606411651318913309245609215662415180475643924012072960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((3442939441058543183425025499261723255558359046211281420443720373106778830820696074650347490188647824484345373023698364176090675609877380197444106691626404993 : Int) * 1190166207582 + (1 : Int) * 43456718991481467834687659375583945789237847447466308173532613938891298227949244215637271868196622563692606411651318913309245609215662415180475643924012072960) * (43456718991481467834687659375583945789237847447466308173532613938891298227949244215637271868196622563692606411651318913309245609215662415180475643924012072960 : Int) = (3442939441095056334877855157438315055157998929468567883956732540498084650779295614195200583299980611365767003405029815918205559904687796495573801555050630273 : Int) * 43456718991481467834687659375583945789237847447466308173532613938891298227949244215637271868196622563692606411651318913309245609215662415180475643924012072960 * 1190166207582 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G008082F03LogY * q11EdgeS003G008082F03LogH0)) + ((2 : Rat) * ((q11EdgeS003G008082F03LogY * q11EdgeS003G008082F03LogP6) / ((1 : Rat) - (q11EdgeS003G008082F03LogY ^ 2))))) + ((q11EdgeS003G008082F03LogUp - q11EdgeS003G008082F03LogDown) / q11EdgeS003G008082F03LogDown)) = N3.frac (3442939441095056334877855157438315055157998929468567883956732540498084650779295614195200583299980611365767003405029815918205559904687796495573801555050630273) (43456718991481467834687659375583945789237847447466308173532613938891298227949244215637271868196622563692606411651318913309245609215662415180475643924012072960) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G008082F03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (43456718991481467834687659375583945789237847447466308173532613938891298227949244215637271868196622563692606411651318913309245609215662415180475643924012072960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (828871135549191815084222018729857364449269246053053058119442251947236980971321949303384244312221957467891815407778146997628128227532623580560219648819200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((3442939441095056334877855157438315055157998929468567883956732540498084650779295614195200583299980611365767003405029815918205559904687796495573801555050630273 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 43456718991481467834687659375583945789237847447466308173532613938891298227949244215637271868196622563692606411651318913309245609215662415180475643924012072960) * (828871135549191815084222018729857364449269246053053058119442251947236980971321949303384244312221957467891815407778146997628128227532623580560219648819200000000000000000000 : Int) = (2938317311625501697619075367105601481491301469112711709561751549551932771065206781783683935443694653330974450765271541694221269910516455191218628627365860315534780948024253 : Int) * 43456718991481467834687659375583945789237847447466308173532613938891298227949244215637271868196622563692606411651318913309245609215662415180475643924012072960 * 100000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G008082F03LogY * q11EdgeS003G008082F03LogH0)) + ((2 : Rat) * ((q11EdgeS003G008082F03LogY * q11EdgeS003G008082F03LogP6) / ((1 : Rat) - (q11EdgeS003G008082F03LogY ^ 2))))) + ((q11EdgeS003G008082F03LogUp - q11EdgeS003G008082F03LogDown) / q11EdgeS003G008082F03LogDown)) + ((q11EdgeS003G008082F03LogK : Rat) * L2.hi)) = N3.frac (2938317311625501697619075367105601481491301469112711709561751549551932771065206781783683935443694653330974450765271541694221269910516455191218628627365860315534780948024253) (828871135549191815084222018729857364449269246053053058119442251947236980971321949303384244312221957467891815407778146997628128227532623580560219648819200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (828871135549191815084222018729857364449269246053053058119442251947236980971321949303384244312221957467891815407778146997628128227532623580560219648819200000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (3897727778982 : Int) * 828871135549191815084222018729857364449269246053053058119442251947236980971321949303384244312221957467891815407778146997628128227532623580560219648819200000000000000000000 ≤ (2938317311624805262569029591139783827484145466955237134738229688226500888213154629110600316781478432228801826508522028991999409938147129027294981991461337075523520377123907 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 550203412966874983508113525346005173040234580016549803576511686989759814639036761735243868987961687291959288486939843653028063577779900454124426000230937225412378814840832 rfl
  have hInt114 : (2938317311624805262569029591139783827484145466955237134738229688226500888213154629110600316781478432228801826508522028991999409938147129027294981991461337075523520377123907 : Int) * 1099511627776 < ((3897727778982 : Int)+1) * 828871135549191815084222018729857364449269246053053058119442251947236980971321949303384244312221957467891815407778146997628128227532623580560219648819200000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 278667722582316831576108493383852191409034666036503254542930564957477166332285187568140375324260270175932526920838303344600064649752723126435793648588262774587621185159167 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G008082F03LogY * q11EdgeS003G008082F03LogH0)) - ((2 : Rat) * ((q11EdgeS003G008082F03LogY * q11EdgeS003G008082F03LogP6) / ((1 : Rat) - (q11EdgeS003G008082F03LogY ^ 2))))) + ((q11EdgeS003G008082F03LogK : Rat) * L2.lo))) = N3.frac (3897727778982) 1099511627776 := root129_rdn_cert (3897727778982 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (828871135549191815084222018729857364449269246053053058119442251947236980971321949303384244312221957467891815407778146997628128227532623580560219648819200000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((3897727778984 : Int)-1) * 828871135549191815084222018729857364449269246053053058119442251947236980971321949303384244312221957467891815407778146997628128227532623580560219648819200000000000000000000 < (2938317311625501697619075367105601481491301469112711709561751549551932771065206781783683935443694653330974450765271541694221269910516455191218628627365860315534780948024253 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 487070712933774323913078798821812893124402983507526424504019815910926601294753949085668396397082636508346338993907326765536129298201796494772960097414380105738867156451327 rfl
  have hInt118 : (2938317311625501697619075367105601481491301469112711709561751549551932771065206781783683935443694653330974450765271541694221269910516455191218628627365860315534780948024253 : Int) * 1099511627776 ≤ (3897727778984 : Int) * 828871135549191815084222018729857364449269246053053058119442251947236980971321949303384244312221957467891815407778146997628128227532623580560219648819200000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 341800422615417491171143219908044471324866262545526633615422436036310379676568000217715847915139320959545476413870820232091998929330827085787259551404819894261132843548672 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G008082F03LogY * q11EdgeS003G008082F03LogH0)) + ((2 : Rat) * ((q11EdgeS003G008082F03LogY * q11EdgeS003G008082F03LogP6) / ((1 : Rat) - (q11EdgeS003G008082F03LogY ^ 2))))) + ((q11EdgeS003G008082F03LogUp - q11EdgeS003G008082F03LogDown) / q11EdgeS003G008082F03LogDown)) + ((q11EdgeS003G008082F03LogK : Rat) * L2.hi))) = N3.frac (3897727778984) 1099511627776 := root129_rup_cert (3897727778984 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G008082F03LogPositive.lo = N3.frac (1948863889491) (549755813888) := rfl
  have hBridge121 : q11EdgeS003G008082F03LogPositive.hi = N3.frac (487215972373) (137438953472) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (3897727778982 : Int) * 549755813888 = (1948863889491 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G008082F03LogY * q11EdgeS003G008082F03LogH0)) - ((2 : Rat) * ((q11EdgeS003G008082F03LogY * q11EdgeS003G008082F03LogP6) / ((1 : Rat) - (q11EdgeS003G008082F03LogY ^ 2))))) + ((q11EdgeS003G008082F03LogK : Rat) * L2.lo))) = q11EdgeS003G008082F03LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (3897727778984 : Int) * 137438953472 = (487215972373 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G008082F03LogY * q11EdgeS003G008082F03LogH0)) + ((2 : Rat) * ((q11EdgeS003G008082F03LogY * q11EdgeS003G008082F03LogP6) / ((1 : Rat) - (q11EdgeS003G008082F03LogY ^ 2))))) + ((q11EdgeS003G008082F03LogUp - q11EdgeS003G008082F03LogDown) / q11EdgeS003G008082F03LogDown)) + ((q11EdgeS003G008082F03LogK : Rat) * L2.hi))) = q11EdgeS003G008082F03LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G008082F03LogValue : QI := ⟨((1948863889491 : Rat) / 549755813888), ((487215972373 : Rat) / 137438953472)⟩
theorem q11EdgeS003G008082F03LogValue_exact : logI q11EdgeS003G008082F03LogArgument = q11EdgeS003G008082F03LogValue := by
  refine q11LogI082_exact q11EdgeS003G008082F03LogArgument q11EdgeS003G008082F03LogK q11EdgeS003G008082F03LogPositive q11EdgeS003G008082F03LogValue q11EdgeS003G008082F03LogK_exact q11EdgeS003G008082F03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G008082F03LogArgument = N3.frac (14134077656497998160284749991255721) (408046546151576629896168025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (408046546151576629896168025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 408046546151576629896168024999999 rfl
  have hInt7 : (0 : Int) * 408046546151576629896168025000000 < (14134077656497998160284749991255721 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14134077656497998160284749991255720 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G008082F03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G008082F03LogPositive.lo = N3.frac (1948863889491) (549755813888) := rfl
  have hBridge10 : q11EdgeS003G008082F03LogPositive.hi = N3.frac (487215972373) (137438953472) := rfl
  have hBridge11 : q11EdgeS003G008082F03LogValue.lo = N3.frac (1948863889491) (549755813888) := rfl
  have hBridge12 : q11EdgeS003G008082F03LogValue.hi = N3.frac (487215972373) (137438953472) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1948863889491 : Int) * 549755813888 = (1948863889491 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS003G008082F03LogPositive.lo = q11EdgeS003G008082F03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (487215972373 : Int) * 137438953472 = (487215972373 : Int) * 137438953472 := rfl
  have hBridge20 : q11EdgeS003G008082F03LogPositive.hi = q11EdgeS003G008082F03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G008082F03AtanMagnitude : Rat := ((118798502777490189 : Rat) / 4581854900000000)
def q11EdgeS003G008082F03AtanReduced : Rat := ((4581854900000000 : Rat) / 118798502777490189)
def q11EdgeS003G008082F03AtanRatio : Rat := ((4581854900000000 : Rat) / 118798502777490189)
def q11EdgeS003G008082F03AtanDown : Rat := ((42406281405 : Rat) / 1099511627776)
def q11EdgeS003G008082F03AtanUp : Rat := ((21203140703 : Rat) / 549755813888)
def q11EdgeS003G008082F03AtanIndex : Nat := 0
theorem q11EdgeS003G008082F03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G008082F03AtanArgument = q11EdgeS003G008082F03AtanMagnitude := by
  have hBridge1 : q11EdgeS003G008082F03AtanArgument = N3.frac (118798502777490189) (4581854900000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (4581854900000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4581854899999999 rfl
  have hInt5 : (0 : Int) * 4581854900000000 ≤ (118798502777490189 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 118798502777490189 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G008082F03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G008082F03AtanMagnitude = N3.frac (118798502777490189) (4581854900000000) := rfl
  have hInt8 : (4581854900000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4581854900000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (118798502777490189 : Int) * 4581854900000000 = (118798502777490189 : Int) * 4581854900000000 := rfl
  have hBridge11 : q11EdgeS003G008082F03AtanArgument = q11EdgeS003G008082F03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G008082F03AtanReduced_exact : q11AtanPArg082 q11EdgeS003G008082F03AtanMagnitude = q11EdgeS003G008082F03AtanReduced := by
  have hBridge1 : q11EdgeS003G008082F03AtanMagnitude = N3.frac (118798502777490189) (4581854900000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (4581854900000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4581854899999999 rfl
  have hInt5 : (1 : Int) * 4581854900000000 < (118798502777490189 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 114216647877490188 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G008082F03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4581854900000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (118798502777490189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (118798502777490189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 4581854900000000 * (118798502777490189 : Int) = (4581854900000000 : Int) * 1 * (118798502777490189 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G008082F03AtanMagnitude) = N3.frac (4581854900000000) (118798502777490189) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G008082F03AtanReduced = N3.frac (4581854900000000) (118798502777490189) := rfl
  have hInt14 : (118798502777490189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (118798502777490189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (4581854900000000 : Int) * 118798502777490189 = (4581854900000000 : Int) * 118798502777490189 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G008082F03AtanMagnitude) = q11EdgeS003G008082F03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G008082F03AtanIndex_exact : atIdx q11EdgeS003G008082F03AtanReduced = q11EdgeS003G008082F03AtanIndex := by
  have hBridge1 : q11EdgeS003G008082F03AtanReduced = N3.frac (4581854900000000) (118798502777490189) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (118798502777490189 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 118798502777490188 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (4581854900000000 : Int) * 8 < (1 : Int) * 118798502777490189 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 82143663577490188 rfl
  have hBridge13 : q11EdgeS003G008082F03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS003G008082F03AtanIndex]
theorem q11EdgeS003G008082F03AtanRatio_exact : (q11EdgeS003G008082F03AtanReduced - (q11EdgeS003G008082F03AtanIndex : Rat) / 4) / (1 + q11EdgeS003G008082F03AtanReduced * ((q11EdgeS003G008082F03AtanIndex : Rat) / 4)) = q11EdgeS003G008082F03AtanRatio := by
  have hBridge1 : q11EdgeS003G008082F03AtanReduced = N3.frac (4581854900000000) (118798502777490189) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS003G008082F03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS003G008082F03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS003G008082F03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G008082F03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (118798502777490189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (118798502777490189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((4581854900000000 : Int) * 1 - (0 : Int) * 118798502777490189) * (118798502777490189 : Int) = (4581854900000000 : Int) * 118798502777490189 * 1 := rfl
  have hBridge16 : (q11EdgeS003G008082F03AtanReduced - ((q11EdgeS003G008082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (4581854900000000) (118798502777490189) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (118798502777490189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4581854900000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 118798502777490189 * 1 := rfl
  have hBridge22 : (q11EdgeS003G008082F03AtanReduced * ((q11EdgeS003G008082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G008082F03AtanReduced * ((q11EdgeS003G008082F03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (118798502777490189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (118798502777490189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (4581854900000000 : Int) * 1 * (118798502777490189 : Int) = (4581854900000000 : Int) * 118798502777490189 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G008082F03AtanReduced - ((q11EdgeS003G008082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G008082F03AtanReduced * ((q11EdgeS003G008082F03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (4581854900000000) (118798502777490189) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G008082F03AtanRatio = N3.frac (4581854900000000) (118798502777490189) := rfl
  have hInt35 : (118798502777490189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (118798502777490189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (4581854900000000 : Int) * 118798502777490189 = (4581854900000000 : Int) * 118798502777490189 := rfl
  have hBridge38 : ((q11EdgeS003G008082F03AtanReduced - ((q11EdgeS003G008082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G008082F03AtanReduced * ((q11EdgeS003G008082F03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G008082F03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G008082F03AtanDown_exact : rdn q11EdgeS003G008082F03AtanRatio = q11EdgeS003G008082F03AtanDown := by
  have hBridge1 : q11EdgeS003G008082F03AtanRatio = N3.frac (4581854900000000) (118798502777490189) := rfl
  have hInt2 : 0 < (118798502777490189 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (42406281405 : Int) * 118798502777490189 ≤ (4581854900000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 57518648039364455 rfl
  have hInt4 : (4581854900000000 : Int) * 1099511627776 < ((42406281405 : Int)+1) * 118798502777490189 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 61279854738125733 rfl
  have hBridge5 : (rdn q11EdgeS003G008082F03AtanRatio) = N3.frac (42406281405) 1099511627776 := root129_rdn_cert (42406281405 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G008082F03AtanDown = N3.frac (42406281405) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (42406281405 : Int) * 1099511627776 = (42406281405 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G008082F03AtanRatio) = q11EdgeS003G008082F03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G008082F03AtanUp_exact : rup q11EdgeS003G008082F03AtanRatio = q11EdgeS003G008082F03AtanUp := by
  have hBridge1 : q11EdgeS003G008082F03AtanRatio = N3.frac (4581854900000000) (118798502777490189) := rfl
  have hInt2 : 0 < (118798502777490189 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((42406281406 : Int)-1) * 118798502777490189 < (4581854900000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 57518648039364454 rfl
  have hInt4 : (4581854900000000 : Int) * 1099511627776 ≤ (42406281406 : Int) * 118798502777490189 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 61279854738125734 rfl
  have hBridge5 : (rup q11EdgeS003G008082F03AtanRatio) = N3.frac (42406281406) 1099511627776 := root129_rup_cert (42406281406 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G008082F03AtanUp = N3.frac (21203140703) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (42406281406 : Int) * 549755813888 = (21203140703 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G008082F03AtanRatio) = q11EdgeS003G008082F03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G008082F03AtanH0 : Rat := ((198734739509997137177857666090454926752673215257685882303595165760573187478972046380147965056142610322791137628834567818977 : Rat) / (77 * 2 ^ 400))
def q11EdgeS003G008082F03AtanH1 : Rat := ((164324365915082294892475092202064396671668632338167882867406516250668278175922375009316784118329397 : Rat) / (231 * 2 ^ 320))
def q11EdgeS003G008082F03AtanH2 : Rat := ((135902839598701076351018755235421919610965534041926353698653117215500913877 : Rat) / (385 * 2 ^ 240))
def q11EdgeS003G008082F03AtanH3 : Rat := ((16057940848646038524286042984169582238050918361911 : Rat) / (77 * 2 ^ 160))
def q11EdgeS003G008082F03AtanH4 : Rat := ((13281999381437520482801711 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G008082F03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G008082F03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G008082F03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G008082F03AtanP1 : Rat := ((1798292702600048774025 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G008082F03AtanP2 : Rat := ((3233856644224587466706467862308905514700625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G008082F03AtanP3 : Rat := ((5815420804563757805078473439146242202010208912274421646151265625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G008082F03AtanP4 : Rat := ((10457828795395510078786119318801891368677596492440392915889042844639958047983375390625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G008082F03AtanP5 : Rat := ((18806237207800404325888941777667794689524156210882577811428263538849871477131575151507193245475886728515625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G008082F03AtanP6 : Rat := ((33819119134152984152459285443931867852599810293912488102201258697425614521685144827101547407122026558784870439614318789306640625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G008082F03AtanH6_exact : hsum (-q11EdgeS003G008082F03AtanDown ^ 2) 6 0 = q11EdgeS003G008082F03AtanH6 := by
  have hBridge1 : q11EdgeS003G008082F03AtanDown = N3.frac (42406281405) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (42406281405 : Int) * (42406281405 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1798292702600048774025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G008082F03AtanDown * q11EdgeS003G008082F03AtanDown) = N3.frac (1798292702600048774025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082F03AtanDown ^ 2) = (q11EdgeS003G008082F03AtanDown * q11EdgeS003G008082F03AtanDown) := pow_two q11EdgeS003G008082F03AtanDown
  have hBridge8 : (q11EdgeS003G008082F03AtanDown ^ 2) = N3.frac (1798292702600048774025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G008082F03AtanDown ^ 2)) = N3.frac (-1798292702600048774025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1798292702600048774025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G008082F03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G008082F03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G008082F03AtanH5_exact : hsum (-q11EdgeS003G008082F03AtanDown ^ 2) 5 1 = q11EdgeS003G008082F03AtanH5 := by
  have hBridge1 : q11EdgeS003G008082F03AtanDown = N3.frac (42406281405) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (42406281405 : Int) * (42406281405 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1798292702600048774025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G008082F03AtanDown * q11EdgeS003G008082F03AtanDown) = N3.frac (1798292702600048774025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082F03AtanDown ^ 2) = (q11EdgeS003G008082F03AtanDown * q11EdgeS003G008082F03AtanDown) := pow_two q11EdgeS003G008082F03AtanDown
  have hBridge8 : (q11EdgeS003G008082F03AtanDown ^ 2) = N3.frac (1798292702600048774025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G008082F03AtanDown ^ 2)) = N3.frac (-1798292702600048774025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1798292702600048774025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G008082F03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G008082F03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1798292702600048774025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G008082F03AtanDown ^ 2)) * q11EdgeS003G008082F03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G008082F03AtanDown ^ 2)) * q11EdgeS003G008082F03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G008082F03AtanDown ^ 2)) * q11EdgeS003G008082F03AtanH6)) = q11EdgeS003G008082F03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G008082F03AtanDown ^ 2) 5 0 q11EdgeS003G008082F03AtanH6 q11EdgeS003G008082F03AtanH5 q11EdgeS003G008082F03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_f0f8ce6c9e9c9604 : q11EdgeS003G008082F03AtanH4 = N3.frac (13281999381437520482801711) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G008082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G008082F03AtanH4_exact : hsum (-q11EdgeS003G008082F03AtanDown ^ 2) 4 2 = q11EdgeS003G008082F03AtanH4 := by
  have hBridge1 : q11EdgeS003G008082F03AtanDown = N3.frac (42406281405) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (42406281405 : Int) * (42406281405 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1798292702600048774025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G008082F03AtanDown * q11EdgeS003G008082F03AtanDown) = N3.frac (1798292702600048774025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082F03AtanDown ^ 2) = (q11EdgeS003G008082F03AtanDown * q11EdgeS003G008082F03AtanDown) := pow_two q11EdgeS003G008082F03AtanDown
  have hBridge8 : (q11EdgeS003G008082F03AtanDown ^ 2) = N3.frac (1798292702600048774025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G008082F03AtanDown ^ 2)) = N3.frac (-1798292702600048774025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1798292702600048774025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G008082F03AtanH4 = N3.frac (13281999381437520482801711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f0f8ce6c9e9c9604
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G008082F03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1798292702600048774025 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-1798292702600048774025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G008082F03AtanDown ^ 2)) * q11EdgeS003G008082F03AtanH5) = N3.frac (-1798292702600048774025) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-1798292702600048774025 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13281999381437520482801711 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G008082F03AtanDown ^ 2)) * q11EdgeS003G008082F03AtanH5)) = N3.frac (13281999381437520482801711) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13281999381437520482801711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13281999381437520482801711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G008082F03AtanDown ^ 2)) * q11EdgeS003G008082F03AtanH5)) = q11EdgeS003G008082F03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G008082F03AtanDown ^ 2) 4 1 q11EdgeS003G008082F03AtanH5 q11EdgeS003G008082F03AtanH4 q11EdgeS003G008082F03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_b132b0b74d0002ab : q11EdgeS003G008082F03AtanH3 = N3.frac (16057940848646038524286042984169582238050918361911) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G008082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G008082F03AtanH3_exact : hsum (-q11EdgeS003G008082F03AtanDown ^ 2) 3 3 = q11EdgeS003G008082F03AtanH3 := by
  have hBridge1 : q11EdgeS003G008082F03AtanDown = N3.frac (42406281405) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (42406281405 : Int) * (42406281405 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1798292702600048774025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G008082F03AtanDown * q11EdgeS003G008082F03AtanDown) = N3.frac (1798292702600048774025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082F03AtanDown ^ 2) = (q11EdgeS003G008082F03AtanDown * q11EdgeS003G008082F03AtanDown) := pow_two q11EdgeS003G008082F03AtanDown
  have hBridge8 : (q11EdgeS003G008082F03AtanDown ^ 2) = N3.frac (1798292702600048774025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G008082F03AtanDown ^ 2)) = N3.frac (-1798292702600048774025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1798292702600048774025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G008082F03AtanH3 = N3.frac (16057940848646038524286042984169582238050918361911) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b132b0b74d0002ab
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G008082F03AtanH4 = N3.frac (13281999381437520482801711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f0f8ce6c9e9c9604
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1798292702600048774025 : Int) * (13281999381437520482801711 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-2653880284841939422070025101361568309191372975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G008082F03AtanDown ^ 2)) * q11EdgeS003G008082F03AtanH4) = N3.frac (-2653880284841939422070025101361568309191372975) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-2653880284841939422070025101361568309191372975 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16057940848646038524286042984169582238050918361911 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G008082F03AtanDown ^ 2)) * q11EdgeS003G008082F03AtanH4)) = N3.frac (16057940848646038524286042984169582238050918361911) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16057940848646038524286042984169582238050918361911 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16057940848646038524286042984169582238050918361911 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G008082F03AtanDown ^ 2)) * q11EdgeS003G008082F03AtanH4)) = q11EdgeS003G008082F03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G008082F03AtanDown ^ 2) 3 2 q11EdgeS003G008082F03AtanH4 q11EdgeS003G008082F03AtanH3 q11EdgeS003G008082F03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_d1ca41931af9a697 : q11EdgeS003G008082F03AtanH2 = N3.frac (135902839598701076351018755235421919610965534041926353698653117215500913877) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G008082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G008082F03AtanH2_exact : hsum (-q11EdgeS003G008082F03AtanDown ^ 2) 2 4 = q11EdgeS003G008082F03AtanH2 := by
  have hBridge1 : q11EdgeS003G008082F03AtanDown = N3.frac (42406281405) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (42406281405 : Int) * (42406281405 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1798292702600048774025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G008082F03AtanDown * q11EdgeS003G008082F03AtanDown) = N3.frac (1798292702600048774025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082F03AtanDown ^ 2) = (q11EdgeS003G008082F03AtanDown * q11EdgeS003G008082F03AtanDown) := pow_two q11EdgeS003G008082F03AtanDown
  have hBridge8 : (q11EdgeS003G008082F03AtanDown ^ 2) = N3.frac (1798292702600048774025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G008082F03AtanDown ^ 2)) = N3.frac (-1798292702600048774025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1798292702600048774025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G008082F03AtanH2 = N3.frac (135902839598701076351018755235421919610965534041926353698653117215500913877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d1ca41931af9a697
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G008082F03AtanH3 = N3.frac (16057940848646038524286042984169582238050918361911) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b132b0b74d0002ab
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-1798292702600048774025 : Int) * (16057940848646038524286042984169582238050918361911 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-28876877846903405379030464356561221550145203499261215342112056806161775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G008082F03AtanDown ^ 2)) * q11EdgeS003G008082F03AtanH3) = N3.frac (-28876877846903405379030464356561221550145203499261215342112056806161775) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-28876877846903405379030464356561221550145203499261215342112056806161775 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135902839598701076351018755235421919610965534041926353698653117215500913877 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G008082F03AtanDown ^ 2)) * q11EdgeS003G008082F03AtanH3)) = N3.frac (135902839598701076351018755235421919610965534041926353698653117215500913877) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135902839598701076351018755235421919610965534041926353698653117215500913877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135902839598701076351018755235421919610965534041926353698653117215500913877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G008082F03AtanDown ^ 2)) * q11EdgeS003G008082F03AtanH3)) = q11EdgeS003G008082F03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G008082F03AtanDown ^ 2) 2 3 q11EdgeS003G008082F03AtanH3 q11EdgeS003G008082F03AtanH2 q11EdgeS003G008082F03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_cf3d6ca9bc60de37 : q11EdgeS003G008082F03AtanH1 = N3.frac (164324365915082294892475092202064396671668632338167882867406516250668278175922375009316784118329397) (((231 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G008082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G008082F03AtanH1_exact : hsum (-q11EdgeS003G008082F03AtanDown ^ 2) 1 5 = q11EdgeS003G008082F03AtanH1 := by
  have hBridge1 : q11EdgeS003G008082F03AtanDown = N3.frac (42406281405) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (42406281405 : Int) * (42406281405 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1798292702600048774025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G008082F03AtanDown * q11EdgeS003G008082F03AtanDown) = N3.frac (1798292702600048774025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082F03AtanDown ^ 2) = (q11EdgeS003G008082F03AtanDown * q11EdgeS003G008082F03AtanDown) := pow_two q11EdgeS003G008082F03AtanDown
  have hBridge8 : (q11EdgeS003G008082F03AtanDown ^ 2) = N3.frac (1798292702600048774025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G008082F03AtanDown ^ 2)) = N3.frac (-1798292702600048774025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1798292702600048774025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G008082F03AtanH1 = N3.frac (164324365915082294892475092202064396671668632338167882867406516250668278175922375009316784118329397) (((231 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_cf3d6ca9bc60de37
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G008082F03AtanH2 = N3.frac (135902839598701076351018755235421919610965534041926353698653117215500913877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d1ca41931af9a697
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((77 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-1798292702600048774025 : Int) * (135902839598701076351018755235421919610965534041926353698653117215500913877 : Int) * (((77 * 2 ^ 320 : Nat) : Int) : Int) = (-48878616942593817313859724330372050913205294431460139505229183880880236395649114150432191928985 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G008082F03AtanDown ^ 2)) * q11EdgeS003G008082F03AtanH2) = N3.frac (-48878616942593817313859724330372050913205294431460139505229183880880236395649114150432191928985) (((77 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 320 : Nat) : Int) + (-48878616942593817313859724330372050913205294431460139505229183880880236395649114150432191928985 : Int) * 3) * (((231 * 2 ^ 320 : Nat) : Int) : Int) = (164324365915082294892475092202064396671668632338167882867406516250668278175922375009316784118329397 : Int) * 3 * ((77 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G008082F03AtanDown ^ 2)) * q11EdgeS003G008082F03AtanH2)) = N3.frac (164324365915082294892475092202064396671668632338167882867406516250668278175922375009316784118329397) (((231 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt31 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt32 : (164324365915082294892475092202064396671668632338167882867406516250668278175922375009316784118329397 : Int) * ((231 * 2 ^ 320 : Nat) : Int) = (164324365915082294892475092202064396671668632338167882867406516250668278175922375009316784118329397 : Int) * ((231 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G008082F03AtanDown ^ 2)) * q11EdgeS003G008082F03AtanH2)) = q11EdgeS003G008082F03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G008082F03AtanDown ^ 2) 1 4 q11EdgeS003G008082F03AtanH2 q11EdgeS003G008082F03AtanH1 q11EdgeS003G008082F03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_96f2fbe127114ff8 : q11EdgeS003G008082F03AtanH0 = N3.frac (198734739509997137177857666090454926752673215257685882303595165760573187478972046380147965056142610322791137628834567818977) (((77 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G008082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G008082F03AtanH0_exact : hsum (-q11EdgeS003G008082F03AtanDown ^ 2) 0 6 = q11EdgeS003G008082F03AtanH0 := by
  have hBridge1 : q11EdgeS003G008082F03AtanDown = N3.frac (42406281405) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (42406281405 : Int) * (42406281405 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1798292702600048774025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G008082F03AtanDown * q11EdgeS003G008082F03AtanDown) = N3.frac (1798292702600048774025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082F03AtanDown ^ 2) = (q11EdgeS003G008082F03AtanDown * q11EdgeS003G008082F03AtanDown) := pow_two q11EdgeS003G008082F03AtanDown
  have hBridge8 : (q11EdgeS003G008082F03AtanDown ^ 2) = N3.frac (1798292702600048774025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G008082F03AtanDown ^ 2)) = N3.frac (-1798292702600048774025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1798292702600048774025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G008082F03AtanH0 = N3.frac (198734739509997137177857666090454926752673215257685882303595165760573187478972046380147965056142610322791137628834567818977) (((77 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_96f2fbe127114ff8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G008082F03AtanH1 = N3.frac (164324365915082294892475092202064396671668632338167882867406516250668278175922375009316784118329397) (((231 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_cf3d6ca9bc60de37
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt22 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-1798292702600048774025 : Int) * (164324365915082294892475092202064396671668632338167882867406516250668278175922375009316784118329397 : Int) * (((77 * 2 ^ 400 : Nat) : Int) : Int) = (-98501102694824225648110153776987570714130790164328184365604693056679416324725606334727146428002697773406613066989170975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((231 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G008082F03AtanDown ^ 2)) * q11EdgeS003G008082F03AtanH1) = N3.frac (-98501102694824225648110153776987570714130790164328184365604693056679416324725606334727146428002697773406613066989170975) (((77 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 400 : Nat) : Int) + (-98501102694824225648110153776987570714130790164328184365604693056679416324725606334727146428002697773406613066989170975 : Int) * 1) * (((77 * 2 ^ 400 : Nat) : Int) : Int) = (198734739509997137177857666090454926752673215257685882303595165760573187478972046380147965056142610322791137628834567818977 : Int) * 1 * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G008082F03AtanDown ^ 2)) * q11EdgeS003G008082F03AtanH1)) = N3.frac (198734739509997137177857666090454926752673215257685882303595165760573187478972046380147965056142610322791137628834567818977) (((77 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (198734739509997137177857666090454926752673215257685882303595165760573187478972046380147965056142610322791137628834567818977 : Int) * ((77 * 2 ^ 400 : Nat) : Int) = (198734739509997137177857666090454926752673215257685882303595165760573187478972046380147965056142610322791137628834567818977 : Int) * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G008082F03AtanDown ^ 2)) * q11EdgeS003G008082F03AtanH1)) = q11EdgeS003G008082F03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G008082F03AtanDown ^ 2) 0 5 q11EdgeS003G008082F03AtanH1 q11EdgeS003G008082F03AtanH0 q11EdgeS003G008082F03AtanH1_exact hBridge33
theorem q11EdgeS003G008082F03AtanP0_exact : (q11EdgeS003G008082F03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G008082F03AtanP0 := by
  have hBridge1 : q11EdgeS003G008082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G008082F03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_50831ba8099720be : q11EdgeS003G008082F03AtanP1 = N3.frac (1798292702600048774025) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G008082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G008082F03AtanP1_exact : (q11EdgeS003G008082F03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G008082F03AtanP1 := by
  have hBridge1 : q11EdgeS003G008082F03AtanP1 = N3.frac (1798292702600048774025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_50831ba8099720be
  have hBridge2 : q11EdgeS003G008082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G008082F03AtanDown = N3.frac (42406281405) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (42406281405 : Int) * (42406281405 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1798292702600048774025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G008082F03AtanDown * q11EdgeS003G008082F03AtanDown) = N3.frac (1798292702600048774025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G008082F03AtanDown ^ 2) = (q11EdgeS003G008082F03AtanDown * q11EdgeS003G008082F03AtanDown) := pow_two q11EdgeS003G008082F03AtanDown
  have hBridge10 : (q11EdgeS003G008082F03AtanDown ^ 2) = N3.frac (1798292702600048774025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1798292702600048774025 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1798292702600048774025 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G008082F03AtanP0 * (q11EdgeS003G008082F03AtanDown ^ 2)) = N3.frac (1798292702600048774025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1798292702600048774025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (1798292702600048774025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G008082F03AtanP0 * (q11EdgeS003G008082F03AtanDown ^ 2)) = q11EdgeS003G008082F03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G008082F03AtanDown ^ 2) 0 q11EdgeS003G008082F03AtanP0 q11EdgeS003G008082F03AtanP1 q11EdgeS003G008082F03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_d4949384d805cc22 : q11EdgeS003G008082F03AtanP2 = N3.frac (3233856644224587466706467862308905514700625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G008082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G008082F03AtanP2_exact : (q11EdgeS003G008082F03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G008082F03AtanP2 := by
  have hBridge1 : q11EdgeS003G008082F03AtanP2 = N3.frac (3233856644224587466706467862308905514700625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d4949384d805cc22
  have hBridge2 : q11EdgeS003G008082F03AtanP1 = N3.frac (1798292702600048774025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_50831ba8099720be
  have hBridge3 : q11EdgeS003G008082F03AtanDown = N3.frac (42406281405) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (42406281405 : Int) * (42406281405 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1798292702600048774025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G008082F03AtanDown * q11EdgeS003G008082F03AtanDown) = N3.frac (1798292702600048774025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G008082F03AtanDown ^ 2) = (q11EdgeS003G008082F03AtanDown * q11EdgeS003G008082F03AtanDown) := pow_two q11EdgeS003G008082F03AtanDown
  have hBridge10 : (q11EdgeS003G008082F03AtanDown ^ 2) = N3.frac (1798292702600048774025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1798292702600048774025 : Int) * (1798292702600048774025 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (3233856644224587466706467862308905514700625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G008082F03AtanP1 * (q11EdgeS003G008082F03AtanDown ^ 2)) = N3.frac (3233856644224587466706467862308905514700625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3233856644224587466706467862308905514700625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (3233856644224587466706467862308905514700625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G008082F03AtanP1 * (q11EdgeS003G008082F03AtanDown ^ 2)) = q11EdgeS003G008082F03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G008082F03AtanDown ^ 2) 1 q11EdgeS003G008082F03AtanP1 q11EdgeS003G008082F03AtanP2 q11EdgeS003G008082F03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_82ffe6b53f0b74dd : q11EdgeS003G008082F03AtanP3 = N3.frac (5815420804563757805078473439146242202010208912274421646151265625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G008082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G008082F03AtanP3_exact : (q11EdgeS003G008082F03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G008082F03AtanP3 := by
  have hBridge1 : q11EdgeS003G008082F03AtanP3 = N3.frac (5815420804563757805078473439146242202010208912274421646151265625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_82ffe6b53f0b74dd
  have hBridge2 : q11EdgeS003G008082F03AtanP2 = N3.frac (3233856644224587466706467862308905514700625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d4949384d805cc22
  have hBridge3 : q11EdgeS003G008082F03AtanDown = N3.frac (42406281405) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (42406281405 : Int) * (42406281405 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1798292702600048774025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G008082F03AtanDown * q11EdgeS003G008082F03AtanDown) = N3.frac (1798292702600048774025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G008082F03AtanDown ^ 2) = (q11EdgeS003G008082F03AtanDown * q11EdgeS003G008082F03AtanDown) := pow_two q11EdgeS003G008082F03AtanDown
  have hBridge10 : (q11EdgeS003G008082F03AtanDown ^ 2) = N3.frac (1798292702600048774025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3233856644224587466706467862308905514700625 : Int) * (1798292702600048774025 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (5815420804563757805078473439146242202010208912274421646151265625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G008082F03AtanP2 * (q11EdgeS003G008082F03AtanDown ^ 2)) = N3.frac (5815420804563757805078473439146242202010208912274421646151265625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5815420804563757805078473439146242202010208912274421646151265625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (5815420804563757805078473439146242202010208912274421646151265625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G008082F03AtanP2 * (q11EdgeS003G008082F03AtanDown ^ 2)) = q11EdgeS003G008082F03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G008082F03AtanDown ^ 2) 2 q11EdgeS003G008082F03AtanP2 q11EdgeS003G008082F03AtanP3 q11EdgeS003G008082F03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_c89ae17e87d6008c : q11EdgeS003G008082F03AtanP4 = N3.frac (10457828795395510078786119318801891368677596492440392915889042844639958047983375390625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G008082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G008082F03AtanP4_exact : (q11EdgeS003G008082F03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G008082F03AtanP4 := by
  have hBridge1 : q11EdgeS003G008082F03AtanP4 = N3.frac (10457828795395510078786119318801891368677596492440392915889042844639958047983375390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c89ae17e87d6008c
  have hBridge2 : q11EdgeS003G008082F03AtanP3 = N3.frac (5815420804563757805078473439146242202010208912274421646151265625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_82ffe6b53f0b74dd
  have hBridge3 : q11EdgeS003G008082F03AtanDown = N3.frac (42406281405) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (42406281405 : Int) * (42406281405 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1798292702600048774025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G008082F03AtanDown * q11EdgeS003G008082F03AtanDown) = N3.frac (1798292702600048774025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G008082F03AtanDown ^ 2) = (q11EdgeS003G008082F03AtanDown * q11EdgeS003G008082F03AtanDown) := pow_two q11EdgeS003G008082F03AtanDown
  have hBridge10 : (q11EdgeS003G008082F03AtanDown ^ 2) = N3.frac (1798292702600048774025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5815420804563757805078473439146242202010208912274421646151265625 : Int) * (1798292702600048774025 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (10457828795395510078786119318801891368677596492440392915889042844639958047983375390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G008082F03AtanP3 * (q11EdgeS003G008082F03AtanDown ^ 2)) = N3.frac (10457828795395510078786119318801891368677596492440392915889042844639958047983375390625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10457828795395510078786119318801891368677596492440392915889042844639958047983375390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (10457828795395510078786119318801891368677596492440392915889042844639958047983375390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G008082F03AtanP3 * (q11EdgeS003G008082F03AtanDown ^ 2)) = q11EdgeS003G008082F03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G008082F03AtanDown ^ 2) 3 q11EdgeS003G008082F03AtanP3 q11EdgeS003G008082F03AtanP4 q11EdgeS003G008082F03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_a99338f9a6fa117d : q11EdgeS003G008082F03AtanP5 = N3.frac (18806237207800404325888941777667794689524156210882577811428263538849871477131575151507193245475886728515625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G008082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G008082F03AtanP5_exact : (q11EdgeS003G008082F03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G008082F03AtanP5 := by
  have hBridge1 : q11EdgeS003G008082F03AtanP5 = N3.frac (18806237207800404325888941777667794689524156210882577811428263538849871477131575151507193245475886728515625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a99338f9a6fa117d
  have hBridge2 : q11EdgeS003G008082F03AtanP4 = N3.frac (10457828795395510078786119318801891368677596492440392915889042844639958047983375390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c89ae17e87d6008c
  have hBridge3 : q11EdgeS003G008082F03AtanDown = N3.frac (42406281405) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (42406281405 : Int) * (42406281405 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1798292702600048774025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G008082F03AtanDown * q11EdgeS003G008082F03AtanDown) = N3.frac (1798292702600048774025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G008082F03AtanDown ^ 2) = (q11EdgeS003G008082F03AtanDown * q11EdgeS003G008082F03AtanDown) := pow_two q11EdgeS003G008082F03AtanDown
  have hBridge10 : (q11EdgeS003G008082F03AtanDown ^ 2) = N3.frac (1798292702600048774025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10457828795395510078786119318801891368677596492440392915889042844639958047983375390625 : Int) * (1798292702600048774025 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (18806237207800404325888941777667794689524156210882577811428263538849871477131575151507193245475886728515625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G008082F03AtanP4 * (q11EdgeS003G008082F03AtanDown ^ 2)) = N3.frac (18806237207800404325888941777667794689524156210882577811428263538849871477131575151507193245475886728515625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (18806237207800404325888941777667794689524156210882577811428263538849871477131575151507193245475886728515625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (18806237207800404325888941777667794689524156210882577811428263538849871477131575151507193245475886728515625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G008082F03AtanP4 * (q11EdgeS003G008082F03AtanDown ^ 2)) = q11EdgeS003G008082F03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G008082F03AtanDown ^ 2) 4 q11EdgeS003G008082F03AtanP4 q11EdgeS003G008082F03AtanP5 q11EdgeS003G008082F03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_e461cb713c613a65 : q11EdgeS003G008082F03AtanP6 = N3.frac (33819119134152984152459285443931867852599810293912488102201258697425614521685144827101547407122026558784870439614318789306640625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G008082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G008082F03AtanP6_exact : (q11EdgeS003G008082F03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G008082F03AtanP6 := by
  have hBridge1 : q11EdgeS003G008082F03AtanP6 = N3.frac (33819119134152984152459285443931867852599810293912488102201258697425614521685144827101547407122026558784870439614318789306640625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_e461cb713c613a65
  have hBridge2 : q11EdgeS003G008082F03AtanP5 = N3.frac (18806237207800404325888941777667794689524156210882577811428263538849871477131575151507193245475886728515625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a99338f9a6fa117d
  have hBridge3 : q11EdgeS003G008082F03AtanDown = N3.frac (42406281405) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (42406281405 : Int) * (42406281405 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1798292702600048774025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G008082F03AtanDown * q11EdgeS003G008082F03AtanDown) = N3.frac (1798292702600048774025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G008082F03AtanDown ^ 2) = (q11EdgeS003G008082F03AtanDown * q11EdgeS003G008082F03AtanDown) := pow_two q11EdgeS003G008082F03AtanDown
  have hBridge10 : (q11EdgeS003G008082F03AtanDown ^ 2) = N3.frac (1798292702600048774025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (18806237207800404325888941777667794689524156210882577811428263538849871477131575151507193245475886728515625 : Int) * (1798292702600048774025 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (33819119134152984152459285443931867852599810293912488102201258697425614521685144827101547407122026558784870439614318789306640625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G008082F03AtanP5 * (q11EdgeS003G008082F03AtanDown ^ 2)) = N3.frac (33819119134152984152459285443931867852599810293912488102201258697425614521685144827101547407122026558784870439614318789306640625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (33819119134152984152459285443931867852599810293912488102201258697425614521685144827101547407122026558784870439614318789306640625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (33819119134152984152459285443931867852599810293912488102201258697425614521685144827101547407122026558784870439614318789306640625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G008082F03AtanP5 * (q11EdgeS003G008082F03AtanDown ^ 2)) = q11EdgeS003G008082F03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G008082F03AtanDown ^ 2) 5 q11EdgeS003G008082F03AtanP5 q11EdgeS003G008082F03AtanP6 q11EdgeS003G008082F03AtanP5_exact hBridge19
def q11EdgeS003G008082F03AtanSeries : QI := ⟨((132448482337840818505456418217548551417017653931942370267932732873301350541705450932260457091472961812427496800927381421967124311400430800866695337782409417655 : Rat) / (1001 * 2 ^ 520)), ((132448482340965689025180761203466684656653471130448368230651943885994750909762238388127133680305136078916288902092541131579760911606407010515974216933087915081 : Rat) / (1001 * 2 ^ 520))⟩
def q11EdgeS003G008082F03AtanShifted : QI := ⟨((132448482337840818505456418217548551417017653931942370267932732873301350541705450932260457091472961812427496800927381421967124311400430800866695337782409417655 : Rat) / (1001 * 2 ^ 520)), ((132448482340965689025180761203466684656653471130448368230651943885994750909762238388127133680305136078916288902092541131579760911606407010515974216933087915081 : Rat) / (1001 * 2 ^ 520))⟩
def q11EdgeS003G008082F03AtanPositive : QI := ⟨((502065905713565581178241774803097787887113281296930655698263496684733281156167934149406210341008164450695680818305722792565909189174974444204486440659613038218484310426812423 : Rat) / (95462799072265625 * 2 ^ 520)), ((502065905713863592055555722397778095661788462108641698530536595902272307622067061371703735594808061505074714631965433651239321571249631603712922324574557629604036383504826361 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS003G008082F03AtanValue : QI := ⟨((1684723552655 : Rat) / 1099511627776), ((1684723552657 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_b682503e028849f8 : q11EdgeS003G008082F03AtanSeries.lo = N3.frac (132448482337840818505456418217548551417017653931942370267932732873301350541705450932260457091472961812427496800927381421967124311400430800866695337782409417655) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G008082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_90026a7c2aa44aa1 : q11EdgeS003G008082F03AtanSeries.hi = N3.frac (132448482340965689025180761203466684656653471130448368230651943885994750909762238388127133680305136078916288902092541131579760911606407010515974216933087915081) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G008082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G008082F03AtanSeries_exact : atser q11EdgeS003G008082F03AtanRatio = q11EdgeS003G008082F03AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G008082F03AtanRatio q11EdgeS003G008082F03AtanDown q11EdgeS003G008082F03AtanUp q11EdgeS003G008082F03AtanH0 q11EdgeS003G008082F03AtanP6 q11EdgeS003G008082F03AtanSeries
    q11EdgeS003G008082F03AtanDown_exact q11EdgeS003G008082F03AtanUp_exact q11EdgeS003G008082F03AtanH0_exact q11EdgeS003G008082F03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G008082F03AtanDown = N3.frac (42406281405) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G008082F03AtanUp = N3.frac (21203140703) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G008082F03AtanH0 = N3.frac (198734739509997137177857666090454926752673215257685882303595165760573187478972046380147965056142610322791137628834567818977) (((77 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_96f2fbe127114ff8
  have hBridge7 : q11EdgeS003G008082F03AtanP6 = N3.frac (33819119134152984152459285443931867852599810293912488102201258697425614521685144827101547407122026558784870439614318789306640625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_e461cb713c613a65
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (42406281405 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 42406281405 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G008082F03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt14 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt15 : (42406281405 : Int) * (198734739509997137177857666090454926752673215257685882303595165760573187478972046380147965056142610322791137628834567818977 : Int) * (((77 * 2 ^ 440 : Nat) : Int) : Int) = (8427601288610310409908619723268357808342523202223567114061966242440487442331111118925266211708890157159538867328443125123095761222685 : Int) * 1099511627776 * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G008082F03AtanDown * q11EdgeS003G008082F03AtanH0) = N3.frac (8427601288610310409908619723268357808342523202223567114061966242440487442331111118925266211708890157159538867328443125123095761222685) (((77 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (42406281405 : Int) * (33819119134152984152459285443931867852599810293912488102201258697425614521685144827101547407122026558784870439614318789306640625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1434143082872111392289693881340595137804620616173268728905660976268234358461634726346248289857364759425714990718750862246716307178955078125 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G008082F03AtanDown * q11EdgeS003G008082F03AtanP6) = N3.frac (1434143082872111392289693881340595137804620616173268728905660976268234358461634726346248289857364759425714990718750862246716307178955078125) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1434143082872111392289693881340595137804620616173268728905660976268234358461634726346248289857364759425714990718750862246716307178955078125 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (1434143082872111392289693881340595137804620616173268728905660976268234358461634726346248289857364759425714990718750862246716307178955078125 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G008082F03AtanDown * q11EdgeS003G008082F03AtanP6) / (13 : Rat)) = N3.frac (1434143082872111392289693881340595137804620616173268728905660976268234358461634726346248289857364759425714990718750862246716307178955078125) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt32 : ((8427601288610310409908619723268357808342523202223567114061966242440487442331111118925266211708890157159538867328443125123095761222685 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (1434143082872111392289693881340595137804620616173268728905660976268234358461634726346248289857364759425714990718750862246716307178955078125 : Int) * ((77 * 2 ^ 440 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (132448482337840818505456418217548551417017653931942370267932732873301350541705450932260457091472961812427496800927381421967124311400430800866695337782409417655 : Int) * ((77 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G008082F03AtanDown * q11EdgeS003G008082F03AtanH0) - ((q11EdgeS003G008082F03AtanDown * q11EdgeS003G008082F03AtanP6) / (13 : Rat))) = N3.frac (132448482337840818505456418217548551417017653931942370267932732873301350541705450932260457091472961812427496800927381421967124311400430800866695337782409417655) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt37 : ((8427601288610310409908619723268357808342523202223567114061966242440487442331111118925266211708890157159538867328443125123095761222685 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (1434143082872111392289693881340595137804620616173268728905660976268234358461634726346248289857364759425714990718750862246716307178955078125 : Int) * ((77 * 2 ^ 440 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (132448482337840818726314452979853705829630511658394021489844307763984734793177241277568548294564709669749733438961554373527232882088063586861006643341491448905 : Int) * ((77 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G008082F03AtanDown * q11EdgeS003G008082F03AtanH0) + ((q11EdgeS003G008082F03AtanDown * q11EdgeS003G008082F03AtanP6) / (13 : Rat))) = N3.frac (132448482337840818726314452979853705829630511658394021489844307763984734793177241277568548294564709669749733438961554373527232882088063586861006643341491448905) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((21203140703 : Int) * 1099511627776 - (42406281405 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS003G008082F03AtanUp - q11EdgeS003G008082F03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt47 : ((132448482337840818726314452979853705829630511658394021489844307763984734793177241277568548294564709669749733438961554373527232882088063586861006643341491448905 : Int) * 1099511627776 + (1 : Int) * ((1001 * 2 ^ 520 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (132448482340965689025180761203466684656653471130448368230651943885994750909762238388127133680305136078916288902092541131579760911606407010515974216933087915081 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G008082F03AtanDown * q11EdgeS003G008082F03AtanH0) + ((q11EdgeS003G008082F03AtanDown * q11EdgeS003G008082F03AtanP6) / (13 : Rat))) + (q11EdgeS003G008082F03AtanUp - q11EdgeS003G008082F03AtanDown)) = N3.frac (132448482340965689025180761203466684656653471130448368230651943885994750909762238388127133680305136078916288902092541131579760911606407010515974216933087915081) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G008082F03AtanSeries.lo = N3.frac (132448482337840818505456418217548551417017653931942370267932732873301350541705450932260457091472961812427496800927381421967124311400430800866695337782409417655) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b682503e028849f8
  have hBridge52 : q11EdgeS003G008082F03AtanSeries.hi = N3.frac (132448482340965689025180761203466684656653471130448368230651943885994750909762238388127133680305136078916288902092541131579760911606407010515974216933087915081) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_90026a7c2aa44aa1
  have hInt53 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt54 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt55 : (132448482337840818505456418217548551417017653931942370267932732873301350541705450932260457091472961812427496800927381421967124311400430800866695337782409417655 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (132448482337840818505456418217548551417017653931942370267932732873301350541705450932260457091472961812427496800927381421967124311400430800866695337782409417655 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G008082F03AtanDown * q11EdgeS003G008082F03AtanH0) - ((q11EdgeS003G008082F03AtanDown * q11EdgeS003G008082F03AtanP6) / (13 : Rat))) = q11EdgeS003G008082F03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt58 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt59 : (132448482340965689025180761203466684656653471130448368230651943885994750909762238388127133680305136078916288902092541131579760911606407010515974216933087915081 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (132448482340965689025180761203466684656653471130448368230651943885994750909762238388127133680305136078916288902092541131579760911606407010515974216933087915081 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G008082F03AtanDown * q11EdgeS003G008082F03AtanH0) + ((q11EdgeS003G008082F03AtanDown * q11EdgeS003G008082F03AtanP6) / (13 : Rat))) + (q11EdgeS003G008082F03AtanUp - q11EdgeS003G008082F03AtanDown)) = q11EdgeS003G008082F03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_52303fcfc56d2f67 : q11EdgeS003G008082F03AtanShifted.lo = N3.frac (132448482337840818505456418217548551417017653931942370267932732873301350541705450932260457091472961812427496800927381421967124311400430800866695337782409417655) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G008082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b8f7eb4710da89c5 : q11EdgeS003G008082F03AtanShifted.hi = N3.frac (132448482340965689025180761203466684656653471130448368230651943885994750909762238388127133680305136078916288902092541131579760911606407010515974216933087915081) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G008082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G008082F03AtanShifted_exact : atanS q11EdgeS003G008082F03AtanReduced = q11EdgeS003G008082F03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G008082F03AtanReduced q11EdgeS003G008082F03AtanRatio q11EdgeS003G008082F03AtanIndex q11EdgeS003G008082F03AtanSeries q11EdgeS003G008082F03AtanShifted
    q11EdgeS003G008082F03AtanIndex_exact q11EdgeS003G008082F03AtanRatio_exact q11EdgeS003G008082F03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G008082F03AtanSeries.lo = N3.frac (132448482337840818505456418217548551417017653931942370267932732873301350541705450932260457091472961812427496800927381421967124311400430800866695337782409417655) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b682503e028849f8
  have hBridge5 : q11EdgeS003G008082F03AtanSeries.hi = N3.frac (132448482340965689025180761203466684656653471130448368230651943885994750909762238388127133680305136078916288902092541131579760911606407010515974216933087915081) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_90026a7c2aa44aa1
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt8 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt9 : ((0 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) + (132448482337840818505456418217548551417017653931942370267932732873301350541705450932260457091472961812427496800927381421967124311400430800866695337782409417655 : Int) * 1) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (132448482337840818505456418217548551417017653931942370267932732873301350541705450932260457091472961812427496800927381421967124311400430800866695337782409417655 : Int) * 1 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS003G008082F03AtanSeries.lo) = N3.frac (132448482337840818505456418217548551417017653931942370267932732873301350541705450932260457091472961812427496800927381421967124311400430800866695337782409417655) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt13 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt14 : ((0 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) + (132448482340965689025180761203466684656653471130448368230651943885994750909762238388127133680305136078916288902092541131579760911606407010515974216933087915081 : Int) * 1) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (132448482340965689025180761203466684656653471130448368230651943885994750909762238388127133680305136078916288902092541131579760911606407010515974216933087915081 : Int) * 1 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS003G008082F03AtanSeries.hi) = N3.frac (132448482340965689025180761203466684656653471130448368230651943885994750909762238388127133680305136078916288902092541131579760911606407010515974216933087915081) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS003G008082F03AtanShifted.lo = N3.frac (132448482337840818505456418217548551417017653931942370267932732873301350541705450932260457091472961812427496800927381421967124311400430800866695337782409417655) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_52303fcfc56d2f67
  have hBridge17 : q11EdgeS003G008082F03AtanShifted.hi = N3.frac (132448482340965689025180761203466684656653471130448368230651943885994750909762238388127133680305136078916288902092541131579760911606407010515974216933087915081) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b8f7eb4710da89c5
  have hInt18 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt19 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt20 : (132448482337840818505456418217548551417017653931942370267932732873301350541705450932260457091472961812427496800927381421967124311400430800866695337782409417655 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (132448482337840818505456418217548551417017653931942370267932732873301350541705450932260457091472961812427496800927381421967124311400430800866695337782409417655 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS003G008082F03AtanSeries.lo) = q11EdgeS003G008082F03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt23 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt24 : (132448482340965689025180761203466684656653471130448368230651943885994750909762238388127133680305136078916288902092541131579760911606407010515974216933087915081 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (132448482340965689025180761203466684656653471130448368230651943885994750909762238388127133680305136078916288902092541131579760911606407010515974216933087915081 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS003G008082F03AtanSeries.hi) = q11EdgeS003G008082F03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS003G008082F03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_f83ad6387d53a215 : q11EdgeS003G008082F03AtanPositive.lo = N3.frac (502065905713565581178241774803097787887113281296930655698263496684733281156167934149406210341008164450695680818305722792565909189174974444204486440659613038218484310426812423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G008082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_77fcd4a1945a21ba : q11EdgeS003G008082F03AtanPositive.hi = N3.frac (502065905713863592055555722397778095661788462108641698530536595902272307622067061371703735594808061505074714631965433651239321571249631603712922324574557629604036383504826361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G008082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G008082F03AtanPositive_exact : atanP q11EdgeS003G008082F03AtanMagnitude = q11EdgeS003G008082F03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G008082F03AtanMagnitude q11EdgeS003G008082F03AtanReduced q11EdgeS003G008082F03AtanShifted q11EdgeS003G008082F03AtanPositive
    q11EdgeS003G008082F03AtanReduced_exact q11EdgeS003G008082F03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G008082F03AtanMagnitude = N3.frac (118798502777490189) (4581854900000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (4581854900000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4581854899999999 rfl
  have hInt7 : (1 : Int) * 4581854900000000 < (118798502777490189 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 114216647877490188 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G008082F03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G008082F03AtanShifted.lo = N3.frac (132448482337840818505456418217548551417017653931942370267932732873301350541705450932260457091472961812427496800927381421967124311400430800866695337782409417655) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_52303fcfc56d2f67
  have hBridge24 : q11EdgeS003G008082F03AtanShifted.hi = N3.frac (132448482340965689025180761203466684656653471130448368230651943885994750909762238388127133680305136078916288902092541131579760911606407010515974216933087915081) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b8f7eb4710da89c5
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) - (132448482340965689025180761203466684656653471130448368230651943885994750909762238388127133680305136078916288902092541131579760911606407010515974216933087915081 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (502065905713565581178241774803097787887113281296930655698263496684733281156167934149406210341008164450695680818305722792565909189174974444204486440659613038218484310426812423 : Int) * 100000000000000000000 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G008082F03AtanShifted.hi) = N3.frac (502065905713565581178241774803097787887113281296930655698263496684733281156167934149406210341008164450695680818305722792565909189174974444204486440659613038218484310426812423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) - (132448482337840818505456418217548551417017653931942370267932732873301350541705450932260457091472961812427496800927381421967124311400430800866695337782409417655 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (502065905713863592055555722397778095661788462108641698530536595902272307622067061371703735594808061505074714631965433651239321571249631603712922324574557629604036383504826361 : Int) * 200000000000000000000 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G008082F03AtanShifted.lo) = N3.frac (502065905713863592055555722397778095661788462108641698530536595902272307622067061371703735594808061505074714631965433651239321571249631603712922324574557629604036383504826361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G008082F03AtanPositive.lo = N3.frac (502065905713565581178241774803097787887113281296930655698263496684733281156167934149406210341008164450695680818305722792565909189174974444204486440659613038218484310426812423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f83ad6387d53a215
  have hBridge46 : q11EdgeS003G008082F03AtanPositive.hi = N3.frac (502065905713863592055555722397778095661788462108641698530536595902272307622067061371703735594808061505074714631965433651239321571249631603712922324574557629604036383504826361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_77fcd4a1945a21ba
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (502065905713565581178241774803097787887113281296930655698263496684733281156167934149406210341008164450695680818305722792565909189174974444204486440659613038218484310426812423 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (502065905713565581178241774803097787887113281296930655698263496684733281156167934149406210341008164450695680818305722792565909189174974444204486440659613038218484310426812423 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G008082F03AtanShifted.hi) = q11EdgeS003G008082F03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (502065905713863592055555722397778095661788462108641698530536595902272307622067061371703735594808061505074714631965433651239321571249631603712922324574557629604036383504826361 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (502065905713863592055555722397778095661788462108641698530536595902272307622067061371703735594808061505074714631965433651239321571249631603712922324574557629604036383504826361 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G008082F03AtanShifted.lo) = q11EdgeS003G008082F03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G008082F03AtanValue_exact : atanI q11EdgeS003G008082F03AtanArgument = q11EdgeS003G008082F03AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G008082F03AtanArgument q11EdgeS003G008082F03AtanMagnitude q11EdgeS003G008082F03AtanPositive q11EdgeS003G008082F03AtanValue
    q11EdgeS003G008082F03AtanMagnitude_exact q11EdgeS003G008082F03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G008082F03AtanArgument = N3.frac (118798502777490189) (4581854900000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (4581854900000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4581854899999999 rfl
  have hInt7 : (0 : Int) * 4581854900000000 ≤ (118798502777490189 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 118798502777490189 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G008082F03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G008082F03AtanPositive.lo = N3.frac (502065905713565581178241774803097787887113281296930655698263496684733281156167934149406210341008164450695680818305722792565909189174974444204486440659613038218484310426812423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f83ad6387d53a215
  have hBridge10 : q11EdgeS003G008082F03AtanPositive.hi = N3.frac (502065905713863592055555722397778095661788462108641698530536595902272307622067061371703735594808061505074714631965433651239321571249631603712922324574557629604036383504826361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_77fcd4a1945a21ba
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1684723552655 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (502065905713565581178241774803097787887113281296930655698263496684733281156167934149406210341008164450695680818305722792565909189174974444204486440659613038218484310426812423 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 308178491912814416878964446718300319482369893403412562709142762205184745611241082287899857690753651739613183110353177713641469562278818961076415559091255288901416527748661248 rfl
  have hInt13 : (502065905713565581178241774803097787887113281296930655698263496684733281156167934149406210341008164450695680818305722792565909189174974444204486440659613038218484310426812423 : Int) * 1099511627776 < ((1684723552655 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 19487907937589384309355841934142355654515975405498222718134703741238247408866840655915478551069354391190573970815585394381177817964308883561770052605282311098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS003G008082F03AtanPositive.lo) = N3.frac (1684723552655) 1099511627776 := root129_rdn_cert (1684723552655 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1684723552657 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (502065905713863592055555722397778095661788462108641698530536595902272307622067061371703735594808061505074714631965433651239321571249631603712922324574557629604036383504826361 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 308178516872822966105949237731633928297013692861554444134552214585855680197198553726076861090449702951943175998690750793038759590288505843488333154570264767319828135344603135 rfl
  have hInt17 : (502065905713863592055555722397778095661788462108641698530536595902272307622067061371703735594808061505074714631965433651239321571249631603712922324574557629604036383504826361 : Int) * 1099511627776 ≤ (1684723552657 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 19487882977580835082371050920808746839872175947356341292725251360567312822909369217738475151373303178860581082478012314983887789954622001149852457126272832680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS003G008082F03AtanPositive.hi) = N3.frac (1684723552657) 1099511627776 := root129_rup_cert (1684723552657 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G008082F03AtanValue.lo = N3.frac (1684723552655) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G008082F03AtanValue.hi = N3.frac (1684723552657) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1684723552655 : Int) * 1099511627776 = (1684723552655 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G008082F03AtanPositive.lo) = q11EdgeS003G008082F03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1684723552657 : Int) * 1099511627776 = (1684723552657 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G008082F03AtanPositive.hi) = q11EdgeS003G008082F03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G008082F03 : EV := ⟨⟨((2688615460383 : Rat) / 549755813888), ((5377230920773 : Rat) / 1099511627776)⟩, ⟨((1948863889491 : Rat) / 1099511627776), ((487215972373 : Rat) / 274877906944)⟩, ⟨((1684723552655 : Rat) / 1099511627776), ((1684723552657 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G008082F03AtU_exact : edge q11EdgeS003G008082F03U q11EdgeS003G008082Y = q11EdgeS003G008082F03 := by
  refine q11Edge082_exact q11EdgeS003G008082F03U q11EdgeS003G008082Y q11EdgeS003G008082F03LogArgument q11EdgeS003G008082F03AtanArgument q11EdgeS003G008082F03LogValue q11EdgeS003G008082F03AtanValue q11EdgeS003G008082F03
    q11EdgeS003G008082F03LogArgument_exact q11EdgeS003G008082F03AtanArgument_exact q11EdgeS003G008082F03LogValue_exact q11EdgeS003G008082F03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G008082F03U = N3.frac (118798502777490189) (20200162032805000) := rfl
  have hBridge5 : q11EdgeS003G008082Y = N3.frac (916370980000) (4040032406561) := rfl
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
  have hInt17 : 0 < (20200162032805000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20200162032804999 rfl
  have hInt18 : (0 : Int) * 20200162032805000 ≤ (118798502777490189 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 118798502777490189 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G008082F03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (4040032406561 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4040032406560 rfl
  have hInt22 : (0 : Int) * 4040032406561 ≤ (916370980000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 916370980000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G008082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G008082F03LogValue.lo = N3.frac (1948863889491) (549755813888) := rfl
  have hBridge25 : q11EdgeS003G008082F03LogValue.hi = N3.frac (487215972373) (137438953472) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1948863889491 : Int) * (1099511627776 : Int) = (1948863889491 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G008082F03LogValue.lo) = N3.frac (1948863889491) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (487215972373 : Int) * (274877906944 : Int) = (487215972373 : Int) * 2 * 137438953472 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G008082F03LogValue.hi) = N3.frac (487215972373) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G008082F03AtanValue.lo = N3.frac (1684723552655) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G008082F03AtanValue.hi = N3.frac (1684723552657) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1948863889491 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (849352261715 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G008082F03LogValue.lo) - (1 : Rat)) = N3.frac (849352261715) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (20200162032805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (4442062607605675732238336000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (118798502777490189 : Int) * (849352261715 : Int) * (4442062607605675732238336000 : Int) = (20180355404483400283674562827 : Int) * 20200162032805000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS003G008082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G008082F03LogValue.lo) - (1 : Rat))) = N3.frac (20180355404483400283674562827) (4442062607605675732238336000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (4040032406561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (138814456487677366632448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (916370980000 : Int) * (1684723552655 : Int) * (138814456487677366632448 : Int) = (48244742905485748496875 : Int) * 4040032406561 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G008082Y * q11EdgeS003G008082F03AtanValue.lo) = N3.frac (48244742905485748496875) (138814456487677366632448) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (4442062607605675732238336000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (138814456487677366632448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (4442062607605675732238336000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((20180355404483400283674562827 : Int) * 138814456487677366632448 + (48244742905485748496875 : Int) * 4442062607605675732238336000) * (4442062607605675732238336000 : Int) = (21724187177458944235574562827 : Int) * 4442062607605675732238336000 * 138814456487677366632448 := rfl
  have hBridge57 : ((q11EdgeS003G008082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G008082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS003G008082Y * q11EdgeS003G008082F03AtanValue.lo)) = N3.frac (21724187177458944235574562827) (4442062607605675732238336000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((487215972373 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (212338065429 : Int) * 274877906944 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G008082F03LogValue.hi) - (1 : Rat)) = N3.frac (212338065429) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (20200162032805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5552578259507094665297920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (118798502777490189 : Int) * (212338065429 : Int) * (5552578259507094665297920000 : Int) = (25225444255633949980287576081 : Int) * 20200162032805000 * 274877906944 := rfl
  have hBridge67 : (q11EdgeS003G008082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G008082F03LogValue.hi) - (1 : Rat))) = N3.frac (25225444255633949980287576081) (5552578259507094665297920000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (4040032406561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (138814456487677366632448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (916370980000 : Int) * (1684723552657 : Int) * (138814456487677366632448 : Int) = (48244742905543021683125 : Int) * 4040032406561 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G008082Y * q11EdgeS003G008082F03AtanValue.hi) = N3.frac (48244742905543021683125) (138814456487677366632448) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5552578259507094665297920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (138814456487677366632448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5552578259507094665297920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((25225444255633949980287576081 : Int) * 138814456487677366632448 + (48244742905543021683125 : Int) * 5552578259507094665297920000) * (5552578259507094665297920000 : Int) = (27155233971855670847612576081 : Int) * 5552578259507094665297920000 * 138814456487677366632448 := rfl
  have hBridge77 : ((q11EdgeS003G008082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G008082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS003G008082Y * q11EdgeS003G008082F03AtanValue.hi)) = N3.frac (27155233971855670847612576081) (5552578259507094665297920000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (4442062607605675732238336000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (5377230920766 : Int) * 4442062607605675732238336000 ≤ (21724187177458944235574562827 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2704079555430821090664906752 rfl
  have hInt80 : (21724187177458944235574562827 : Int) * 1099511627776 < ((5377230920766 : Int)+1) * 4442062607605675732238336000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1737983052174854641573429247 rfl
  have hBridge81 : (rdn ((q11EdgeS003G008082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G008082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS003G008082Y * q11EdgeS003G008082F03AtanValue.lo))) = N3.frac (5377230920766) 1099511627776 := root129_rdn_cert (5377230920766 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5552578259507094665297920000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((5377230920773 : Int)-1) * 5552578259507094665297920000 < (27155233971855670847612576081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5238615048469652932558585855 rfl
  have hInt84 : (27155233971855670847612576081 : Int) * 1099511627776 ≤ (5377230920773 : Int) * 5552578259507094665297920000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 313963211037441732739334144 rfl
  have hBridge85 : (rup ((q11EdgeS003G008082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G008082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS003G008082Y * q11EdgeS003G008082F03AtanValue.hi))) = N3.frac (5377230920773) 1099511627776 := root129_rup_cert (5377230920773 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G008082F03.g.lo = N3.frac (2688615460383) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (5377230920766 : Int) * 549755813888 = (2688615460383 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G008082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G008082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS003G008082Y * q11EdgeS003G008082F03AtanValue.lo))) = q11EdgeS003G008082F03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G008082F03.g.hi = N3.frac (5377230920773) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5377230920773 : Int) * 1099511627776 = (5377230920773 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G008082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G008082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS003G008082Y * q11EdgeS003G008082F03AtanValue.hi))) = q11EdgeS003G008082F03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G008082F03.l.lo = N3.frac (1948863889491) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1948863889491 : Int) * 1099511627776 = (1948863889491 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G008082F03LogValue.lo) = q11EdgeS003G008082F03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G008082F03.l.hi = N3.frac (487215972373) (274877906944) := rfl
  have hInt102 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (487215972373 : Int) * 274877906944 = (487215972373 : Int) * 274877906944 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G008082F03LogValue.hi) = q11EdgeS003G008082F03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G008082F03.a.lo = N3.frac (1684723552655) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1684723552655 : Int) * 1099511627776 = (1684723552655 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G008082F03AtanValue.lo = q11EdgeS003G008082F03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G008082F03.a.hi = N3.frac (1684723552657) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1684723552657 : Int) * 1099511627776 = (1684723552657 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G008082F03AtanValue.hi = q11EdgeS003G008082F03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G008082F03_exact : edge (q11EdgeS003G008082X + frequencyEdge 3) q11EdgeS003G008082Y = q11EdgeS003G008082F03 := by
  rw [q11EdgeS003G008082F03U_exact]
  exact q11EdgeS003G008082F03AtU_exact

end Li2Lean.P0.Q11Data
end
