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
def q11EdgeS003G008082F01U : Rat := ((78398178711880189 : Rat) / 20200162032805000)
def q11EdgeS003G008082F01LogArgument : Rat := ((6167267819664558060564687490675721 : Rat) / 408046546151576629896168025000000)
def q11EdgeS003G008082F01AtanArgument : Rat := ((78398178711880189 : Rat) / 4581854900000000)
theorem q11EdgeS003G008082F01U_exact : q11EdgeS003G008082X + frequencyEdge 1 = q11EdgeS003G008082F01U := by
  have hBridge1 : q11EdgeS003G008082X = N3.frac (48097935662672689) (20200162032805000) := rfl
  have hBridge2 : frequencyEdge 1 = N3.frac (3) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (20200162032805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (20200162032805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((48097935662672689 : Int) * 2 + (3 : Int) * 20200162032805000) * (20200162032805000 : Int) = (78398178711880189 : Int) * 20200162032805000 * 2 := rfl
  have hBridge7 : (q11EdgeS003G008082X + frequencyEdge 1) = N3.frac (78398178711880189) (20200162032805000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G008082F01U = N3.frac (78398178711880189) (20200162032805000) := rfl
  have hInt9 : (20200162032805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (20200162032805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (78398178711880189 : Int) * 20200162032805000 = (78398178711880189 : Int) * 20200162032805000 := rfl
  have hBridge12 : (q11EdgeS003G008082X + frequencyEdge 1) = q11EdgeS003G008082F01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G008082F01LogArgument_exact : q11EdgeS003G008082F01U ^ 2 + q11EdgeS003G008082Y ^ 2 = q11EdgeS003G008082F01LogArgument := by
  have hBridge1 : q11EdgeS003G008082F01U = N3.frac (78398178711880189) (20200162032805000) := rfl
  have hInt2 : (20200162032805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (20200162032805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (408046546151576629896168025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (78398178711880189 : Int) * (78398178711880189 : Int) * (408046546151576629896168025000000 : Int) = (6146274425339904050564687490675721 : Int) * 20200162032805000 * 20200162032805000 := rfl
  have hBridge6 : (q11EdgeS003G008082F01U * q11EdgeS003G008082F01U) = N3.frac (6146274425339904050564687490675721) (408046546151576629896168025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082F01U ^ 2) = (q11EdgeS003G008082F01U * q11EdgeS003G008082F01U) := pow_two q11EdgeS003G008082F01U
  have hBridge8 : (q11EdgeS003G008082F01U ^ 2) = N3.frac (6146274425339904050564687490675721) (408046546151576629896168025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((6146274425339904050564687490675721 : Int) * 16321861846063065195846721 + (839735772986160400000000 : Int) * 408046546151576629896168025000000) * (408046546151576629896168025000000 : Int) = (6167267819664558060564687490675721 : Int) * 408046546151576629896168025000000 * 16321861846063065195846721 := rfl
  have hBridge21 : ((q11EdgeS003G008082F01U ^ 2) + (q11EdgeS003G008082Y ^ 2)) = N3.frac (6167267819664558060564687490675721) (408046546151576629896168025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G008082F01LogArgument = N3.frac (6167267819664558060564687490675721) (408046546151576629896168025000000) := rfl
  have hInt23 : (408046546151576629896168025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (408046546151576629896168025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6167267819664558060564687490675721 : Int) * 408046546151576629896168025000000 = (6167267819664558060564687490675721 : Int) * 408046546151576629896168025000000 := rfl
  have hBridge26 : ((q11EdgeS003G008082F01U ^ 2) + (q11EdgeS003G008082Y ^ 2)) = q11EdgeS003G008082F01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G008082F01AtanArgument_exact : q11EdgeS003G008082F01U / q11EdgeS003G008082Y = q11EdgeS003G008082F01AtanArgument := by
  have hBridge1 : q11EdgeS003G008082F01U = N3.frac (78398178711880189) (20200162032805000) := rfl
  have hBridge2 : q11EdgeS003G008082Y = N3.frac (916370980000) (4040032406561) := rfl
  have hInt3 : (20200162032805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4040032406561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4581854900000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (916370980000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (78398178711880189 : Int) * 4040032406561 * (4581854900000000 : Int) = (78398178711880189 : Int) * 20200162032805000 * (916370980000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G008082F01U / q11EdgeS003G008082Y) = N3.frac (78398178711880189) (4581854900000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G008082F01AtanArgument = N3.frac (78398178711880189) (4581854900000000) := rfl
  have hInt10 : (4581854900000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (4581854900000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (78398178711880189 : Int) * 4581854900000000 = (78398178711880189 : Int) * 4581854900000000 := rfl
  have hBridge13 : (q11EdgeS003G008082F01U / q11EdgeS003G008082Y) = q11EdgeS003G008082F01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G008082F01LogK : Int := 4
def q11EdgeS003G008082F01LogDown : Rat := ((1038634982835 : Rat) / 1099511627776)
def q11EdgeS003G008082F01LogUp : Rat := ((259658745709 : Rat) / 274877906944)
def q11EdgeS003G008082F01LogY : Rat := ((-60876644941 : Rat) / 2138146610611)
theorem q11EdgeS003G008082F01LogK_exact : logRed q11EdgeS003G008082F01LogArgument = q11EdgeS003G008082F01LogK := by
  have hBridge1 : q11EdgeS003G008082F01LogArgument = N3.frac (6167267819664558060564687490675721) (408046546151576629896168025000000) := rfl
  have hInt2 : (408046546151576629896168025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-166812536651011778440231452045319 : Int) * 6167267819664558060564687490675721 + (2521226068219777652944401035231313 : Int) * 408046546151576629896168025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G008082F01LogArgument.num = (6167267819664558060564687490675721 : Int) ∧ q11EdgeS003G008082F01LogArgument.den = (408046546151576629896168025000000 : Nat) := N3.canonical hInt2 (-166812536651011778440231452045319) (2521226068219777652944401035231313) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 112 ≤ 6167267819664558060564687490675721 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (6167267819664558060564687490675721 : Nat) < 2 ^ (112 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 6167267819664558060564687490675721 = 112 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 108 ≤ 408046546151576629896168025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (408046546151576629896168025000000 : Nat) < 2 ^ (108 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 408046546151576629896168025000000 = 108 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (408046546151576629896168025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6528744738425226078338688400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6167267819664558060564687490675721 : Int) * 1 * (6528744738425226078338688400000000 : Int) = (6167267819664558060564687490675721 : Int) * 408046546151576629896168025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS003G008082F01LogArgument / pow2z (4 : Int)) = N3.frac (6167267819664558060564687490675721) (6528744738425226078338688400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (6528744738425226078338688400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6528744738425226078338688399999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (6167267819664558060564687490675721 : Int) * 3 ≤ (4 : Int) * 6528744738425226078338688400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7613175494707230131660691127972837 rfl
  have hBridge42 : (q11EdgeS003G008082F01LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (6528744738425226078338688400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6528744738425226078338688399999999 rfl
  have hInt45 : (2 : Int) * 6528744738425226078338688400000000 ≤ (6167267819664558060564687490675721 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5444313982143222025016685672027163 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G008082F01LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (112 : Int) - 108 = 4 := rfl
  have he : (Nat.log2 q11EdgeS003G008082F01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G008082F01LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 6167267819664558060564687490675721 : Int) - (Nat.log2 408046546151576629896168025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G008082F01LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeS003G008082F01LogDown_exact : rdn (q11EdgeS003G008082F01LogArgument / pow2z q11EdgeS003G008082F01LogK) = q11EdgeS003G008082F01LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G008082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS003G008082F01LogK]
  have hBridge8 : pow2z q11EdgeS003G008082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G008082F01LogArgument = N3.frac (6167267819664558060564687490675721) (408046546151576629896168025000000) := rfl
  have hInt10 : (408046546151576629896168025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6528744738425226078338688400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6167267819664558060564687490675721 : Int) * 1 * (6528744738425226078338688400000000 : Int) = (6167267819664558060564687490675721 : Int) * 408046546151576629896168025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS003G008082F01LogArgument / pow2z q11EdgeS003G008082F01LogK) = N3.frac (6167267819664558060564687490675721) (6528744738425226078338688400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6528744738425226078338688400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1038634982835 : Int) * 6528744738425226078338688400000000 ≤ (6167267819664558060564687490675721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1539402660843144967193204872426496 rfl
  have hInt18 : (6167267819664558060564687490675721 : Int) * 1099511627776 < ((1038634982835 : Int)+1) * 6528744738425226078338688400000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4989342077582081111145483527573503 rfl
  have hBridge19 : (rdn (q11EdgeS003G008082F01LogArgument / pow2z q11EdgeS003G008082F01LogK)) = N3.frac (1038634982835) 1099511627776 := root129_rdn_cert (1038634982835 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G008082F01LogDown = N3.frac (1038634982835) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1038634982835 : Int) * 1099511627776 = (1038634982835 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G008082F01LogArgument / pow2z q11EdgeS003G008082F01LogK)) = q11EdgeS003G008082F01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G008082F01LogUp_exact : rup (q11EdgeS003G008082F01LogArgument / pow2z q11EdgeS003G008082F01LogK) = q11EdgeS003G008082F01LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G008082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS003G008082F01LogK]
  have hBridge8 : pow2z q11EdgeS003G008082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G008082F01LogArgument = N3.frac (6167267819664558060564687490675721) (408046546151576629896168025000000) := rfl
  have hInt10 : (408046546151576629896168025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6528744738425226078338688400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6167267819664558060564687490675721 : Int) * 1 * (6528744738425226078338688400000000 : Int) = (6167267819664558060564687490675721 : Int) * 408046546151576629896168025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS003G008082F01LogArgument / pow2z q11EdgeS003G008082F01LogK) = N3.frac (6167267819664558060564687490675721) (6528744738425226078338688400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6528744738425226078338688400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1038634982836 : Int)-1) * 6528744738425226078338688400000000 < (6167267819664558060564687490675721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1539402660843144967193204872426495 rfl
  have hInt18 : (6167267819664558060564687490675721 : Int) * 1099511627776 ≤ (1038634982836 : Int) * 6528744738425226078338688400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4989342077582081111145483527573504 rfl
  have hBridge19 : (rup (q11EdgeS003G008082F01LogArgument / pow2z q11EdgeS003G008082F01LogK)) = N3.frac (1038634982836) 1099511627776 := root129_rup_cert (1038634982836 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G008082F01LogUp = N3.frac (259658745709) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1038634982836 : Int) * 274877906944 = (259658745709 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G008082F01LogArgument / pow2z q11EdgeS003G008082F01LogK)) = q11EdgeS003G008082F01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G008082F01LogY_exact : logCoordinate q11EdgeS003G008082F01LogDown = q11EdgeS003G008082F01LogY := by
  have hBridge1 : q11EdgeS003G008082F01LogDown = N3.frac (1038634982835) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1038634982835 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-60876644941 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G008082F01LogDown - (1 : Rat)) = N3.frac (-60876644941) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1038634982835 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2138146610611 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G008082F01LogDown + (1 : Rat)) = N3.frac (2138146610611) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2138146610611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2138146610611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-60876644941 : Int) * 1099511627776 * (2138146610611 : Int) = (-60876644941 : Int) * 1099511627776 * (2138146610611 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G008082F01LogDown - (1 : Rat)) / (q11EdgeS003G008082F01LogDown + (1 : Rat))) = N3.frac (-60876644941) (2138146610611) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G008082F01LogDown = ((q11EdgeS003G008082F01LogDown - (1 : Rat)) / (q11EdgeS003G008082F01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G008082F01LogDown = N3.frac (-60876644941) (2138146610611) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G008082F01LogY = N3.frac (-60876644941) (2138146610611) := rfl
  have hInt23 : (2138146610611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2138146610611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-60876644941 : Int) * 2138146610611 = (-60876644941 : Int) * 2138146610611 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G008082F01LogDown = q11EdgeS003G008082F01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G008082F01LogH0 : Rat := ((988774829339501923190392464728318042956114305626311436304986687980649518639135601634373305094126970096766071829331497863347924 : Rat) / 988507592383984819374689852619795546690316351028326444042340915463304006606235535384988196449320030884503057676212764280947495)
def q11EdgeS003G008082F01LogH1 : Rat := ((72109933761008961061997229995604317947720468028046745182275634689128964430249097276724584822699131109 : Rat) / 216224572558067002521806747662477354986139686032711328300704422551368458437991813892239437338259142095)
def q11EdgeS003G008082F01LogH2 : Rat := ((9464804212089062706067857203965727445306402885340024868515669963263790424224 : Rat) / 47296617788401971735313363682449126694715685932903620633026280422605979504695)
def q11EdgeS003G008082F01LogH3 : Rat := ((2070422767150061387951558783928009923359035067939679 : Rat) / 14483821329187839917450752707622951933749814080865413)
def q11EdgeS003G008082F01LogH4 : Rat := ((50321733906233833063767860 : Rat) / 452595421918263418521538779)
def q11EdgeS003G008082F01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G008082F01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G008082F01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G008082F01LogP1 : Rat := ((3705965899272580893481 : Rat) / 4571670928467307257793321)
def q11EdgeS003G008082F01LogP2 : Rat := ((13734183246571229192993375152328900268297361 : Rat) / 20900175078193131194012630169730089370490352209041)
def q11EdgeS003G008082F01LogP3 : Rat := ((50898414766153760004328905030579399610417606770803174279974403641 : Rat) / 95548722804852468152148209459493185241849870571522465925305617015365615161)
def q11EdgeS003G008082F01LogP4 : Rat := ((188627789450397829340397730003144422529131264214708247291658262915633820049273919564321 : Rat) / 436817318299125257619811611439348191891191284914568340001423075861350421086852149277251388562139681)
def q11EdgeS003G008082F01LogP5 : Rat := ((699048155358342638902871036741170962797169106906940164447320885395414958777371520407894819529732544429091401 : Rat) / 1996985035119161251261999702262213225637002729350154432408769526188492942638859667444420598887515213908086985204470230870601)
def q11EdgeS003G008082F01LogP6 : Rat := ((2590648625707419115705532769597039614226331523510830982013367941530750765681223800929729483953415421718400900865579762133594056881 : Rat) / 9129558429638534108754421427490517028793182081846664432483219357714395688496538096001210970286989625838399714441641526298652764503420803275953055921)
theorem q11EdgeS003G008082F01LogH6_exact : hsum (q11EdgeS003G008082F01LogY ^ 2) 6 0 = q11EdgeS003G008082F01LogH6 := by
  have hBridge1 : q11EdgeS003G008082F01LogY = N3.frac (-60876644941) (2138146610611) := rfl
  have hInt2 : (2138146610611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2138146610611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4571670928467307257793321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-60876644941 : Int) * (-60876644941 : Int) * (4571670928467307257793321 : Int) = (3705965899272580893481 : Int) * 2138146610611 * 2138146610611 := rfl
  have hBridge6 : (q11EdgeS003G008082F01LogY * q11EdgeS003G008082F01LogY) = N3.frac (3705965899272580893481) (4571670928467307257793321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082F01LogY ^ 2) = (q11EdgeS003G008082F01LogY * q11EdgeS003G008082F01LogY) := pow_two q11EdgeS003G008082F01LogY
  have hBridge8 : (q11EdgeS003G008082F01LogY ^ 2) = N3.frac (3705965899272580893481) (4571670928467307257793321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G008082F01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G008082F01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G008082F01LogH5_exact : hsum (q11EdgeS003G008082F01LogY ^ 2) 5 1 = q11EdgeS003G008082F01LogH5 := by
  have hBridge1 : q11EdgeS003G008082F01LogY = N3.frac (-60876644941) (2138146610611) := rfl
  have hInt2 : (2138146610611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2138146610611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4571670928467307257793321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-60876644941 : Int) * (-60876644941 : Int) * (4571670928467307257793321 : Int) = (3705965899272580893481 : Int) * 2138146610611 * 2138146610611 := rfl
  have hBridge6 : (q11EdgeS003G008082F01LogY * q11EdgeS003G008082F01LogY) = N3.frac (3705965899272580893481) (4571670928467307257793321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082F01LogY ^ 2) = (q11EdgeS003G008082F01LogY * q11EdgeS003G008082F01LogY) := pow_two q11EdgeS003G008082F01LogY
  have hBridge8 : (q11EdgeS003G008082F01LogY ^ 2) = N3.frac (3705965899272580893481) (4571670928467307257793321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G008082F01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G008082F01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4571670928467307257793321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3705965899272580893481 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4571670928467307257793321 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G008082F01LogY ^ 2) * q11EdgeS003G008082F01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G008082F01LogY ^ 2) * q11EdgeS003G008082F01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G008082F01LogY ^ 2) * q11EdgeS003G008082F01LogH6)) = q11EdgeS003G008082F01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G008082F01LogY ^ 2) 5 0 q11EdgeS003G008082F01LogH6 q11EdgeS003G008082F01LogH5 q11EdgeS003G008082F01LogH6_exact hBridge32
theorem q11EdgeS003G008082F01LogH4_exact : hsum (q11EdgeS003G008082F01LogY ^ 2) 4 2 = q11EdgeS003G008082F01LogH4 := by
  have hBridge1 : q11EdgeS003G008082F01LogY = N3.frac (-60876644941) (2138146610611) := rfl
  have hInt2 : (2138146610611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2138146610611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4571670928467307257793321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-60876644941 : Int) * (-60876644941 : Int) * (4571670928467307257793321 : Int) = (3705965899272580893481 : Int) * 2138146610611 * 2138146610611 := rfl
  have hBridge6 : (q11EdgeS003G008082F01LogY * q11EdgeS003G008082F01LogY) = N3.frac (3705965899272580893481) (4571670928467307257793321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082F01LogY ^ 2) = (q11EdgeS003G008082F01LogY * q11EdgeS003G008082F01LogY) := pow_two q11EdgeS003G008082F01LogY
  have hBridge8 : (q11EdgeS003G008082F01LogY ^ 2) = N3.frac (3705965899272580893481) (4571670928467307257793321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G008082F01LogH4 = N3.frac (50321733906233833063767860) (452595421918263418521538779) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G008082F01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4571670928467307257793321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (50288380213140379835726531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3705965899272580893481 : Int) * (1 : Int) * (50288380213140379835726531 : Int) = (3705965899272580893481 : Int) * 4571670928467307257793321 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G008082F01LogY ^ 2) * q11EdgeS003G008082F01LogH5) = N3.frac (3705965899272580893481) (50288380213140379835726531) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (50288380213140379835726531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (452595421918263418521538779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 50288380213140379835726531 + (3705965899272580893481 : Int) * 9) * (452595421918263418521538779 : Int) = (50321733906233833063767860 : Int) * 9 * 50288380213140379835726531 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G008082F01LogY ^ 2) * q11EdgeS003G008082F01LogH5)) = N3.frac (50321733906233833063767860) (452595421918263418521538779) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (452595421918263418521538779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (452595421918263418521538779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (50321733906233833063767860 : Int) * 452595421918263418521538779 = (50321733906233833063767860 : Int) * 452595421918263418521538779 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G008082F01LogY ^ 2) * q11EdgeS003G008082F01LogH5)) = q11EdgeS003G008082F01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G008082F01LogY ^ 2) 4 1 q11EdgeS003G008082F01LogH5 q11EdgeS003G008082F01LogH4 q11EdgeS003G008082F01LogH5_exact hBridge32
theorem q11EdgeS003G008082F01LogH3_exact : hsum (q11EdgeS003G008082F01LogY ^ 2) 3 3 = q11EdgeS003G008082F01LogH3 := by
  have hBridge1 : q11EdgeS003G008082F01LogY = N3.frac (-60876644941) (2138146610611) := rfl
  have hInt2 : (2138146610611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2138146610611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4571670928467307257793321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-60876644941 : Int) * (-60876644941 : Int) * (4571670928467307257793321 : Int) = (3705965899272580893481 : Int) * 2138146610611 * 2138146610611 := rfl
  have hBridge6 : (q11EdgeS003G008082F01LogY * q11EdgeS003G008082F01LogY) = N3.frac (3705965899272580893481) (4571670928467307257793321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082F01LogY ^ 2) = (q11EdgeS003G008082F01LogY * q11EdgeS003G008082F01LogY) := pow_two q11EdgeS003G008082F01LogY
  have hBridge8 : (q11EdgeS003G008082F01LogY ^ 2) = N3.frac (3705965899272580893481) (4571670928467307257793321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G008082F01LogH3 = N3.frac (2070422767150061387951558783928009923359035067939679) (14483821329187839917450752707622951933749814080865413) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G008082F01LogH4 = N3.frac (50321733906233833063767860) (452595421918263418521538779) := rfl
  have hInt19 : (4571670928467307257793321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (452595421918263418521538779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2069117332741119988207250386803278847678544868695059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3705965899272580893481 : Int) * (50321733906233833063767860 : Int) * (2069117332741119988207250386803278847678544868695059 : Int) = (186490629848771392044056732104439382927171320660 : Int) * 4571670928467307257793321 * 452595421918263418521538779 := rfl
  have hBridge23 : ((q11EdgeS003G008082F01LogY ^ 2) * q11EdgeS003G008082F01LogH4) = N3.frac (186490629848771392044056732104439382927171320660) (2069117332741119988207250386803278847678544868695059) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2069117332741119988207250386803278847678544868695059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (14483821329187839917450752707622951933749814080865413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2069117332741119988207250386803278847678544868695059 + (186490629848771392044056732104439382927171320660 : Int) * 7) * (14483821329187839917450752707622951933749814080865413 : Int) = (2070422767150061387951558783928009923359035067939679 : Int) * 7 * 2069117332741119988207250386803278847678544868695059 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G008082F01LogY ^ 2) * q11EdgeS003G008082F01LogH4)) = N3.frac (2070422767150061387951558783928009923359035067939679) (14483821329187839917450752707622951933749814080865413) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (14483821329187839917450752707622951933749814080865413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14483821329187839917450752707622951933749814080865413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2070422767150061387951558783928009923359035067939679 : Int) * 14483821329187839917450752707622951933749814080865413 = (2070422767150061387951558783928009923359035067939679 : Int) * 14483821329187839917450752707622951933749814080865413 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G008082F01LogY ^ 2) * q11EdgeS003G008082F01LogH4)) = q11EdgeS003G008082F01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G008082F01LogY ^ 2) 3 2 q11EdgeS003G008082F01LogH4 q11EdgeS003G008082F01LogH3 q11EdgeS003G008082F01LogH4_exact hBridge32
theorem q11EdgeS003G008082F01LogH2_exact : hsum (q11EdgeS003G008082F01LogY ^ 2) 2 4 = q11EdgeS003G008082F01LogH2 := by
  have hBridge1 : q11EdgeS003G008082F01LogY = N3.frac (-60876644941) (2138146610611) := rfl
  have hInt2 : (2138146610611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2138146610611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4571670928467307257793321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-60876644941 : Int) * (-60876644941 : Int) * (4571670928467307257793321 : Int) = (3705965899272580893481 : Int) * 2138146610611 * 2138146610611 := rfl
  have hBridge6 : (q11EdgeS003G008082F01LogY * q11EdgeS003G008082F01LogY) = N3.frac (3705965899272580893481) (4571670928467307257793321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082F01LogY ^ 2) = (q11EdgeS003G008082F01LogY * q11EdgeS003G008082F01LogY) := pow_two q11EdgeS003G008082F01LogY
  have hBridge8 : (q11EdgeS003G008082F01LogY ^ 2) = N3.frac (3705965899272580893481) (4571670928467307257793321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G008082F01LogH2 = N3.frac (9464804212089062706067857203965727445306402885340024868515669963263790424224) (47296617788401971735313363682449126694715685932903620633026280422605979504695) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G008082F01LogH3 = N3.frac (2070422767150061387951558783928009923359035067939679) (14483821329187839917450752707622951933749814080865413) := rfl
  have hInt19 : (4571670928467307257793321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (14483821329187839917450752707622951933749814080865413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9459323557680394347062672736489825338943137186580724126605256084521195900939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3705965899272580893481 : Int) * (2070422767150061387951558783928009923359035067939679 : Int) * (9459323557680394347062672736489825338943137186580724126605256084521195900939 : Int) = (1096130881733671801036893495180421272653139751860148382082775748518904657 : Int) * 4571670928467307257793321 * 14483821329187839917450752707622951933749814080865413 := rfl
  have hBridge23 : ((q11EdgeS003G008082F01LogY ^ 2) * q11EdgeS003G008082F01LogH3) = N3.frac (1096130881733671801036893495180421272653139751860148382082775748518904657) (9459323557680394347062672736489825338943137186580724126605256084521195900939) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9459323557680394347062672736489825338943137186580724126605256084521195900939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (47296617788401971735313363682449126694715685932903620633026280422605979504695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9459323557680394347062672736489825338943137186580724126605256084521195900939 + (1096130881733671801036893495180421272653139751860148382082775748518904657 : Int) * 5) * (47296617788401971735313363682449126694715685932903620633026280422605979504695 : Int) = (9464804212089062706067857203965727445306402885340024868515669963263790424224 : Int) * 5 * 9459323557680394347062672736489825338943137186580724126605256084521195900939 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G008082F01LogY ^ 2) * q11EdgeS003G008082F01LogH3)) = N3.frac (9464804212089062706067857203965727445306402885340024868515669963263790424224) (47296617788401971735313363682449126694715685932903620633026280422605979504695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (47296617788401971735313363682449126694715685932903620633026280422605979504695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (47296617788401971735313363682449126694715685932903620633026280422605979504695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9464804212089062706067857203965727445306402885340024868515669963263790424224 : Int) * 47296617788401971735313363682449126694715685932903620633026280422605979504695 = (9464804212089062706067857203965727445306402885340024868515669963263790424224 : Int) * 47296617788401971735313363682449126694715685932903620633026280422605979504695 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G008082F01LogY ^ 2) * q11EdgeS003G008082F01LogH3)) = q11EdgeS003G008082F01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G008082F01LogY ^ 2) 2 3 q11EdgeS003G008082F01LogH3 q11EdgeS003G008082F01LogH2 q11EdgeS003G008082F01LogH3_exact hBridge32
theorem q11EdgeS003G008082F01LogH1_exact : hsum (q11EdgeS003G008082F01LogY ^ 2) 1 5 = q11EdgeS003G008082F01LogH1 := by
  have hBridge1 : q11EdgeS003G008082F01LogY = N3.frac (-60876644941) (2138146610611) := rfl
  have hInt2 : (2138146610611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2138146610611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4571670928467307257793321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-60876644941 : Int) * (-60876644941 : Int) * (4571670928467307257793321 : Int) = (3705965899272580893481 : Int) * 2138146610611 * 2138146610611 := rfl
  have hBridge6 : (q11EdgeS003G008082F01LogY * q11EdgeS003G008082F01LogY) = N3.frac (3705965899272580893481) (4571670928467307257793321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082F01LogY ^ 2) = (q11EdgeS003G008082F01LogY * q11EdgeS003G008082F01LogY) := pow_two q11EdgeS003G008082F01LogY
  have hBridge8 : (q11EdgeS003G008082F01LogY ^ 2) = N3.frac (3705965899272580893481) (4571670928467307257793321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G008082F01LogH1 = N3.frac (72109933761008961061997229995604317947720468028046745182275634689128964430249097276724584822699131109) (216224572558067002521806747662477354986139686032711328300704422551368458437991813892239437338259142095) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G008082F01LogH2 = N3.frac (9464804212089062706067857203965727445306402885340024868515669963263790424224) (47296617788401971735313363682449126694715685932903620633026280422605979504695) := rfl
  have hInt19 : (4571670928467307257793321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (47296617788401971735313363682449126694715685932903620633026280422605979504695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (216224572558067002521806747662477354986139686032711328300704422551368458437991813892239437338259142095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3705965899272580893481 : Int) * (9464804212089062706067857203965727445306402885340024868515669963263790424224 : Int) * (216224572558067002521806747662477354986139686032711328300704422551368458437991813892239437338259142095 : Int) = (35076241653293554728314108111866285673906017142969082040827172006144950918492645978105709946083744 : Int) * 4571670928467307257793321 * 47296617788401971735313363682449126694715685932903620633026280422605979504695 := rfl
  have hBridge23 : ((q11EdgeS003G008082F01LogY ^ 2) * q11EdgeS003G008082F01LogH2) = N3.frac (35076241653293554728314108111866285673906017142969082040827172006144950918492645978105709946083744) (216224572558067002521806747662477354986139686032711328300704422551368458437991813892239437338259142095) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (216224572558067002521806747662477354986139686032711328300704422551368458437991813892239437338259142095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (216224572558067002521806747662477354986139686032711328300704422551368458437991813892239437338259142095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 216224572558067002521806747662477354986139686032711328300704422551368458437991813892239437338259142095 + (35076241653293554728314108111866285673906017142969082040827172006144950918492645978105709946083744 : Int) * 3) * (216224572558067002521806747662477354986139686032711328300704422551368458437991813892239437338259142095 : Int) = (72109933761008961061997229995604317947720468028046745182275634689128964430249097276724584822699131109 : Int) * 3 * 216224572558067002521806747662477354986139686032711328300704422551368458437991813892239437338259142095 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G008082F01LogY ^ 2) * q11EdgeS003G008082F01LogH2)) = N3.frac (72109933761008961061997229995604317947720468028046745182275634689128964430249097276724584822699131109) (216224572558067002521806747662477354986139686032711328300704422551368458437991813892239437338259142095) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (216224572558067002521806747662477354986139686032711328300704422551368458437991813892239437338259142095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (216224572558067002521806747662477354986139686032711328300704422551368458437991813892239437338259142095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (72109933761008961061997229995604317947720468028046745182275634689128964430249097276724584822699131109 : Int) * 216224572558067002521806747662477354986139686032711328300704422551368458437991813892239437338259142095 = (72109933761008961061997229995604317947720468028046745182275634689128964430249097276724584822699131109 : Int) * 216224572558067002521806747662477354986139686032711328300704422551368458437991813892239437338259142095 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G008082F01LogY ^ 2) * q11EdgeS003G008082F01LogH2)) = q11EdgeS003G008082F01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G008082F01LogY ^ 2) 1 4 q11EdgeS003G008082F01LogH2 q11EdgeS003G008082F01LogH1 q11EdgeS003G008082F01LogH2_exact hBridge32
theorem q11EdgeS003G008082F01LogH0_exact : hsum (q11EdgeS003G008082F01LogY ^ 2) 0 6 = q11EdgeS003G008082F01LogH0 := by
  have hBridge1 : q11EdgeS003G008082F01LogY = N3.frac (-60876644941) (2138146610611) := rfl
  have hInt2 : (2138146610611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2138146610611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4571670928467307257793321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-60876644941 : Int) * (-60876644941 : Int) * (4571670928467307257793321 : Int) = (3705965899272580893481 : Int) * 2138146610611 * 2138146610611 := rfl
  have hBridge6 : (q11EdgeS003G008082F01LogY * q11EdgeS003G008082F01LogY) = N3.frac (3705965899272580893481) (4571670928467307257793321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082F01LogY ^ 2) = (q11EdgeS003G008082F01LogY * q11EdgeS003G008082F01LogY) := pow_two q11EdgeS003G008082F01LogY
  have hBridge8 : (q11EdgeS003G008082F01LogY ^ 2) = N3.frac (3705965899272580893481) (4571670928467307257793321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G008082F01LogH0 = N3.frac (988774829339501923190392464728318042956114305626311436304986687980649518639135601634373305094126970096766071829331497863347924) (988507592383984819374689852619795546690316351028326444042340915463304006606235535384988196449320030884503057676212764280947495) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G008082F01LogH1 = N3.frac (72109933761008961061997229995604317947720468028046745182275634689128964430249097276724584822699131109) (216224572558067002521806747662477354986139686032711328300704422551368458437991813892239437338259142095) := rfl
  have hInt19 : (4571670928467307257793321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (216224572558067002521806747662477354986139686032711328300704422551368458437991813892239437338259142095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (988507592383984819374689852619795546690316351028326444042340915463304006606235535384988196449320030884503057676212764280947495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3705965899272580893481 : Int) * (72109933761008961061997229995604317947720468028046745182275634689128964430249097276724584822699131109 : Int) * (988507592383984819374689852619795546690316351028326444042340915463304006606235535384988196449320030884503057676212764280947495 : Int) = (267236955517103815702612108522496265797954597984992262645772517345512032900066249385108644806939212263014153118733582400429 : Int) * 4571670928467307257793321 * 216224572558067002521806747662477354986139686032711328300704422551368458437991813892239437338259142095 := rfl
  have hBridge23 : ((q11EdgeS003G008082F01LogY ^ 2) * q11EdgeS003G008082F01LogH1) = N3.frac (267236955517103815702612108522496265797954597984992262645772517345512032900066249385108644806939212263014153118733582400429) (988507592383984819374689852619795546690316351028326444042340915463304006606235535384988196449320030884503057676212764280947495) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (988507592383984819374689852619795546690316351028326444042340915463304006606235535384988196449320030884503057676212764280947495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (988507592383984819374689852619795546690316351028326444042340915463304006606235535384988196449320030884503057676212764280947495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 988507592383984819374689852619795546690316351028326444042340915463304006606235535384988196449320030884503057676212764280947495 + (267236955517103815702612108522496265797954597984992262645772517345512032900066249385108644806939212263014153118733582400429 : Int) * 1) * (988507592383984819374689852619795546690316351028326444042340915463304006606235535384988196449320030884503057676212764280947495 : Int) = (988774829339501923190392464728318042956114305626311436304986687980649518639135601634373305094126970096766071829331497863347924 : Int) * 1 * 988507592383984819374689852619795546690316351028326444042340915463304006606235535384988196449320030884503057676212764280947495 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G008082F01LogY ^ 2) * q11EdgeS003G008082F01LogH1)) = N3.frac (988774829339501923190392464728318042956114305626311436304986687980649518639135601634373305094126970096766071829331497863347924) (988507592383984819374689852619795546690316351028326444042340915463304006606235535384988196449320030884503057676212764280947495) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (988507592383984819374689852619795546690316351028326444042340915463304006606235535384988196449320030884503057676212764280947495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (988507592383984819374689852619795546690316351028326444042340915463304006606235535384988196449320030884503057676212764280947495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (988774829339501923190392464728318042956114305626311436304986687980649518639135601634373305094126970096766071829331497863347924 : Int) * 988507592383984819374689852619795546690316351028326444042340915463304006606235535384988196449320030884503057676212764280947495 = (988774829339501923190392464728318042956114305626311436304986687980649518639135601634373305094126970096766071829331497863347924 : Int) * 988507592383984819374689852619795546690316351028326444042340915463304006606235535384988196449320030884503057676212764280947495 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G008082F01LogY ^ 2) * q11EdgeS003G008082F01LogH1)) = q11EdgeS003G008082F01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G008082F01LogY ^ 2) 0 5 q11EdgeS003G008082F01LogH1 q11EdgeS003G008082F01LogH0 q11EdgeS003G008082F01LogH1_exact hBridge32
theorem q11EdgeS003G008082F01LogP0_exact : (q11EdgeS003G008082F01LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G008082F01LogP0 := by
  have hBridge1 : q11EdgeS003G008082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G008082F01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G008082F01LogP1_exact : (q11EdgeS003G008082F01LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G008082F01LogP1 := by
  have hBridge1 : q11EdgeS003G008082F01LogP1 = N3.frac (3705965899272580893481) (4571670928467307257793321) := rfl
  have hBridge2 : q11EdgeS003G008082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G008082F01LogY = N3.frac (-60876644941) (2138146610611) := rfl
  have hInt4 : (2138146610611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2138146610611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4571670928467307257793321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-60876644941 : Int) * (-60876644941 : Int) * (4571670928467307257793321 : Int) = (3705965899272580893481 : Int) * 2138146610611 * 2138146610611 := rfl
  have hBridge8 : (q11EdgeS003G008082F01LogY * q11EdgeS003G008082F01LogY) = N3.frac (3705965899272580893481) (4571670928467307257793321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G008082F01LogY ^ 2) = (q11EdgeS003G008082F01LogY * q11EdgeS003G008082F01LogY) := pow_two q11EdgeS003G008082F01LogY
  have hBridge10 : (q11EdgeS003G008082F01LogY ^ 2) = N3.frac (3705965899272580893481) (4571670928467307257793321) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4571670928467307257793321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4571670928467307257793321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (3705965899272580893481 : Int) * (4571670928467307257793321 : Int) = (3705965899272580893481 : Int) * 1 * 4571670928467307257793321 := rfl
  have hBridge15 : (q11EdgeS003G008082F01LogP0 * (q11EdgeS003G008082F01LogY ^ 2)) = N3.frac (3705965899272580893481) (4571670928467307257793321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4571670928467307257793321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4571670928467307257793321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3705965899272580893481 : Int) * 4571670928467307257793321 = (3705965899272580893481 : Int) * 4571670928467307257793321 := rfl
  have hBridge19 : (q11EdgeS003G008082F01LogP0 * (q11EdgeS003G008082F01LogY ^ 2)) = q11EdgeS003G008082F01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G008082F01LogY ^ 2) 0 q11EdgeS003G008082F01LogP0 q11EdgeS003G008082F01LogP1 q11EdgeS003G008082F01LogP0_exact hBridge19
theorem q11EdgeS003G008082F01LogP2_exact : (q11EdgeS003G008082F01LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G008082F01LogP2 := by
  have hBridge1 : q11EdgeS003G008082F01LogP2 = N3.frac (13734183246571229192993375152328900268297361) (20900175078193131194012630169730089370490352209041) := rfl
  have hBridge2 : q11EdgeS003G008082F01LogP1 = N3.frac (3705965899272580893481) (4571670928467307257793321) := rfl
  have hBridge3 : q11EdgeS003G008082F01LogY = N3.frac (-60876644941) (2138146610611) := rfl
  have hInt4 : (2138146610611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2138146610611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4571670928467307257793321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-60876644941 : Int) * (-60876644941 : Int) * (4571670928467307257793321 : Int) = (3705965899272580893481 : Int) * 2138146610611 * 2138146610611 := rfl
  have hBridge8 : (q11EdgeS003G008082F01LogY * q11EdgeS003G008082F01LogY) = N3.frac (3705965899272580893481) (4571670928467307257793321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G008082F01LogY ^ 2) = (q11EdgeS003G008082F01LogY * q11EdgeS003G008082F01LogY) := pow_two q11EdgeS003G008082F01LogY
  have hBridge10 : (q11EdgeS003G008082F01LogY ^ 2) = N3.frac (3705965899272580893481) (4571670928467307257793321) := hBridge9.trans hBridge8
  have hInt11 : (4571670928467307257793321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4571670928467307257793321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (20900175078193131194012630169730089370490352209041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3705965899272580893481 : Int) * (3705965899272580893481 : Int) * (20900175078193131194012630169730089370490352209041 : Int) = (13734183246571229192993375152328900268297361 : Int) * 4571670928467307257793321 * 4571670928467307257793321 := rfl
  have hBridge15 : (q11EdgeS003G008082F01LogP1 * (q11EdgeS003G008082F01LogY ^ 2)) = N3.frac (13734183246571229192993375152328900268297361) (20900175078193131194012630169730089370490352209041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (20900175078193131194012630169730089370490352209041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (20900175078193131194012630169730089370490352209041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (13734183246571229192993375152328900268297361 : Int) * 20900175078193131194012630169730089370490352209041 = (13734183246571229192993375152328900268297361 : Int) * 20900175078193131194012630169730089370490352209041 := rfl
  have hBridge19 : (q11EdgeS003G008082F01LogP1 * (q11EdgeS003G008082F01LogY ^ 2)) = q11EdgeS003G008082F01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G008082F01LogY ^ 2) 1 q11EdgeS003G008082F01LogP1 q11EdgeS003G008082F01LogP2 q11EdgeS003G008082F01LogP1_exact hBridge19
theorem q11EdgeS003G008082F01LogP3_exact : (q11EdgeS003G008082F01LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G008082F01LogP3 := by
  have hBridge1 : q11EdgeS003G008082F01LogP3 = N3.frac (50898414766153760004328905030579399610417606770803174279974403641) (95548722804852468152148209459493185241849870571522465925305617015365615161) := rfl
  have hBridge2 : q11EdgeS003G008082F01LogP2 = N3.frac (13734183246571229192993375152328900268297361) (20900175078193131194012630169730089370490352209041) := rfl
  have hBridge3 : q11EdgeS003G008082F01LogY = N3.frac (-60876644941) (2138146610611) := rfl
  have hInt4 : (2138146610611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2138146610611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4571670928467307257793321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-60876644941 : Int) * (-60876644941 : Int) * (4571670928467307257793321 : Int) = (3705965899272580893481 : Int) * 2138146610611 * 2138146610611 := rfl
  have hBridge8 : (q11EdgeS003G008082F01LogY * q11EdgeS003G008082F01LogY) = N3.frac (3705965899272580893481) (4571670928467307257793321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G008082F01LogY ^ 2) = (q11EdgeS003G008082F01LogY * q11EdgeS003G008082F01LogY) := pow_two q11EdgeS003G008082F01LogY
  have hBridge10 : (q11EdgeS003G008082F01LogY ^ 2) = N3.frac (3705965899272580893481) (4571670928467307257793321) := hBridge9.trans hBridge8
  have hInt11 : (20900175078193131194012630169730089370490352209041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4571670928467307257793321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (95548722804852468152148209459493185241849870571522465925305617015365615161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13734183246571229192993375152328900268297361 : Int) * (3705965899272580893481 : Int) * (95548722804852468152148209459493185241849870571522465925305617015365615161 : Int) = (50898414766153760004328905030579399610417606770803174279974403641 : Int) * 20900175078193131194012630169730089370490352209041 * 4571670928467307257793321 := rfl
  have hBridge15 : (q11EdgeS003G008082F01LogP2 * (q11EdgeS003G008082F01LogY ^ 2)) = N3.frac (50898414766153760004328905030579399610417606770803174279974403641) (95548722804852468152148209459493185241849870571522465925305617015365615161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (95548722804852468152148209459493185241849870571522465925305617015365615161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (95548722804852468152148209459493185241849870571522465925305617015365615161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (50898414766153760004328905030579399610417606770803174279974403641 : Int) * 95548722804852468152148209459493185241849870571522465925305617015365615161 = (50898414766153760004328905030579399610417606770803174279974403641 : Int) * 95548722804852468152148209459493185241849870571522465925305617015365615161 := rfl
  have hBridge19 : (q11EdgeS003G008082F01LogP2 * (q11EdgeS003G008082F01LogY ^ 2)) = q11EdgeS003G008082F01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G008082F01LogY ^ 2) 2 q11EdgeS003G008082F01LogP2 q11EdgeS003G008082F01LogP3 q11EdgeS003G008082F01LogP2_exact hBridge19
theorem q11EdgeS003G008082F01LogP4_exact : (q11EdgeS003G008082F01LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G008082F01LogP4 := by
  have hBridge1 : q11EdgeS003G008082F01LogP4 = N3.frac (188627789450397829340397730003144422529131264214708247291658262915633820049273919564321) (436817318299125257619811611439348191891191284914568340001423075861350421086852149277251388562139681) := rfl
  have hBridge2 : q11EdgeS003G008082F01LogP3 = N3.frac (50898414766153760004328905030579399610417606770803174279974403641) (95548722804852468152148209459493185241849870571522465925305617015365615161) := rfl
  have hBridge3 : q11EdgeS003G008082F01LogY = N3.frac (-60876644941) (2138146610611) := rfl
  have hInt4 : (2138146610611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2138146610611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4571670928467307257793321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-60876644941 : Int) * (-60876644941 : Int) * (4571670928467307257793321 : Int) = (3705965899272580893481 : Int) * 2138146610611 * 2138146610611 := rfl
  have hBridge8 : (q11EdgeS003G008082F01LogY * q11EdgeS003G008082F01LogY) = N3.frac (3705965899272580893481) (4571670928467307257793321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G008082F01LogY ^ 2) = (q11EdgeS003G008082F01LogY * q11EdgeS003G008082F01LogY) := pow_two q11EdgeS003G008082F01LogY
  have hBridge10 : (q11EdgeS003G008082F01LogY ^ 2) = N3.frac (3705965899272580893481) (4571670928467307257793321) := hBridge9.trans hBridge8
  have hInt11 : (95548722804852468152148209459493185241849870571522465925305617015365615161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4571670928467307257793321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (436817318299125257619811611439348191891191284914568340001423075861350421086852149277251388562139681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (50898414766153760004328905030579399610417606770803174279974403641 : Int) * (3705965899272580893481 : Int) * (436817318299125257619811611439348191891191284914568340001423075861350421086852149277251388562139681 : Int) = (188627789450397829340397730003144422529131264214708247291658262915633820049273919564321 : Int) * 95548722804852468152148209459493185241849870571522465925305617015365615161 * 4571670928467307257793321 := rfl
  have hBridge15 : (q11EdgeS003G008082F01LogP3 * (q11EdgeS003G008082F01LogY ^ 2)) = N3.frac (188627789450397829340397730003144422529131264214708247291658262915633820049273919564321) (436817318299125257619811611439348191891191284914568340001423075861350421086852149277251388562139681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (436817318299125257619811611439348191891191284914568340001423075861350421086852149277251388562139681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (436817318299125257619811611439348191891191284914568340001423075861350421086852149277251388562139681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (188627789450397829340397730003144422529131264214708247291658262915633820049273919564321 : Int) * 436817318299125257619811611439348191891191284914568340001423075861350421086852149277251388562139681 = (188627789450397829340397730003144422529131264214708247291658262915633820049273919564321 : Int) * 436817318299125257619811611439348191891191284914568340001423075861350421086852149277251388562139681 := rfl
  have hBridge19 : (q11EdgeS003G008082F01LogP3 * (q11EdgeS003G008082F01LogY ^ 2)) = q11EdgeS003G008082F01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G008082F01LogY ^ 2) 3 q11EdgeS003G008082F01LogP3 q11EdgeS003G008082F01LogP4 q11EdgeS003G008082F01LogP3_exact hBridge19
theorem q11EdgeS003G008082F01LogP5_exact : (q11EdgeS003G008082F01LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G008082F01LogP5 := by
  have hBridge1 : q11EdgeS003G008082F01LogP5 = N3.frac (699048155358342638902871036741170962797169106906940164447320885395414958777371520407894819529732544429091401) (1996985035119161251261999702262213225637002729350154432408769526188492942638859667444420598887515213908086985204470230870601) := rfl
  have hBridge2 : q11EdgeS003G008082F01LogP4 = N3.frac (188627789450397829340397730003144422529131264214708247291658262915633820049273919564321) (436817318299125257619811611439348191891191284914568340001423075861350421086852149277251388562139681) := rfl
  have hBridge3 : q11EdgeS003G008082F01LogY = N3.frac (-60876644941) (2138146610611) := rfl
  have hInt4 : (2138146610611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2138146610611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4571670928467307257793321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-60876644941 : Int) * (-60876644941 : Int) * (4571670928467307257793321 : Int) = (3705965899272580893481 : Int) * 2138146610611 * 2138146610611 := rfl
  have hBridge8 : (q11EdgeS003G008082F01LogY * q11EdgeS003G008082F01LogY) = N3.frac (3705965899272580893481) (4571670928467307257793321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G008082F01LogY ^ 2) = (q11EdgeS003G008082F01LogY * q11EdgeS003G008082F01LogY) := pow_two q11EdgeS003G008082F01LogY
  have hBridge10 : (q11EdgeS003G008082F01LogY ^ 2) = N3.frac (3705965899272580893481) (4571670928467307257793321) := hBridge9.trans hBridge8
  have hInt11 : (436817318299125257619811611439348191891191284914568340001423075861350421086852149277251388562139681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4571670928467307257793321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1996985035119161251261999702262213225637002729350154432408769526188492942638859667444420598887515213908086985204470230870601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (188627789450397829340397730003144422529131264214708247291658262915633820049273919564321 : Int) * (3705965899272580893481 : Int) * (1996985035119161251261999702262213225637002729350154432408769526188492942638859667444420598887515213908086985204470230870601 : Int) = (699048155358342638902871036741170962797169106906940164447320885395414958777371520407894819529732544429091401 : Int) * 436817318299125257619811611439348191891191284914568340001423075861350421086852149277251388562139681 * 4571670928467307257793321 := rfl
  have hBridge15 : (q11EdgeS003G008082F01LogP4 * (q11EdgeS003G008082F01LogY ^ 2)) = N3.frac (699048155358342638902871036741170962797169106906940164447320885395414958777371520407894819529732544429091401) (1996985035119161251261999702262213225637002729350154432408769526188492942638859667444420598887515213908086985204470230870601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1996985035119161251261999702262213225637002729350154432408769526188492942638859667444420598887515213908086985204470230870601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1996985035119161251261999702262213225637002729350154432408769526188492942638859667444420598887515213908086985204470230870601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (699048155358342638902871036741170962797169106906940164447320885395414958777371520407894819529732544429091401 : Int) * 1996985035119161251261999702262213225637002729350154432408769526188492942638859667444420598887515213908086985204470230870601 = (699048155358342638902871036741170962797169106906940164447320885395414958777371520407894819529732544429091401 : Int) * 1996985035119161251261999702262213225637002729350154432408769526188492942638859667444420598887515213908086985204470230870601 := rfl
  have hBridge19 : (q11EdgeS003G008082F01LogP4 * (q11EdgeS003G008082F01LogY ^ 2)) = q11EdgeS003G008082F01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G008082F01LogY ^ 2) 4 q11EdgeS003G008082F01LogP4 q11EdgeS003G008082F01LogP5 q11EdgeS003G008082F01LogP4_exact hBridge19
theorem q11EdgeS003G008082F01LogP6_exact : (q11EdgeS003G008082F01LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G008082F01LogP6 := by
  have hBridge1 : q11EdgeS003G008082F01LogP6 = N3.frac (2590648625707419115705532769597039614226331523510830982013367941530750765681223800929729483953415421718400900865579762133594056881) (9129558429638534108754421427490517028793182081846664432483219357714395688496538096001210970286989625838399714441641526298652764503420803275953055921) := rfl
  have hBridge2 : q11EdgeS003G008082F01LogP5 = N3.frac (699048155358342638902871036741170962797169106906940164447320885395414958777371520407894819529732544429091401) (1996985035119161251261999702262213225637002729350154432408769526188492942638859667444420598887515213908086985204470230870601) := rfl
  have hBridge3 : q11EdgeS003G008082F01LogY = N3.frac (-60876644941) (2138146610611) := rfl
  have hInt4 : (2138146610611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2138146610611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4571670928467307257793321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-60876644941 : Int) * (-60876644941 : Int) * (4571670928467307257793321 : Int) = (3705965899272580893481 : Int) * 2138146610611 * 2138146610611 := rfl
  have hBridge8 : (q11EdgeS003G008082F01LogY * q11EdgeS003G008082F01LogY) = N3.frac (3705965899272580893481) (4571670928467307257793321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G008082F01LogY ^ 2) = (q11EdgeS003G008082F01LogY * q11EdgeS003G008082F01LogY) := pow_two q11EdgeS003G008082F01LogY
  have hBridge10 : (q11EdgeS003G008082F01LogY ^ 2) = N3.frac (3705965899272580893481) (4571670928467307257793321) := hBridge9.trans hBridge8
  have hInt11 : (1996985035119161251261999702262213225637002729350154432408769526188492942638859667444420598887515213908086985204470230870601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4571670928467307257793321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (9129558429638534108754421427490517028793182081846664432483219357714395688496538096001210970286989625838399714441641526298652764503420803275953055921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (699048155358342638902871036741170962797169106906940164447320885395414958777371520407894819529732544429091401 : Int) * (3705965899272580893481 : Int) * (9129558429638534108754421427490517028793182081846664432483219357714395688496538096001210970286989625838399714441641526298652764503420803275953055921 : Int) = (2590648625707419115705532769597039614226331523510830982013367941530750765681223800929729483953415421718400900865579762133594056881 : Int) * 1996985035119161251261999702262213225637002729350154432408769526188492942638859667444420598887515213908086985204470230870601 * 4571670928467307257793321 := rfl
  have hBridge15 : (q11EdgeS003G008082F01LogP5 * (q11EdgeS003G008082F01LogY ^ 2)) = N3.frac (2590648625707419115705532769597039614226331523510830982013367941530750765681223800929729483953415421718400900865579762133594056881) (9129558429638534108754421427490517028793182081846664432483219357714395688496538096001210970286989625838399714441641526298652764503420803275953055921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9129558429638534108754421427490517028793182081846664432483219357714395688496538096001210970286989625838399714441641526298652764503420803275953055921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (9129558429638534108754421427490517028793182081846664432483219357714395688496538096001210970286989625838399714441641526298652764503420803275953055921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2590648625707419115705532769597039614226331523510830982013367941530750765681223800929729483953415421718400900865579762133594056881 : Int) * 9129558429638534108754421427490517028793182081846664432483219357714395688496538096001210970286989625838399714441641526298652764503420803275953055921 = (2590648625707419115705532769597039614226331523510830982013367941530750765681223800929729483953415421718400900865579762133594056881 : Int) * 9129558429638534108754421427490517028793182081846664432483219357714395688496538096001210970286989625838399714441641526298652764503420803275953055921 := rfl
  have hBridge19 : (q11EdgeS003G008082F01LogP5 * (q11EdgeS003G008082F01LogY ^ 2)) = q11EdgeS003G008082F01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G008082F01LogY ^ 2) 5 q11EdgeS003G008082F01LogP5 q11EdgeS003G008082F01LogP6 q11EdgeS003G008082F01LogP5_exact hBridge19
def q11EdgeS003G008082F01LogPositive : QI := ⟨((2985866707107 : Rat) / 1099511627776), ((2985866707109 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G008082F01LogPositive_exact : logPos q11EdgeS003G008082F01LogArgument q11EdgeS003G008082F01LogK = q11EdgeS003G008082F01LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G008082F01LogArgument q11EdgeS003G008082F01LogK q11EdgeS003G008082F01LogDown q11EdgeS003G008082F01LogUp q11EdgeS003G008082F01LogY q11EdgeS003G008082F01LogH0 q11EdgeS003G008082F01LogP6 q11EdgeS003G008082F01LogPositive
    q11EdgeS003G008082F01LogDown_exact q11EdgeS003G008082F01LogUp_exact q11EdgeS003G008082F01LogY_exact q11EdgeS003G008082F01LogH0_exact q11EdgeS003G008082F01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G008082F01LogDown = N3.frac (1038634982835) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G008082F01LogUp = N3.frac (259658745709) (274877906944) := rfl
  have hBridge6 : q11EdgeS003G008082F01LogY = N3.frac (-60876644941) (2138146610611) := rfl
  have hBridge7 : q11EdgeS003G008082F01LogH0 = N3.frac (988774829339501923190392464728318042956114305626311436304986687980649518639135601634373305094126970096766071829331497863347924) (988507592383984819374689852619795546690316351028326444042340915463304006606235535384988196449320030884503057676212764280947495) := rfl
  have hBridge8 : q11EdgeS003G008082F01LogP6 = N3.frac (2590648625707419115705532769597039614226331523510830982013367941530750765681223800929729483953415421718400900865579762133594056881) (9129558429638534108754421427490517028793182081846664432483219357714395688496538096001210970286989625838399714441641526298652764503420803275953055921) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1038634982835 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1038634982834 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G008082F01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2138146610611 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2138146610610 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-60876644941 : Int) * 1 < (0 : Int) * 2138146610611 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 60876644940 rfl
  have hBridge16 : q11EdgeS003G008082F01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G008082F01LogY) = N3.frac (60876644941) (2138146610611) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-60876644941) (2138146610611))
  have hInt18 : (2138146610611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (988507592383984819374689852619795546690316351028326444042340915463304006606235535384988196449320030884503057676212764280947495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2113574158219057098784070152818350966999691704806569490780793382172030340472618862881357469248355448871330053175460167826202972997900869445 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-60876644941 : Int) * (988774829339501923190392464728318042956114305626311436304986687980649518639135601634373305094126970096766071829331497863347924 : Int) * (2113574158219057098784070152818350966999691704806569490780793382172030340472618862881357469248355448871330053175460167826202972997900869445 : Int) = (-60193294212298728123848176017707683529163356628623719935426411591929553024757219527848162995263834142952952567089515944814731706897452484 : Int) * 2138146610611 * 988507592383984819374689852619795546690316351028326444042340915463304006606235535384988196449320030884503057676212764280947495 := rfl
  have hBridge22 : (q11EdgeS003G008082F01LogY * q11EdgeS003G008082F01LogH0) = N3.frac (-60193294212298728123848176017707683529163356628623719935426411591929553024757219527848162995263834142952952567089515944814731706897452484) (2113574158219057098784070152818350966999691704806569490780793382172030340472618862881357469248355448871330053175460167826202972997900869445) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2113574158219057098784070152818350966999691704806569490780793382172030340472618862881357469248355448871330053175460167826202972997900869445 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2113574158219057098784070152818350966999691704806569490780793382172030340472618862881357469248355448871330053175460167826202972997900869445 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-60193294212298728123848176017707683529163356628623719935426411591929553024757219527848162995263834142952952567089515944814731706897452484 : Int) * (2113574158219057098784070152818350966999691704806569490780793382172030340472618862881357469248355448871330053175460167826202972997900869445 : Int) = (-120386588424597456247696352035415367058326713257247439870852823183859106049514439055696325990527668285905905134179031889629463413794904968 : Int) * 1 * 2113574158219057098784070152818350966999691704806569490780793382172030340472618862881357469248355448871330053175460167826202972997900869445 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G008082F01LogY * q11EdgeS003G008082F01LogH0)) = N3.frac (-120386588424597456247696352035415367058326713257247439870852823183859106049514439055696325990527668285905905134179031889629463413794904968) (2113574158219057098784070152818350966999691704806569490780793382172030340472618862881357469248355448871330053175460167826202972997900869445) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2138146610611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (9129558429638534108754421427490517028793182081846664432483219357714395688496538096001210970286989625838399714441641526298652764503420803275953055921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19520334412706715430511781838149161284458120564005822348129881319830659517120984692372228568670677498436893418645626097814533228558594363039546031838233894977731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (60876644941 : Int) * (2590648625707419115705532769597039614226331523510830982013367941530750765681223800929729483953415421718400900865579762133594056881 : Int) * (19520334412706715430511781838149161284458120564005822348129881319830659517120984692372228568670677498436893418645626097814533228558594363039546031838233894977731 : Int) = (157709996554080158456281915123999340239967996569724451459890157492159562395539749319557607485811227612224871728288438747522042008972394889021 : Int) * 2138146610611 * 9129558429638534108754421427490517028793182081846664432483219357714395688496538096001210970286989625838399714441641526298652764503420803275953055921 := rfl
  have hBridge32 : ((-q11EdgeS003G008082F01LogY) * q11EdgeS003G008082F01LogP6) = N3.frac (157709996554080158456281915123999340239967996569724451459890157492159562395539749319557607485811227612224871728288438747522042008972394889021) (19520334412706715430511781838149161284458120564005822348129881319830659517120984692372228568670677498436893418645626097814533228558594363039546031838233894977731) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2138146610611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2138146610611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4571670928467307257793321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-60876644941 : Int) * (-60876644941 : Int) * (4571670928467307257793321 : Int) = (3705965899272580893481 : Int) * 2138146610611 * 2138146610611 := rfl
  have hBridge37 : (q11EdgeS003G008082F01LogY * q11EdgeS003G008082F01LogY) = N3.frac (3705965899272580893481) (4571670928467307257793321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G008082F01LogY ^ 2) = (q11EdgeS003G008082F01LogY * q11EdgeS003G008082F01LogY) := pow_two q11EdgeS003G008082F01LogY
  have hBridge39 : (q11EdgeS003G008082F01LogY ^ 2) = N3.frac (3705965899272580893481) (4571670928467307257793321) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4571670928467307257793321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4571670928467307257793321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4571670928467307257793321 - (3705965899272580893481 : Int) * 1) * (4571670928467307257793321 : Int) = (4567964962568034676899840 : Int) * 1 * 4571670928467307257793321 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G008082F01LogY ^ 2)) = N3.frac (4567964962568034676899840) (4571670928467307257793321) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (19520334412706715430511781838149161284458120564005822348129881319830659517120984692372228568670677498436893418645626097814533228558594363039546031838233894977731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4571670928467307257793321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (19504510506129051640385492259574461395678202297099955404221285089583043430563789967168761225742751193183532091523231483664035977345681169026113612864121198346240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4567964962568034676899840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (157709996554080158456281915123999340239967996569724451459890157492159562395539749319557607485811227612224871728288438747522042008972394889021 : Int) * 4571670928467307257793321 * (19504510506129051640385492259574461395678202297099955404221285089583043430563789967168761225742751193183532091523231483664035977345681169026113612864121198346240 : Int) = (157709996554080158456281915123999340239967996569724451459890157492159562395539749319557607485811227612224871728288438747522042008972394889021 : Int) * 19520334412706715430511781838149161284458120564005822348129881319830659517120984692372228568670677498436893418645626097814533228558594363039546031838233894977731 * (4567964962568034676899840 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G008082F01LogY) * q11EdgeS003G008082F01LogP6) / ((1 : Rat) - (q11EdgeS003G008082F01LogY ^ 2))) = N3.frac (157709996554080158456281915123999340239967996569724451459890157492159562395539749319557607485811227612224871728288438747522042008972394889021) (19504510506129051640385492259574461395678202297099955404221285089583043430563789967168761225742751193183532091523231483664035977345681169026113612864121198346240) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (19504510506129051640385492259574461395678202297099955404221285089583043430563789967168761225742751193183532091523231483664035977345681169026113612864121198346240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (9752255253064525820192746129787230697839101148549977702110642544791521715281894983584380612871375596591766045761615741832017988672840584513056806432060599173120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (157709996554080158456281915123999340239967996569724451459890157492159562395539749319557607485811227612224871728288438747522042008972394889021 : Int) * (9752255253064525820192746129787230697839101148549977702110642544791521715281894983584380612871375596591766045761615741832017988672840584513056806432060599173120 : Int) = (157709996554080158456281915123999340239967996569724451459890157492159562395539749319557607485811227612224871728288438747522042008972394889021 : Int) * 1 * 19504510506129051640385492259574461395678202297099955404221285089583043430563789967168761225742751193183532091523231483664035977345681169026113612864121198346240 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G008082F01LogY) * q11EdgeS003G008082F01LogP6) / ((1 : Rat) - (q11EdgeS003G008082F01LogY ^ 2)))) = N3.frac (157709996554080158456281915123999340239967996569724451459890157492159562395539749319557607485811227612224871728288438747522042008972394889021) (9752255253064525820192746129787230697839101148549977702110642544791521715281894983584380612871375596591766045761615741832017988672840584513056806432060599173120) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge61 : (q11EdgeS003G008082F01LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS003G008082F01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G008082F01LogK : Rat) = N3.frac (4) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (4 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G008082F01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((259658745709 : Int) * 1099511627776 - (1038634982835 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS003G008082F01LogUp - q11EdgeS003G008082F01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1038634982835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1038634982835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (1038634982835 : Int) = (1 : Int) * 1099511627776 * (1038634982835 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G008082F01LogUp - q11EdgeS003G008082F01LogDown) / q11EdgeS003G008082F01LogDown) = N3.frac (1) (1038634982835) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (2113574158219057098784070152818350966999691704806569490780793382172030340472618862881357469248355448871330053175460167826202972997900869445 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (9752255253064525820192746129787230697839101148549977702110642544791521715281894983584380612871375596591766045761615741832017988672840584513056806432060599173120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (321824423351129352066360622282978613028690337902149264169651203978120216604302534458284560224755394687528279510133319480456593626203739288930874612257999772712960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-120386588424597456247696352035415367058326713257247439870852823183859106049514439055696325990527668285905905134179031889629463413794904968 : Int) * 9752255253064525820192746129787230697839101148549977702110642544791521715281894983584380612871375596591766045761615741832017988672840584513056806432060599173120 - (157709996554080158456281915123999340239967996569724451459890157492159562395539749319557607485811227612224871728288438747522042008972394889021 : Int) * 2113574158219057098784070152818350966999691704806569490780793382172030340472618862881357469248355448871330053175460167826202972997900869445) * (321824423351129352066360622282978613028690337902149264169651203978120216604302534458284560224755394687528279510133319480456593626203739288930874612257999772712960 : Int) = (-18330723929555323870292602003986942827175690881614413209760532726098259629281078359499750091412132192541211653197176495426011854314686259128785731236684953151197 : Int) * 2113574158219057098784070152818350966999691704806569490780793382172030340472618862881357469248355448871330053175460167826202972997900869445 * 9752255253064525820192746129787230697839101148549977702110642544791521715281894983584380612871375596591766045761615741832017988672840584513056806432060599173120 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G008082F01LogY * q11EdgeS003G008082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS003G008082F01LogY) * q11EdgeS003G008082F01LogP6) / ((1 : Rat) - (q11EdgeS003G008082F01LogY ^ 2))))) = N3.frac (-18330723929555323870292602003986942827175690881614413209760532726098259629281078359499750091412132192541211653197176495426011854314686259128785731236684953151197) (321824423351129352066360622282978613028690337902149264169651203978120216604302534458284560224755394687528279510133319480456593626203739288930874612257999772712960) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G008082F01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (321824423351129352066360622282978613028690337902149264169651203978120216604302534458284560224755394687528279510133319480456593626203739288930874612257999772712960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (30691568694222388464580595234201299002522500791754652420964355848133107815199140020206886312938250988724544478429157207532557833309530190365874730325508096000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-18330723929555323870292602003986942827175690881614413209760532726098259629281078359499750091412132192541211653197176495426011854314686259128785731236684953151197 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 321824423351129352066360622282978613028690337902149264169651203978120216604302534458284560224755394687528279510133319480456593626203739288930874612257999772712960) * (30691568694222388464580595234201299002522500791754652420964355848133107815199140020206886312938250988724544478429157207532557833309530190365874730325508096000000000000000000000 : Int) = (83346943168173486917017979727433806944160907171044080295839650281642326326536679848196821878508677491529974266376258163185238946623232052329226438458958772466303065192441582003 : Int) * 321824423351129352066360622282978613028690337902149264169651203978120216604302534458284560224755394687528279510133319480456593626203739288930874612257999772712960 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G008082F01LogY * q11EdgeS003G008082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS003G008082F01LogY) * q11EdgeS003G008082F01LogP6) / ((1 : Rat) - (q11EdgeS003G008082F01LogY ^ 2))))) + ((q11EdgeS003G008082F01LogK : Rat) * L2.lo)) = N3.frac (83346943168173486917017979727433806944160907171044080295839650281642326326536679848196821878508677491529974266376258163185238946623232052329226438458958772466303065192441582003) (30691568694222388464580595234201299002522500791754652420964355848133107815199140020206886312938250988724544478429157207532557833309530190365874730325508096000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (2113574158219057098784070152818350966999691704806569490780793382172030340472618862881357469248355448871330053175460167826202972997900869445 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (9752255253064525820192746129787230697839101148549977702110642544791521715281894983584380612871375596591766045761615741832017988672840584513056806432060599173120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (321824423351129352066360622282978613028690337902149264169651203978120216604302534458284560224755394687528279510133319480456593626203739288930874612257999772712960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-120386588424597456247696352035415367058326713257247439870852823183859106049514439055696325990527668285905905134179031889629463413794904968 : Int) * 9752255253064525820192746129787230697839101148549977702110642544791521715281894983584380612871375596591766045761615741832017988672840584513056806432060599173120 + (157709996554080158456281915123999340239967996569724451459890157492159562395539749319557607485811227612224871728288438747522042008972394889021 : Int) * 2113574158219057098784070152818350966999691704806569490780793382172030340472618862881357469248355448871330053175460167826202972997900869445) * (321824423351129352066360622282978613028690337902149264169651203978120216604302534458284560224755394687528279510133319480456593626203739288930874612257999772712960 : Int) = (-18330723929555323859883742231417652369061084483430456753922644952496445832928327965017218973306508737450409559133635473019170320247649301792330958644506890475811 : Int) * 2113574158219057098784070152818350966999691704806569490780793382172030340472618862881357469248355448871330053175460167826202972997900869445 * 9752255253064525820192746129787230697839101148549977702110642544791521715281894983584380612871375596591766045761615741832017988672840584513056806432060599173120 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G008082F01LogY * q11EdgeS003G008082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G008082F01LogY) * q11EdgeS003G008082F01LogP6) / ((1 : Rat) - (q11EdgeS003G008082F01LogY ^ 2))))) = N3.frac (-18330723929555323859883742231417652369061084483430456753922644952496445832928327965017218973306508737450409559133635473019170320247649301792330958644506890475811) (321824423351129352066360622282978613028690337902149264169651203978120216604302534458284560224755394687528279510133319480456593626203739288930874612257999772712960) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (321824423351129352066360622282978613028690337902149264169651203978120216604302534458284560224755394687528279510133319480456593626203739288930874612257999772712960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1038634982835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (64364884670225870413272124456595722605738067580429852833930240795624043320860506891656912044951078937505655902026663896091318725240747857786174922451599954542592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-18330723929555323859883742231417652369061084483430456753922644952496445832928327965017218973306508737450409559133635473019170320247649301792330958644506890475811 : Int) * 1038634982835 + (1 : Int) * 321824423351129352066360622282978613028690337902149264169651203978120216604302534458284560224755394687528279510133319480456593626203739288930874612257999772712960) * (64364884670225870413272124456595722605738067580429852833930240795624043320860506891656912044951078937505655902026663896091318725240747857786174922451599954542592 : Int) = (-3666144785849094122293315794553718180370513372798894159178074705058573178403566991987126230419053120914674040818738954637298094799811498376965056806379841783047 : Int) * 321824423351129352066360622282978613028690337902149264169651203978120216604302534458284560224755394687528279510133319480456593626203739288930874612257999772712960 * 1038634982835 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G008082F01LogY * q11EdgeS003G008082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G008082F01LogY) * q11EdgeS003G008082F01LogP6) / ((1 : Rat) - (q11EdgeS003G008082F01LogY ^ 2))))) + ((q11EdgeS003G008082F01LogUp - q11EdgeS003G008082F01LogDown) / q11EdgeS003G008082F01LogDown)) = N3.frac (-3666144785849094122293315794553718180370513372798894159178074705058573178403566991987126230419053120914674040818738954637298094799811498376965056806379841783047) (64364884670225870413272124456595722605738067580429852833930240795624043320860506891656912044951078937505655902026663896091318725240747857786174922451599954542592) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G008082F01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (64364884670225870413272124456595722605738067580429852833930240795624043320860506891656912044951078937505655902026663896091318725240747857786174922451599954542592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (30691568694222388464580595234201299002522500791754652420964355848133107815199140020206886312938250988724544478429157207532557833309530190365874730325508096000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-3666144785849094122293315794553718180370513372798894159178074705058573178403566991987126230419053120914674040818738954637298094799811498376965056806379841783047 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 64364884670225870413272124456595722605738067580429852833930240795624043320860506891656912044951078937505655902026663896091318725240747857786174922451599954542592) * (30691568694222388464580595234201299002522500791754652420964355848133107815199140020206886312938250988724544478429157207532557833309530190365874730325508096000000000000000000000 : Int) = (83346943168203036826620461638580244525565456436595824458016251744236739205902777128267756155636332208574898019161225900477493823556917550105809806923390602051539185268528770637 : Int) * 64364884670225870413272124456595722605738067580429852833930240795624043320860506891656912044951078937505655902026663896091318725240747857786174922451599954542592 * 125000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G008082F01LogY * q11EdgeS003G008082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G008082F01LogY) * q11EdgeS003G008082F01LogP6) / ((1 : Rat) - (q11EdgeS003G008082F01LogY ^ 2))))) + ((q11EdgeS003G008082F01LogUp - q11EdgeS003G008082F01LogDown) / q11EdgeS003G008082F01LogDown)) + ((q11EdgeS003G008082F01LogK : Rat) * L2.hi)) = N3.frac (83346943168203036826620461638580244525565456436595824458016251744236739205902777128267756155636332208574898019161225900477493823556917550105809806923390602051539185268528770637) (30691568694222388464580595234201299002522500791754652420964355848133107815199140020206886312938250988724544478429157207532557833309530190365874730325508096000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (30691568694222388464580595234201299002522500791754652420964355848133107815199140020206886312938250988724544478429157207532557833309530190365874730325508096000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (2985866707107 : Int) * 30691568694222388464580595234201299002522500791754652420964355848133107815199140020206886312938250988724544478429157207532557833309530190365874730325508096000000000000000000000 ≤ (83346943168173486917017979727433806944160907171044080295839650281642326326536679848196821878508677491529974266376258163185238946623232052329226438458958772466303065192441582003 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26102296202435132215063758623108256348243618695334752166550264314860066868107125970562290526291850642924614651336036980255943045727737028218356034310455046679690519907116515328 rfl
  have hInt115 : (83346943168173486917017979727433806944160907171044080295839650281642326326536679848196821878508677491529974266376258163185238946623232052329226438458958772466303065192441582003 : Int) * 1099511627776 < ((2985866707107 : Int)+1) * 30691568694222388464580595234201299002522500791754652420964355848133107815199140020206886312938250988724544478429157207532557833309530190365874730325508096000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4589272491787256249516836611093042654278882096419900254414091533273040947092014049644595786646400345799929827093120227276614787581793162147518696015053049320309480092883484671 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G008082F01LogY * q11EdgeS003G008082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS003G008082F01LogY) * q11EdgeS003G008082F01LogP6) / ((1 : Rat) - (q11EdgeS003G008082F01LogY ^ 2))))) + ((q11EdgeS003G008082F01LogK : Rat) * L2.lo))) = N3.frac (2985866707107) 1099511627776 := root129_rdn_cert (2985866707107 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (30691568694222388464580595234201299002522500791754652420964355848133107815199140020206886312938250988724544478429157207532557833309530190365874730325508096000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((2985866707109 : Int)-1) * 30691568694222388464580595234201299002522500791754652420964355848133107815199140020206886312938250988724544478429157207532557833309530190365874730325508096000000000000000000000 < (83346943168203036826620461638580244525565456436595824458016251744236739205902777128267756155636332208574898019161225900477493823556917550105809806923390602051539185268528770637 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27901196715871282964698146822603428684104624414280505062391189541563702492067097740096927896702407596606560306757578147554482479594215073949107810233748272848908267776022413311 rfl
  have hInt119 : (83346943168203036826620461638580244525565456436595824458016251744236739205902777128267756155636332208574898019161225900477493823556917550105809806923390602051539185268528770637 : Int) * 1099511627776 ≤ (2985866707109 : Int) * 30691568694222388464580595234201299002522500791754652420964355848133107815199140020206886312938250988724544478429157207532557833309530190365874730325508096000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2790371978351105499882448411597870318417876377474147358573166306569405323132042280109958416235843392117984171671579059978075353715315116416766920091759823151091732223977586688 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G008082F01LogY * q11EdgeS003G008082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G008082F01LogY) * q11EdgeS003G008082F01LogP6) / ((1 : Rat) - (q11EdgeS003G008082F01LogY ^ 2))))) + ((q11EdgeS003G008082F01LogUp - q11EdgeS003G008082F01LogDown) / q11EdgeS003G008082F01LogDown)) + ((q11EdgeS003G008082F01LogK : Rat) * L2.hi))) = N3.frac (2985866707109) 1099511627776 := root129_rup_cert (2985866707109 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G008082F01LogPositive.lo = N3.frac (2985866707107) (1099511627776) := rfl
  have hBridge122 : q11EdgeS003G008082F01LogPositive.hi = N3.frac (2985866707109) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (2985866707107 : Int) * 1099511627776 = (2985866707107 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G008082F01LogY * q11EdgeS003G008082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS003G008082F01LogY) * q11EdgeS003G008082F01LogP6) / ((1 : Rat) - (q11EdgeS003G008082F01LogY ^ 2))))) + ((q11EdgeS003G008082F01LogK : Rat) * L2.lo))) = q11EdgeS003G008082F01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (2985866707109 : Int) * 1099511627776 = (2985866707109 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G008082F01LogY * q11EdgeS003G008082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G008082F01LogY) * q11EdgeS003G008082F01LogP6) / ((1 : Rat) - (q11EdgeS003G008082F01LogY ^ 2))))) + ((q11EdgeS003G008082F01LogUp - q11EdgeS003G008082F01LogDown) / q11EdgeS003G008082F01LogDown)) + ((q11EdgeS003G008082F01LogK : Rat) * L2.hi))) = q11EdgeS003G008082F01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G008082F01LogValue : QI := ⟨((2985866707107 : Rat) / 1099511627776), ((2985866707109 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G008082F01LogValue_exact : logI q11EdgeS003G008082F01LogArgument = q11EdgeS003G008082F01LogValue := by
  refine q11LogI082_exact q11EdgeS003G008082F01LogArgument q11EdgeS003G008082F01LogK q11EdgeS003G008082F01LogPositive q11EdgeS003G008082F01LogValue q11EdgeS003G008082F01LogK_exact q11EdgeS003G008082F01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G008082F01LogArgument = N3.frac (6167267819664558060564687490675721) (408046546151576629896168025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (408046546151576629896168025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 408046546151576629896168024999999 rfl
  have hInt7 : (0 : Int) * 408046546151576629896168025000000 < (6167267819664558060564687490675721 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6167267819664558060564687490675720 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G008082F01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G008082F01LogPositive.lo = N3.frac (2985866707107) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G008082F01LogPositive.hi = N3.frac (2985866707109) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G008082F01LogValue.lo = N3.frac (2985866707107) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G008082F01LogValue.hi = N3.frac (2985866707109) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2985866707107 : Int) * 1099511627776 = (2985866707107 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G008082F01LogPositive.lo = q11EdgeS003G008082F01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2985866707109 : Int) * 1099511627776 = (2985866707109 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G008082F01LogPositive.hi = q11EdgeS003G008082F01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G008082F01AtanMagnitude : Rat := ((78398178711880189 : Rat) / 4581854900000000)
def q11EdgeS003G008082F01AtanReduced : Rat := ((4581854900000000 : Rat) / 78398178711880189)
def q11EdgeS003G008082F01AtanRatio : Rat := ((4581854900000000 : Rat) / 78398178711880189)
def q11EdgeS003G008082F01AtanDown : Rat := ((16064795197 : Rat) / 274877906944)
def q11EdgeS003G008082F01AtanUp : Rat := ((64259180789 : Rat) / 1099511627776)
def q11EdgeS003G008082F01AtanIndex : Nat := 0
theorem q11EdgeS003G008082F01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G008082F01AtanArgument = q11EdgeS003G008082F01AtanMagnitude := by
  have hBridge1 : q11EdgeS003G008082F01AtanArgument = N3.frac (78398178711880189) (4581854900000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (4581854900000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4581854899999999 rfl
  have hInt5 : (0 : Int) * 4581854900000000 ≤ (78398178711880189 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 78398178711880189 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G008082F01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G008082F01AtanMagnitude = N3.frac (78398178711880189) (4581854900000000) := rfl
  have hInt8 : (4581854900000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4581854900000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (78398178711880189 : Int) * 4581854900000000 = (78398178711880189 : Int) * 4581854900000000 := rfl
  have hBridge11 : q11EdgeS003G008082F01AtanArgument = q11EdgeS003G008082F01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G008082F01AtanReduced_exact : q11AtanPArg082 q11EdgeS003G008082F01AtanMagnitude = q11EdgeS003G008082F01AtanReduced := by
  have hBridge1 : q11EdgeS003G008082F01AtanMagnitude = N3.frac (78398178711880189) (4581854900000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (4581854900000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4581854899999999 rfl
  have hInt5 : (1 : Int) * 4581854900000000 < (78398178711880189 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 73816323811880188 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G008082F01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4581854900000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (78398178711880189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (78398178711880189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 4581854900000000 * (78398178711880189 : Int) = (4581854900000000 : Int) * 1 * (78398178711880189 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G008082F01AtanMagnitude) = N3.frac (4581854900000000) (78398178711880189) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G008082F01AtanReduced = N3.frac (4581854900000000) (78398178711880189) := rfl
  have hInt14 : (78398178711880189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (78398178711880189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (4581854900000000 : Int) * 78398178711880189 = (4581854900000000 : Int) * 78398178711880189 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G008082F01AtanMagnitude) = q11EdgeS003G008082F01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G008082F01AtanIndex_exact : atIdx q11EdgeS003G008082F01AtanReduced = q11EdgeS003G008082F01AtanIndex := by
  have hBridge1 : q11EdgeS003G008082F01AtanReduced = N3.frac (4581854900000000) (78398178711880189) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (78398178711880189 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 78398178711880188 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (4581854900000000 : Int) * 8 < (1 : Int) * 78398178711880189 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 41743339511880188 rfl
  have hBridge13 : q11EdgeS003G008082F01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS003G008082F01AtanIndex]
theorem q11EdgeS003G008082F01AtanRatio_exact : (q11EdgeS003G008082F01AtanReduced - (q11EdgeS003G008082F01AtanIndex : Rat) / 4) / (1 + q11EdgeS003G008082F01AtanReduced * ((q11EdgeS003G008082F01AtanIndex : Rat) / 4)) = q11EdgeS003G008082F01AtanRatio := by
  have hBridge1 : q11EdgeS003G008082F01AtanReduced = N3.frac (4581854900000000) (78398178711880189) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS003G008082F01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS003G008082F01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS003G008082F01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G008082F01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (78398178711880189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (78398178711880189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((4581854900000000 : Int) * 1 - (0 : Int) * 78398178711880189) * (78398178711880189 : Int) = (4581854900000000 : Int) * 78398178711880189 * 1 := rfl
  have hBridge16 : (q11EdgeS003G008082F01AtanReduced - ((q11EdgeS003G008082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (4581854900000000) (78398178711880189) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (78398178711880189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4581854900000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 78398178711880189 * 1 := rfl
  have hBridge22 : (q11EdgeS003G008082F01AtanReduced * ((q11EdgeS003G008082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G008082F01AtanReduced * ((q11EdgeS003G008082F01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (78398178711880189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (78398178711880189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (4581854900000000 : Int) * 1 * (78398178711880189 : Int) = (4581854900000000 : Int) * 78398178711880189 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G008082F01AtanReduced - ((q11EdgeS003G008082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G008082F01AtanReduced * ((q11EdgeS003G008082F01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (4581854900000000) (78398178711880189) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G008082F01AtanRatio = N3.frac (4581854900000000) (78398178711880189) := rfl
  have hInt35 : (78398178711880189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (78398178711880189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (4581854900000000 : Int) * 78398178711880189 = (4581854900000000 : Int) * 78398178711880189 := rfl
  have hBridge38 : ((q11EdgeS003G008082F01AtanReduced - ((q11EdgeS003G008082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G008082F01AtanReduced * ((q11EdgeS003G008082F01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G008082F01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G008082F01AtanDown_exact : rdn q11EdgeS003G008082F01AtanRatio = q11EdgeS003G008082F01AtanDown := by
  have hBridge1 : q11EdgeS003G008082F01AtanRatio = N3.frac (4581854900000000) (78398178711880189) := rfl
  have hInt2 : 0 < (78398178711880189 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (64259180788 : Int) * 78398178711880189 ≤ (4581854900000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 35799674053391068 rfl
  have hInt4 : (4581854900000000 : Int) * 1099511627776 < ((64259180788 : Int)+1) * 78398178711880189 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42598504658489120 rfl
  have hBridge5 : (rdn q11EdgeS003G008082F01AtanRatio) = N3.frac (64259180788) 1099511627776 := root129_rdn_cert (64259180788 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G008082F01AtanDown = N3.frac (16064795197) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (64259180788 : Int) * 274877906944 = (16064795197 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G008082F01AtanRatio) = q11EdgeS003G008082F01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G008082F01AtanUp_exact : rup q11EdgeS003G008082F01AtanRatio = q11EdgeS003G008082F01AtanUp := by
  have hBridge1 : q11EdgeS003G008082F01AtanRatio = N3.frac (4581854900000000) (78398178711880189) := rfl
  have hInt2 : 0 < (78398178711880189 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((64259180789 : Int)-1) * 78398178711880189 < (4581854900000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 35799674053391067 rfl
  have hInt4 : (4581854900000000 : Int) * 1099511627776 ≤ (64259180789 : Int) * 78398178711880189 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 42598504658489121 rfl
  have hBridge5 : (rup q11EdgeS003G008082F01AtanRatio) = N3.frac (64259180789) 1099511627776 := root129_rup_cert (64259180789 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G008082F01AtanUp = N3.frac (64259180789) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (64259180789 : Int) * 1099511627776 = (64259180789 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G008082F01AtanRatio) = q11EdgeS003G008082F01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G008082F01AtanH0 : Rat := ((774845604003672404303839313641561744860729481229851170003736654767066518743401826916624897985297222756531429142518983 : Rat) / (315 * 2 ^ 380))
def q11EdgeS003G008082F01AtanH1 : Rat := ((3415224084189313472724439431383977093812947000526343539904278101450571726415593716767874682673 : Rat) / (315 * 2 ^ 304))
def q11EdgeS003G008082F01AtanH2 : Rat := ((27109500554267987491149396905397800789223972219322549159624390110249623 : Rat) / (315 * 2 ^ 228))
def q11EdgeS003G008082F01AtanH3 : Rat := ((51244799828518197044843001623785395915977133869 : Rat) / (63 * 2 ^ 152))
def q11EdgeS003G008082F01AtanH4 : Rat := ((75346709289323960835565 : Rat) / (9 * 2 ^ 76))
def q11EdgeS003G008082F01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G008082F01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G008082F01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G008082F01AtanP1 : Rat := ((258077644721554268809 : Rat) / (1 * 2 ^ 76))
def q11EdgeS003G008082F01AtanP2 : Rat := ((66604070705024787945379374828490630278481 : Rat) / (1 * 2 ^ 152))
def q11EdgeS003G008082F01AtanP3 : Rat := ((17189021696420667771810207730078258172826536890460914002199129 : Rat) / (1 * 2 ^ 228))
def q11EdgeS003G008082F01AtanP4 : Rat := ((4436102234479941153158359732693210505865834673611418938562351361022698343611667361 : Rat) / (1 * 2 ^ 304))
def q11EdgeS003G008082F01AtanP5 : Rat := ((1144858816418607282227897645862462080059140991537883314533318945960263749000480649215469562907685643049 : Rat) / (1 * 2 ^ 380))
def q11EdgeS003G008082F01AtanP6 : Rat := ((295462466880020451329084237107403948022583738117483560187426564515638501080996094595949752583147060206160838692648168358641 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS003G008082F01AtanH6_exact : hsum (-q11EdgeS003G008082F01AtanDown ^ 2) 6 0 = q11EdgeS003G008082F01AtanH6 := by
  have hBridge1 : q11EdgeS003G008082F01AtanDown = N3.frac (16064795197) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16064795197 : Int) * (16064795197 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (258077644721554268809 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G008082F01AtanDown * q11EdgeS003G008082F01AtanDown) = N3.frac (258077644721554268809) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082F01AtanDown ^ 2) = (q11EdgeS003G008082F01AtanDown * q11EdgeS003G008082F01AtanDown) := pow_two q11EdgeS003G008082F01AtanDown
  have hBridge8 : (q11EdgeS003G008082F01AtanDown ^ 2) = N3.frac (258077644721554268809) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G008082F01AtanDown ^ 2)) = N3.frac (-258077644721554268809) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (258077644721554268809) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G008082F01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G008082F01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G008082F01AtanH5_exact : hsum (-q11EdgeS003G008082F01AtanDown ^ 2) 5 1 = q11EdgeS003G008082F01AtanH5 := by
  have hBridge1 : q11EdgeS003G008082F01AtanDown = N3.frac (16064795197) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16064795197 : Int) * (16064795197 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (258077644721554268809 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G008082F01AtanDown * q11EdgeS003G008082F01AtanDown) = N3.frac (258077644721554268809) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082F01AtanDown ^ 2) = (q11EdgeS003G008082F01AtanDown * q11EdgeS003G008082F01AtanDown) := pow_two q11EdgeS003G008082F01AtanDown
  have hBridge8 : (q11EdgeS003G008082F01AtanDown ^ 2) = N3.frac (258077644721554268809) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G008082F01AtanDown ^ 2)) = N3.frac (-258077644721554268809) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (258077644721554268809) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G008082F01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G008082F01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-258077644721554268809 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G008082F01AtanDown ^ 2)) * q11EdgeS003G008082F01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G008082F01AtanDown ^ 2)) * q11EdgeS003G008082F01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G008082F01AtanDown ^ 2)) * q11EdgeS003G008082F01AtanH6)) = q11EdgeS003G008082F01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G008082F01AtanDown ^ 2) 5 0 q11EdgeS003G008082F01AtanH6 q11EdgeS003G008082F01AtanH5 q11EdgeS003G008082F01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_2b27e3a72b109303 : q11EdgeS003G008082F01AtanH4 = N3.frac (75346709289323960835565) (((9 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS003G008082F01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G008082F01AtanH4_exact : hsum (-q11EdgeS003G008082F01AtanDown ^ 2) 4 2 = q11EdgeS003G008082F01AtanH4 := by
  have hBridge1 : q11EdgeS003G008082F01AtanDown = N3.frac (16064795197) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16064795197 : Int) * (16064795197 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (258077644721554268809 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G008082F01AtanDown * q11EdgeS003G008082F01AtanDown) = N3.frac (258077644721554268809) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082F01AtanDown ^ 2) = (q11EdgeS003G008082F01AtanDown * q11EdgeS003G008082F01AtanDown) := pow_two q11EdgeS003G008082F01AtanDown
  have hBridge8 : (q11EdgeS003G008082F01AtanDown ^ 2) = N3.frac (258077644721554268809) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G008082F01AtanDown ^ 2)) = N3.frac (-258077644721554268809) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (258077644721554268809) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G008082F01AtanH4 = N3.frac (75346709289323960835565) (((9 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_2b27e3a72b109303
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G008082F01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-258077644721554268809 : Int) * (1 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (-23461604065595842619 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G008082F01AtanDown ^ 2)) * q11EdgeS003G008082F01AtanH5) = N3.frac (-23461604065595842619) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 76 : Nat) : Int) + (-23461604065595842619 : Int) * 9) * (((9 * 2 ^ 76 : Nat) : Int) : Int) = (75346709289323960835565 : Int) * 9 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G008082F01AtanDown ^ 2)) * q11EdgeS003G008082F01AtanH5)) = N3.frac (75346709289323960835565) (((9 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (75346709289323960835565 : Int) * ((9 * 2 ^ 76 : Nat) : Int) = (75346709289323960835565 : Int) * ((9 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G008082F01AtanDown ^ 2)) * q11EdgeS003G008082F01AtanH5)) = q11EdgeS003G008082F01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G008082F01AtanDown ^ 2) 4 1 q11EdgeS003G008082F01AtanH5 q11EdgeS003G008082F01AtanH4 q11EdgeS003G008082F01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_90d30ea2f59f27ef : q11EdgeS003G008082F01AtanH3 = N3.frac (51244799828518197044843001623785395915977133869) (((63 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS003G008082F01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G008082F01AtanH3_exact : hsum (-q11EdgeS003G008082F01AtanDown ^ 2) 3 3 = q11EdgeS003G008082F01AtanH3 := by
  have hBridge1 : q11EdgeS003G008082F01AtanDown = N3.frac (16064795197) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16064795197 : Int) * (16064795197 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (258077644721554268809 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G008082F01AtanDown * q11EdgeS003G008082F01AtanDown) = N3.frac (258077644721554268809) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082F01AtanDown ^ 2) = (q11EdgeS003G008082F01AtanDown * q11EdgeS003G008082F01AtanDown) := pow_two q11EdgeS003G008082F01AtanDown
  have hBridge8 : (q11EdgeS003G008082F01AtanDown ^ 2) = N3.frac (258077644721554268809) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G008082F01AtanDown ^ 2)) = N3.frac (-258077644721554268809) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (258077644721554268809) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G008082F01AtanH3 = N3.frac (51244799828518197044843001623785395915977133869) (((63 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_90d30ea2f59f27ef
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G008082F01AtanH4 = N3.frac (75346709289323960835565) (((9 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_2b27e3a72b109303
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-258077644721554268809 : Int) * (75346709289323960835565 : Int) * (((9 * 2 ^ 152 : Nat) : Int) : Int) = (-19445301270908381893613325199489856257392085 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((9 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G008082F01AtanDown ^ 2)) * q11EdgeS003G008082F01AtanH4) = N3.frac (-19445301270908381893613325199489856257392085) (((9 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((9 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((63 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 152 : Nat) : Int) + (-19445301270908381893613325199489856257392085 : Int) * 7) * (((63 * 2 ^ 152 : Nat) : Int) : Int) = (51244799828518197044843001623785395915977133869 : Int) * 7 * ((9 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G008082F01AtanDown ^ 2)) * q11EdgeS003G008082F01AtanH4)) = N3.frac (51244799828518197044843001623785395915977133869) (((63 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (51244799828518197044843001623785395915977133869 : Int) * ((63 * 2 ^ 152 : Nat) : Int) = (51244799828518197044843001623785395915977133869 : Int) * ((63 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G008082F01AtanDown ^ 2)) * q11EdgeS003G008082F01AtanH4)) = q11EdgeS003G008082F01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G008082F01AtanDown ^ 2) 3 2 q11EdgeS003G008082F01AtanH4 q11EdgeS003G008082F01AtanH3 q11EdgeS003G008082F01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_846515d13b26820e : q11EdgeS003G008082F01AtanH2 = N3.frac (27109500554267987491149396905397800789223972219322549159624390110249623) (((315 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS003G008082F01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G008082F01AtanH2_exact : hsum (-q11EdgeS003G008082F01AtanDown ^ 2) 2 4 = q11EdgeS003G008082F01AtanH2 := by
  have hBridge1 : q11EdgeS003G008082F01AtanDown = N3.frac (16064795197) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16064795197 : Int) * (16064795197 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (258077644721554268809 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G008082F01AtanDown * q11EdgeS003G008082F01AtanDown) = N3.frac (258077644721554268809) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082F01AtanDown ^ 2) = (q11EdgeS003G008082F01AtanDown * q11EdgeS003G008082F01AtanDown) := pow_two q11EdgeS003G008082F01AtanDown
  have hBridge8 : (q11EdgeS003G008082F01AtanDown ^ 2) = N3.frac (258077644721554268809) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G008082F01AtanDown ^ 2)) = N3.frac (-258077644721554268809) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (258077644721554268809) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G008082F01AtanH2 = N3.frac (27109500554267987491149396905397800789223972219322549159624390110249623) (((315 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_846515d13b26820e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G008082F01AtanH3 = N3.frac (51244799828518197044843001623785395915977133869) (((63 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_90d30ea2f59f27ef
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-258077644721554268809 : Int) * (51244799828518197044843001623785395915977133869 : Int) * (((63 * 2 ^ 228 : Nat) : Int) : Int) = (-13225137243971484374990860463597385960453871719669580265609804192021 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((63 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G008082F01AtanDown ^ 2)) * q11EdgeS003G008082F01AtanH3) = N3.frac (-13225137243971484374990860463597385960453871719669580265609804192021) (((63 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((315 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 228 : Nat) : Int) + (-13225137243971484374990860463597385960453871719669580265609804192021 : Int) * 5) * (((315 * 2 ^ 228 : Nat) : Int) : Int) = (27109500554267987491149396905397800789223972219322549159624390110249623 : Int) * 5 * ((63 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G008082F01AtanDown ^ 2)) * q11EdgeS003G008082F01AtanH3)) = N3.frac (27109500554267987491149396905397800789223972219322549159624390110249623) (((315 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (27109500554267987491149396905397800789223972219322549159624390110249623 : Int) * ((315 * 2 ^ 228 : Nat) : Int) = (27109500554267987491149396905397800789223972219322549159624390110249623 : Int) * ((315 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G008082F01AtanDown ^ 2)) * q11EdgeS003G008082F01AtanH3)) = q11EdgeS003G008082F01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G008082F01AtanDown ^ 2) 2 3 q11EdgeS003G008082F01AtanH3 q11EdgeS003G008082F01AtanH2 q11EdgeS003G008082F01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_ca72728743c4710b : q11EdgeS003G008082F01AtanH1 = N3.frac (3415224084189313472724439431383977093812947000526343539904278101450571726415593716767874682673) (((315 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS003G008082F01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G008082F01AtanH1_exact : hsum (-q11EdgeS003G008082F01AtanDown ^ 2) 1 5 = q11EdgeS003G008082F01AtanH1 := by
  have hBridge1 : q11EdgeS003G008082F01AtanDown = N3.frac (16064795197) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16064795197 : Int) * (16064795197 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (258077644721554268809 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G008082F01AtanDown * q11EdgeS003G008082F01AtanDown) = N3.frac (258077644721554268809) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082F01AtanDown ^ 2) = (q11EdgeS003G008082F01AtanDown * q11EdgeS003G008082F01AtanDown) := pow_two q11EdgeS003G008082F01AtanDown
  have hBridge8 : (q11EdgeS003G008082F01AtanDown ^ 2) = N3.frac (258077644721554268809) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G008082F01AtanDown ^ 2)) = N3.frac (-258077644721554268809) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (258077644721554268809) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G008082F01AtanH1 = N3.frac (3415224084189313472724439431383977093812947000526343539904278101450571726415593716767874682673) (((315 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_ca72728743c4710b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G008082F01AtanH2 = N3.frac (27109500554267987491149396905397800789223972219322549159624390110249623) (((315 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_846515d13b26820e
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-258077644721554268809 : Int) * (27109500554267987491149396905397800789223972219322549159624390110249623 : Int) * (((315 * 2 ^ 304 : Nat) : Int) : Int) = (-6996356052623152206549325143778216753519900832429361164437853464788857186811949620232909007 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((315 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G008082F01AtanDown ^ 2)) * q11EdgeS003G008082F01AtanH2) = N3.frac (-6996356052623152206549325143778216753519900832429361164437853464788857186811949620232909007) (((315 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((315 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 304 : Nat) : Int) + (-6996356052623152206549325143778216753519900832429361164437853464788857186811949620232909007 : Int) * 3) * (((315 * 2 ^ 304 : Nat) : Int) : Int) = (3415224084189313472724439431383977093812947000526343539904278101450571726415593716767874682673 : Int) * 3 * ((315 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G008082F01AtanDown ^ 2)) * q11EdgeS003G008082F01AtanH2)) = N3.frac (3415224084189313472724439431383977093812947000526343539904278101450571726415593716767874682673) (((315 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (3415224084189313472724439431383977093812947000526343539904278101450571726415593716767874682673 : Int) * ((315 * 2 ^ 304 : Nat) : Int) = (3415224084189313472724439431383977093812947000526343539904278101450571726415593716767874682673 : Int) * ((315 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G008082F01AtanDown ^ 2)) * q11EdgeS003G008082F01AtanH2)) = q11EdgeS003G008082F01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G008082F01AtanDown ^ 2) 1 4 q11EdgeS003G008082F01AtanH2 q11EdgeS003G008082F01AtanH1 q11EdgeS003G008082F01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_6d2c390d2acec049 : q11EdgeS003G008082F01AtanH0 = N3.frac (774845604003672404303839313641561744860729481229851170003736654767066518743401826916624897985297222756531429142518983) (((315 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS003G008082F01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G008082F01AtanH0_exact : hsum (-q11EdgeS003G008082F01AtanDown ^ 2) 0 6 = q11EdgeS003G008082F01AtanH0 := by
  have hBridge1 : q11EdgeS003G008082F01AtanDown = N3.frac (16064795197) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16064795197 : Int) * (16064795197 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (258077644721554268809 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G008082F01AtanDown * q11EdgeS003G008082F01AtanDown) = N3.frac (258077644721554268809) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082F01AtanDown ^ 2) = (q11EdgeS003G008082F01AtanDown * q11EdgeS003G008082F01AtanDown) := pow_two q11EdgeS003G008082F01AtanDown
  have hBridge8 : (q11EdgeS003G008082F01AtanDown ^ 2) = N3.frac (258077644721554268809) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G008082F01AtanDown ^ 2)) = N3.frac (-258077644721554268809) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (258077644721554268809) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G008082F01AtanH0 = N3.frac (774845604003672404303839313641561744860729481229851170003736654767066518743401826916624897985297222756531429142518983) (((315 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_6d2c390d2acec049
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G008082F01AtanH1 = N3.frac (3415224084189313472724439431383977093812947000526343539904278101450571726415593716767874682673) (((315 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_ca72728743c4710b
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-258077644721554268809 : Int) * (3415224084189313472724439431383977093812947000526343539904278101450571726415593716767874682673 : Int) * (((315 * 2 ^ 380 : Nat) : Int) : Int) = (-881392987843905187904288330015651926777885657437311271495371629021128632949506995593468907749553921849059416646457 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((315 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G008082F01AtanDown ^ 2)) * q11EdgeS003G008082F01AtanH1) = N3.frac (-881392987843905187904288330015651926777885657437311271495371629021128632949506995593468907749553921849059416646457) (((315 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((315 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 380 : Nat) : Int) + (-881392987843905187904288330015651926777885657437311271495371629021128632949506995593468907749553921849059416646457 : Int) * 1) * (((315 * 2 ^ 380 : Nat) : Int) : Int) = (774845604003672404303839313641561744860729481229851170003736654767066518743401826916624897985297222756531429142518983 : Int) * 1 * ((315 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G008082F01AtanDown ^ 2)) * q11EdgeS003G008082F01AtanH1)) = N3.frac (774845604003672404303839313641561744860729481229851170003736654767066518743401826916624897985297222756531429142518983) (((315 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (774845604003672404303839313641561744860729481229851170003736654767066518743401826916624897985297222756531429142518983 : Int) * ((315 * 2 ^ 380 : Nat) : Int) = (774845604003672404303839313641561744860729481229851170003736654767066518743401826916624897985297222756531429142518983 : Int) * ((315 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G008082F01AtanDown ^ 2)) * q11EdgeS003G008082F01AtanH1)) = q11EdgeS003G008082F01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G008082F01AtanDown ^ 2) 0 5 q11EdgeS003G008082F01AtanH1 q11EdgeS003G008082F01AtanH0 q11EdgeS003G008082F01AtanH1_exact hBridge33
theorem q11EdgeS003G008082F01AtanP0_exact : (q11EdgeS003G008082F01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G008082F01AtanP0 := by
  have hBridge1 : q11EdgeS003G008082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G008082F01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_a4a89d1bfb6ed1ba : q11EdgeS003G008082F01AtanP1 = N3.frac (258077644721554268809) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS003G008082F01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G008082F01AtanP1_exact : (q11EdgeS003G008082F01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G008082F01AtanP1 := by
  have hBridge1 : q11EdgeS003G008082F01AtanP1 = N3.frac (258077644721554268809) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_a4a89d1bfb6ed1ba
  have hBridge2 : q11EdgeS003G008082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G008082F01AtanDown = N3.frac (16064795197) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16064795197 : Int) * (16064795197 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (258077644721554268809 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G008082F01AtanDown * q11EdgeS003G008082F01AtanDown) = N3.frac (258077644721554268809) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G008082F01AtanDown ^ 2) = (q11EdgeS003G008082F01AtanDown * q11EdgeS003G008082F01AtanDown) := pow_two q11EdgeS003G008082F01AtanDown
  have hBridge10 : (q11EdgeS003G008082F01AtanDown ^ 2) = N3.frac (258077644721554268809) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (258077644721554268809 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (258077644721554268809 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G008082F01AtanP0 * (q11EdgeS003G008082F01AtanDown ^ 2)) = N3.frac (258077644721554268809) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (258077644721554268809 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (258077644721554268809 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G008082F01AtanP0 * (q11EdgeS003G008082F01AtanDown ^ 2)) = q11EdgeS003G008082F01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G008082F01AtanDown ^ 2) 0 q11EdgeS003G008082F01AtanP0 q11EdgeS003G008082F01AtanP1 q11EdgeS003G008082F01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_55b4c5a738ac72ca : q11EdgeS003G008082F01AtanP2 = N3.frac (66604070705024787945379374828490630278481) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS003G008082F01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G008082F01AtanP2_exact : (q11EdgeS003G008082F01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G008082F01AtanP2 := by
  have hBridge1 : q11EdgeS003G008082F01AtanP2 = N3.frac (66604070705024787945379374828490630278481) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_55b4c5a738ac72ca
  have hBridge2 : q11EdgeS003G008082F01AtanP1 = N3.frac (258077644721554268809) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_a4a89d1bfb6ed1ba
  have hBridge3 : q11EdgeS003G008082F01AtanDown = N3.frac (16064795197) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16064795197 : Int) * (16064795197 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (258077644721554268809 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G008082F01AtanDown * q11EdgeS003G008082F01AtanDown) = N3.frac (258077644721554268809) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G008082F01AtanDown ^ 2) = (q11EdgeS003G008082F01AtanDown * q11EdgeS003G008082F01AtanDown) := pow_two q11EdgeS003G008082F01AtanDown
  have hBridge10 : (q11EdgeS003G008082F01AtanDown ^ 2) = N3.frac (258077644721554268809) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (258077644721554268809 : Int) * (258077644721554268809 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (66604070705024787945379374828490630278481 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G008082F01AtanP1 * (q11EdgeS003G008082F01AtanDown ^ 2)) = N3.frac (66604070705024787945379374828490630278481) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (66604070705024787945379374828490630278481 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (66604070705024787945379374828490630278481 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G008082F01AtanP1 * (q11EdgeS003G008082F01AtanDown ^ 2)) = q11EdgeS003G008082F01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G008082F01AtanDown ^ 2) 1 q11EdgeS003G008082F01AtanP1 q11EdgeS003G008082F01AtanP2 q11EdgeS003G008082F01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_bb36e748c46c1e11 : q11EdgeS003G008082F01AtanP3 = N3.frac (17189021696420667771810207730078258172826536890460914002199129) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS003G008082F01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G008082F01AtanP3_exact : (q11EdgeS003G008082F01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G008082F01AtanP3 := by
  have hBridge1 : q11EdgeS003G008082F01AtanP3 = N3.frac (17189021696420667771810207730078258172826536890460914002199129) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_bb36e748c46c1e11
  have hBridge2 : q11EdgeS003G008082F01AtanP2 = N3.frac (66604070705024787945379374828490630278481) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_55b4c5a738ac72ca
  have hBridge3 : q11EdgeS003G008082F01AtanDown = N3.frac (16064795197) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16064795197 : Int) * (16064795197 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (258077644721554268809 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G008082F01AtanDown * q11EdgeS003G008082F01AtanDown) = N3.frac (258077644721554268809) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G008082F01AtanDown ^ 2) = (q11EdgeS003G008082F01AtanDown * q11EdgeS003G008082F01AtanDown) := pow_two q11EdgeS003G008082F01AtanDown
  have hBridge10 : (q11EdgeS003G008082F01AtanDown ^ 2) = N3.frac (258077644721554268809) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (66604070705024787945379374828490630278481 : Int) * (258077644721554268809 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (17189021696420667771810207730078258172826536890460914002199129 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G008082F01AtanP2 * (q11EdgeS003G008082F01AtanDown ^ 2)) = N3.frac (17189021696420667771810207730078258172826536890460914002199129) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (17189021696420667771810207730078258172826536890460914002199129 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (17189021696420667771810207730078258172826536890460914002199129 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G008082F01AtanP2 * (q11EdgeS003G008082F01AtanDown ^ 2)) = q11EdgeS003G008082F01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G008082F01AtanDown ^ 2) 2 q11EdgeS003G008082F01AtanP2 q11EdgeS003G008082F01AtanP3 q11EdgeS003G008082F01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_8252839b6e2ca702 : q11EdgeS003G008082F01AtanP4 = N3.frac (4436102234479941153158359732693210505865834673611418938562351361022698343611667361) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS003G008082F01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G008082F01AtanP4_exact : (q11EdgeS003G008082F01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G008082F01AtanP4 := by
  have hBridge1 : q11EdgeS003G008082F01AtanP4 = N3.frac (4436102234479941153158359732693210505865834673611418938562351361022698343611667361) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_8252839b6e2ca702
  have hBridge2 : q11EdgeS003G008082F01AtanP3 = N3.frac (17189021696420667771810207730078258172826536890460914002199129) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_bb36e748c46c1e11
  have hBridge3 : q11EdgeS003G008082F01AtanDown = N3.frac (16064795197) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16064795197 : Int) * (16064795197 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (258077644721554268809 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G008082F01AtanDown * q11EdgeS003G008082F01AtanDown) = N3.frac (258077644721554268809) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G008082F01AtanDown ^ 2) = (q11EdgeS003G008082F01AtanDown * q11EdgeS003G008082F01AtanDown) := pow_two q11EdgeS003G008082F01AtanDown
  have hBridge10 : (q11EdgeS003G008082F01AtanDown ^ 2) = N3.frac (258077644721554268809) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (17189021696420667771810207730078258172826536890460914002199129 : Int) * (258077644721554268809 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (4436102234479941153158359732693210505865834673611418938562351361022698343611667361 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G008082F01AtanP3 * (q11EdgeS003G008082F01AtanDown ^ 2)) = N3.frac (4436102234479941153158359732693210505865834673611418938562351361022698343611667361) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4436102234479941153158359732693210505865834673611418938562351361022698343611667361 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (4436102234479941153158359732693210505865834673611418938562351361022698343611667361 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G008082F01AtanP3 * (q11EdgeS003G008082F01AtanDown ^ 2)) = q11EdgeS003G008082F01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G008082F01AtanDown ^ 2) 3 q11EdgeS003G008082F01AtanP3 q11EdgeS003G008082F01AtanP4 q11EdgeS003G008082F01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_81b525d9eecc731c : q11EdgeS003G008082F01AtanP5 = N3.frac (1144858816418607282227897645862462080059140991537883314533318945960263749000480649215469562907685643049) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS003G008082F01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G008082F01AtanP5_exact : (q11EdgeS003G008082F01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G008082F01AtanP5 := by
  have hBridge1 : q11EdgeS003G008082F01AtanP5 = N3.frac (1144858816418607282227897645862462080059140991537883314533318945960263749000480649215469562907685643049) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_81b525d9eecc731c
  have hBridge2 : q11EdgeS003G008082F01AtanP4 = N3.frac (4436102234479941153158359732693210505865834673611418938562351361022698343611667361) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_8252839b6e2ca702
  have hBridge3 : q11EdgeS003G008082F01AtanDown = N3.frac (16064795197) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16064795197 : Int) * (16064795197 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (258077644721554268809 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G008082F01AtanDown * q11EdgeS003G008082F01AtanDown) = N3.frac (258077644721554268809) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G008082F01AtanDown ^ 2) = (q11EdgeS003G008082F01AtanDown * q11EdgeS003G008082F01AtanDown) := pow_two q11EdgeS003G008082F01AtanDown
  have hBridge10 : (q11EdgeS003G008082F01AtanDown ^ 2) = N3.frac (258077644721554268809) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4436102234479941153158359732693210505865834673611418938562351361022698343611667361 : Int) * (258077644721554268809 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (1144858816418607282227897645862462080059140991537883314533318945960263749000480649215469562907685643049 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G008082F01AtanP4 * (q11EdgeS003G008082F01AtanDown ^ 2)) = N3.frac (1144858816418607282227897645862462080059140991537883314533318945960263749000480649215469562907685643049) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1144858816418607282227897645862462080059140991537883314533318945960263749000480649215469562907685643049 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (1144858816418607282227897645862462080059140991537883314533318945960263749000480649215469562907685643049 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G008082F01AtanP4 * (q11EdgeS003G008082F01AtanDown ^ 2)) = q11EdgeS003G008082F01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G008082F01AtanDown ^ 2) 4 q11EdgeS003G008082F01AtanP4 q11EdgeS003G008082F01AtanP5 q11EdgeS003G008082F01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_8bee824df70f16dc : q11EdgeS003G008082F01AtanP6 = N3.frac (295462466880020451329084237107403948022583738117483560187426564515638501080996094595949752583147060206160838692648168358641) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS003G008082F01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G008082F01AtanP6_exact : (q11EdgeS003G008082F01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G008082F01AtanP6 := by
  have hBridge1 : q11EdgeS003G008082F01AtanP6 = N3.frac (295462466880020451329084237107403948022583738117483560187426564515638501080996094595949752583147060206160838692648168358641) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_8bee824df70f16dc
  have hBridge2 : q11EdgeS003G008082F01AtanP5 = N3.frac (1144858816418607282227897645862462080059140991537883314533318945960263749000480649215469562907685643049) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_81b525d9eecc731c
  have hBridge3 : q11EdgeS003G008082F01AtanDown = N3.frac (16064795197) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16064795197 : Int) * (16064795197 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (258077644721554268809 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G008082F01AtanDown * q11EdgeS003G008082F01AtanDown) = N3.frac (258077644721554268809) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G008082F01AtanDown ^ 2) = (q11EdgeS003G008082F01AtanDown * q11EdgeS003G008082F01AtanDown) := pow_two q11EdgeS003G008082F01AtanDown
  have hBridge10 : (q11EdgeS003G008082F01AtanDown ^ 2) = N3.frac (258077644721554268809) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1144858816418607282227897645862462080059140991537883314533318945960263749000480649215469562907685643049 : Int) * (258077644721554268809 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (295462466880020451329084237107403948022583738117483560187426564515638501080996094595949752583147060206160838692648168358641 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G008082F01AtanP5 * (q11EdgeS003G008082F01AtanDown ^ 2)) = N3.frac (295462466880020451329084237107403948022583738117483560187426564515638501080996094595949752583147060206160838692648168358641) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (295462466880020451329084237107403948022583738117483560187426564515638501080996094595949752583147060206160838692648168358641 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (295462466880020451329084237107403948022583738117483560187426564515638501080996094595949752583147060206160838692648168358641 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G008082F01AtanP5 * (q11EdgeS003G008082F01AtanDown ^ 2)) = q11EdgeS003G008082F01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G008082F01AtanDown ^ 2) 5 q11EdgeS003G008082F01AtanP5 q11EdgeS003G008082F01AtanP6 q11EdgeS003G008082F01AtanP5_exact hBridge19
def q11EdgeS003G008082F01AtanSeries : QI := ⟨((12226816363716010032015992572889585456780190939804450420314860494542417521010923528822596584707778477084888087055813265350952184880333009740281948287713 : Rat) / (4095 * 2 ^ 494)), ((12226816363906502915202117088356948957495651943770086667309549505016093710433522328706570751640288745341833041497896552113079305455167941143394733116703 : Rat) / (4095 * 2 ^ 494))⟩
def q11EdgeS003G008082F01AtanShifted : QI := ⟨((12226816363716010032015992572889585456780190939804450420314860494542417521010923528822596584707778477084888087055813265350952184880333009740281948287713 : Rat) / (4095 * 2 ^ 494)), ((12226816363906502915202117088356948957495651943770086667309549505016093710433522328706570751640288745341833041497896552113079305455167941143394733116703 : Rat) / (4095 * 2 ^ 494))⟩
def q11EdgeS003G008082F01AtanPositive : QI := ⟨((6041907480207757279207148222718745266936513217224455003442869956254819348988257126555568350115800723112337096137458946797378613828444554684001961287368171037187608733 : Rat) / (78105926513671875 * 2 ^ 494)), ((6041907480211390642630178194344128396305029889864404865341678388644033098065492799611915328710183238268510632981911035263796564391369067327730498118756752856354418531 : Rat) / (78105926513671875 * 2 ^ 494))⟩
def q11EdgeS003G008082F01AtanValue : QI := ⟨((831461328831 : Rat) / 549755813888), ((12991583263 : Rat) / 8589934592)⟩
private theorem root158SharedFracBridge_afd6e4a5a557b4f6 : q11EdgeS003G008082F01AtanSeries.lo = N3.frac (12226816363716010032015992572889585456780190939804450420314860494542417521010923528822596584707778477084888087055813265350952184880333009740281948287713) (((4095 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G008082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_571dc7fa006e30ad : q11EdgeS003G008082F01AtanSeries.hi = N3.frac (12226816363906502915202117088356948957495651943770086667309549505016093710433522328706570751640288745341833041497896552113079305455167941143394733116703) (((4095 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G008082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G008082F01AtanSeries_exact : atser q11EdgeS003G008082F01AtanRatio = q11EdgeS003G008082F01AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G008082F01AtanRatio q11EdgeS003G008082F01AtanDown q11EdgeS003G008082F01AtanUp q11EdgeS003G008082F01AtanH0 q11EdgeS003G008082F01AtanP6 q11EdgeS003G008082F01AtanSeries
    q11EdgeS003G008082F01AtanDown_exact q11EdgeS003G008082F01AtanUp_exact q11EdgeS003G008082F01AtanH0_exact q11EdgeS003G008082F01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G008082F01AtanDown = N3.frac (16064795197) (274877906944) := rfl
  have hBridge5 : q11EdgeS003G008082F01AtanUp = N3.frac (64259180789) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G008082F01AtanH0 = N3.frac (774845604003672404303839313641561744860729481229851170003736654767066518743401826916624897985297222756531429142518983) (((315 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_6d2c390d2acec049
  have hBridge7 : q11EdgeS003G008082F01AtanP6 = N3.frac (295462466880020451329084237107403948022583738117483560187426564515638501080996094595949752583147060206160838692648168358641) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_8bee824df70f16dc
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (16064795197 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16064795197 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G008082F01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((315 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt14 : (((315 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt15 : (16064795197 : Int) * (774845604003672404303839313641561744860729481229851170003736654767066518743401826916624897985297222756531429142518983 : Int) * (((315 * 2 ^ 418 : Nat) : Int) : Int) = (12447735937614760411021759934448737698417586403977614728900859083554817364088512144491220980604817800756565203268284786579724651 : Int) * 274877906944 * ((315 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G008082F01AtanDown * q11EdgeS003G008082F01AtanH0) = N3.frac (12447735937614760411021759934448737698417586403977614728900859083554817364088512144491220980604817800756565203268284786579724651) (((315 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (16064795197 : Int) * (295462466880020451329084237107403948022583738117483560187426564515638501080996094595949752583147060206160838692648168358641 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (4746544018827924121773244718691432117332040883640055719425430693421040023554265368440771240951079235944602471239146054258743310247277 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G008082F01AtanDown * q11EdgeS003G008082F01AtanP6) = N3.frac (4746544018827924121773244718691432117332040883640055719425430693421040023554265368440771240951079235944602471239146054258743310247277) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (4746544018827924121773244718691432117332040883640055719425430693421040023554265368440771240951079235944602471239146054258743310247277 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (4746544018827924121773244718691432117332040883640055719425430693421040023554265368440771240951079235944602471239146054258743310247277 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G008082F01AtanDown * q11EdgeS003G008082F01AtanP6) / (13 : Rat)) = N3.frac (4746544018827924121773244718691432117332040883640055719425430693421040023554265368440771240951079235944602471239146054258743310247277) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((315 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt32 : ((12447735937614760411021759934448737698417586403977614728900859083554817364088512144491220980604817800756565203268284786579724651 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (4746544018827924121773244718691432117332040883640055719425430693421040023554265368440771240951079235944602471239146054258743310247277 : Int) * ((315 * 2 ^ 418 : Nat) : Int)) * (((4095 * 2 ^ 494 : Nat) : Int) : Int) = (12226816363716010032015992572889585456780190939804450420314860494542417521010923528822596584707778477084888087055813265350952184880333009740281948287713 : Int) * ((315 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G008082F01AtanDown * q11EdgeS003G008082F01AtanH0) - ((q11EdgeS003G008082F01AtanDown * q11EdgeS003G008082F01AtanP6) / (13 : Rat))) = N3.frac (12226816363716010032015992572889585456780190939804450420314860494542417521010923528822596584707778477084888087055813265350952184880333009740281948287713) (((4095 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((315 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt37 : ((12447735937614760411021759934448737698417586403977614728900859083554817364088512144491220980604817800756565203268284786579724651 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (4746544018827924121773244718691432117332040883640055719425430693421040023554265368440771240951079235944602471239146054258743310247277 : Int) * ((315 * 2 ^ 418 : Nat) : Int)) * (((4095 * 2 ^ 494 : Nat) : Int) : Int) = (12226816363716013022338724434481782173924363715406684339500617187777520759032260384077811423894960594770769886235731910450509065542347192748567404072223 : Int) * ((315 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G008082F01AtanDown * q11EdgeS003G008082F01AtanH0) + ((q11EdgeS003G008082F01AtanDown * q11EdgeS003G008082F01AtanP6) / (13 : Rat))) = N3.frac (12226816363716013022338724434481782173924363715406684339500617187777520759032260384077811423894960594770769886235731910450509065542347192748567404072223) (((4095 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((64259180789 : Int) * 274877906944 - (16064795197 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS003G008082F01AtanUp - q11EdgeS003G008082F01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt47 : ((12226816363716013022338724434481782173924363715406684339500617187777520759032260384077811423894960594770769886235731910450509065542347192748567404072223 : Int) * 1099511627776 + (1 : Int) * ((4095 * 2 ^ 494 : Nat) : Int)) * (((4095 * 2 ^ 494 : Nat) : Int) : Int) = (12226816363906502915202117088356948957495651943770086667309549505016093710433522328706570751640288745341833041497896552113079305455167941143394733116703 : Int) * ((4095 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G008082F01AtanDown * q11EdgeS003G008082F01AtanH0) + ((q11EdgeS003G008082F01AtanDown * q11EdgeS003G008082F01AtanP6) / (13 : Rat))) + (q11EdgeS003G008082F01AtanUp - q11EdgeS003G008082F01AtanDown)) = N3.frac (12226816363906502915202117088356948957495651943770086667309549505016093710433522328706570751640288745341833041497896552113079305455167941143394733116703) (((4095 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G008082F01AtanSeries.lo = N3.frac (12226816363716010032015992572889585456780190939804450420314860494542417521010923528822596584707778477084888087055813265350952184880333009740281948287713) (((4095 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_afd6e4a5a557b4f6
  have hBridge52 : q11EdgeS003G008082F01AtanSeries.hi = N3.frac (12226816363906502915202117088356948957495651943770086667309549505016093710433522328706570751640288745341833041497896552113079305455167941143394733116703) (((4095 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_571dc7fa006e30ad
  have hInt53 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt54 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt55 : (12226816363716010032015992572889585456780190939804450420314860494542417521010923528822596584707778477084888087055813265350952184880333009740281948287713 : Int) * ((4095 * 2 ^ 494 : Nat) : Int) = (12226816363716010032015992572889585456780190939804450420314860494542417521010923528822596584707778477084888087055813265350952184880333009740281948287713 : Int) * ((4095 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G008082F01AtanDown * q11EdgeS003G008082F01AtanH0) - ((q11EdgeS003G008082F01AtanDown * q11EdgeS003G008082F01AtanP6) / (13 : Rat))) = q11EdgeS003G008082F01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt58 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt59 : (12226816363906502915202117088356948957495651943770086667309549505016093710433522328706570751640288745341833041497896552113079305455167941143394733116703 : Int) * ((4095 * 2 ^ 494 : Nat) : Int) = (12226816363906502915202117088356948957495651943770086667309549505016093710433522328706570751640288745341833041497896552113079305455167941143394733116703 : Int) * ((4095 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G008082F01AtanDown * q11EdgeS003G008082F01AtanH0) + ((q11EdgeS003G008082F01AtanDown * q11EdgeS003G008082F01AtanP6) / (13 : Rat))) + (q11EdgeS003G008082F01AtanUp - q11EdgeS003G008082F01AtanDown)) = q11EdgeS003G008082F01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_b5c1149362a88ad8 : q11EdgeS003G008082F01AtanShifted.lo = N3.frac (12226816363716010032015992572889585456780190939804450420314860494542417521010923528822596584707778477084888087055813265350952184880333009740281948287713) (((4095 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G008082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9b2523874b969190 : q11EdgeS003G008082F01AtanShifted.hi = N3.frac (12226816363906502915202117088356948957495651943770086667309549505016093710433522328706570751640288745341833041497896552113079305455167941143394733116703) (((4095 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G008082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G008082F01AtanShifted_exact : atanS q11EdgeS003G008082F01AtanReduced = q11EdgeS003G008082F01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G008082F01AtanReduced q11EdgeS003G008082F01AtanRatio q11EdgeS003G008082F01AtanIndex q11EdgeS003G008082F01AtanSeries q11EdgeS003G008082F01AtanShifted
    q11EdgeS003G008082F01AtanIndex_exact q11EdgeS003G008082F01AtanRatio_exact q11EdgeS003G008082F01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G008082F01AtanSeries.lo = N3.frac (12226816363716010032015992572889585456780190939804450420314860494542417521010923528822596584707778477084888087055813265350952184880333009740281948287713) (((4095 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_afd6e4a5a557b4f6
  have hBridge5 : q11EdgeS003G008082F01AtanSeries.hi = N3.frac (12226816363906502915202117088356948957495651943770086667309549505016093710433522328706570751640288745341833041497896552113079305455167941143394733116703) (((4095 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_571dc7fa006e30ad
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt8 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt9 : ((0 : Int) * ((4095 * 2 ^ 494 : Nat) : Int) + (12226816363716010032015992572889585456780190939804450420314860494542417521010923528822596584707778477084888087055813265350952184880333009740281948287713 : Int) * 1) * (((4095 * 2 ^ 494 : Nat) : Int) : Int) = (12226816363716010032015992572889585456780190939804450420314860494542417521010923528822596584707778477084888087055813265350952184880333009740281948287713 : Int) * 1 * ((4095 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS003G008082F01AtanSeries.lo) = N3.frac (12226816363716010032015992572889585456780190939804450420314860494542417521010923528822596584707778477084888087055813265350952184880333009740281948287713) (((4095 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt13 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt14 : ((0 : Int) * ((4095 * 2 ^ 494 : Nat) : Int) + (12226816363906502915202117088356948957495651943770086667309549505016093710433522328706570751640288745341833041497896552113079305455167941143394733116703 : Int) * 1) * (((4095 * 2 ^ 494 : Nat) : Int) : Int) = (12226816363906502915202117088356948957495651943770086667309549505016093710433522328706570751640288745341833041497896552113079305455167941143394733116703 : Int) * 1 * ((4095 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS003G008082F01AtanSeries.hi) = N3.frac (12226816363906502915202117088356948957495651943770086667309549505016093710433522328706570751640288745341833041497896552113079305455167941143394733116703) (((4095 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS003G008082F01AtanShifted.lo = N3.frac (12226816363716010032015992572889585456780190939804450420314860494542417521010923528822596584707778477084888087055813265350952184880333009740281948287713) (((4095 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b5c1149362a88ad8
  have hBridge17 : q11EdgeS003G008082F01AtanShifted.hi = N3.frac (12226816363906502915202117088356948957495651943770086667309549505016093710433522328706570751640288745341833041497896552113079305455167941143394733116703) (((4095 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_9b2523874b969190
  have hInt18 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt19 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt20 : (12226816363716010032015992572889585456780190939804450420314860494542417521010923528822596584707778477084888087055813265350952184880333009740281948287713 : Int) * ((4095 * 2 ^ 494 : Nat) : Int) = (12226816363716010032015992572889585456780190939804450420314860494542417521010923528822596584707778477084888087055813265350952184880333009740281948287713 : Int) * ((4095 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS003G008082F01AtanSeries.lo) = q11EdgeS003G008082F01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt23 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt24 : (12226816363906502915202117088356948957495651943770086667309549505016093710433522328706570751640288745341833041497896552113079305455167941143394733116703 : Int) * ((4095 * 2 ^ 494 : Nat) : Int) = (12226816363906502915202117088356948957495651943770086667309549505016093710433522328706570751640288745341833041497896552113079305455167941143394733116703 : Int) * ((4095 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS003G008082F01AtanSeries.hi) = q11EdgeS003G008082F01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS003G008082F01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_b1d71350b73c4158 : q11EdgeS003G008082F01AtanPositive.lo = N3.frac (6041907480207757279207148222718745266936513217224455003442869956254819348988257126555568350115800723112337096137458946797378613828444554684001961287368171037187608733) (((78105926513671875 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G008082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1126eb56cc17fd7b : q11EdgeS003G008082F01AtanPositive.hi = N3.frac (6041907480211390642630178194344128396305029889864404865341678388644033098065492799611915328710183238268510632981911035263796564391369067327730498118756752856354418531) (((78105926513671875 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G008082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G008082F01AtanPositive_exact : atanP q11EdgeS003G008082F01AtanMagnitude = q11EdgeS003G008082F01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G008082F01AtanMagnitude q11EdgeS003G008082F01AtanReduced q11EdgeS003G008082F01AtanShifted q11EdgeS003G008082F01AtanPositive
    q11EdgeS003G008082F01AtanReduced_exact q11EdgeS003G008082F01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G008082F01AtanMagnitude = N3.frac (78398178711880189) (4581854900000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (4581854900000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4581854899999999 rfl
  have hInt7 : (1 : Int) * 4581854900000000 < (78398178711880189 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 73816323811880188 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G008082F01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G008082F01AtanShifted.lo = N3.frac (12226816363716010032015992572889585456780190939804450420314860494542417521010923528822596584707778477084888087055813265350952184880333009740281948287713) (((4095 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b5c1149362a88ad8
  have hBridge24 : q11EdgeS003G008082F01AtanShifted.hi = N3.frac (12226816363906502915202117088356948957495651943770086667309549505016093710433522328706570751640288745341833041497896552113079305455167941143394733116703) (((4095 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_9b2523874b969190
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt32 : (((78105926513671875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt33 : ((157079632679489661923 : Int) * ((4095 * 2 ^ 494 : Nat) : Int) - (12226816363906502915202117088356948957495651943770086667309549505016093710433522328706570751640288745341833041497896552113079305455167941143394733116703 : Int) * 100000000000000000000) * (((78105926513671875 * 2 ^ 494 : Nat) : Int) : Int) = (6041907480207757279207148222718745266936513217224455003442869956254819348988257126555568350115800723112337096137458946797378613828444554684001961287368171037187608733 : Int) * 100000000000000000000 * ((4095 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G008082F01AtanShifted.hi) = N3.frac (6041907480207757279207148222718745266936513217224455003442869956254819348988257126555568350115800723112337096137458946797378613828444554684001961287368171037187608733) (((78105926513671875 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt42 : (((78105926513671875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt43 : ((314159265358979323847 : Int) * ((4095 * 2 ^ 494 : Nat) : Int) - (12226816363716010032015992572889585456780190939804450420314860494542417521010923528822596584707778477084888087055813265350952184880333009740281948287713 : Int) * 200000000000000000000) * (((78105926513671875 * 2 ^ 494 : Nat) : Int) : Int) = (6041907480211390642630178194344128396305029889864404865341678388644033098065492799611915328710183238268510632981911035263796564391369067327730498118756752856354418531 : Int) * 200000000000000000000 * ((4095 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G008082F01AtanShifted.lo) = N3.frac (6041907480211390642630178194344128396305029889864404865341678388644033098065492799611915328710183238268510632981911035263796564391369067327730498118756752856354418531) (((78105926513671875 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G008082F01AtanPositive.lo = N3.frac (6041907480207757279207148222718745266936513217224455003442869956254819348988257126555568350115800723112337096137458946797378613828444554684001961287368171037187608733) (((78105926513671875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b1d71350b73c4158
  have hBridge46 : q11EdgeS003G008082F01AtanPositive.hi = N3.frac (6041907480211390642630178194344128396305029889864404865341678388644033098065492799611915328710183238268510632981911035263796564391369067327730498118756752856354418531) (((78105926513671875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_1126eb56cc17fd7b
  have hInt47 : (((78105926513671875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt48 : (((78105926513671875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt49 : (6041907480207757279207148222718745266936513217224455003442869956254819348988257126555568350115800723112337096137458946797378613828444554684001961287368171037187608733 : Int) * ((78105926513671875 * 2 ^ 494 : Nat) : Int) = (6041907480207757279207148222718745266936513217224455003442869956254819348988257126555568350115800723112337096137458946797378613828444554684001961287368171037187608733 : Int) * ((78105926513671875 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G008082F01AtanShifted.hi) = q11EdgeS003G008082F01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((78105926513671875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt52 : (((78105926513671875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt53 : (6041907480211390642630178194344128396305029889864404865341678388644033098065492799611915328710183238268510632981911035263796564391369067327730498118756752856354418531 : Int) * ((78105926513671875 * 2 ^ 494 : Nat) : Int) = (6041907480211390642630178194344128396305029889864404865341678388644033098065492799611915328710183238268510632981911035263796564391369067327730498118756752856354418531 : Int) * ((78105926513671875 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G008082F01AtanShifted.lo) = q11EdgeS003G008082F01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G008082F01AtanValue_exact : atanI q11EdgeS003G008082F01AtanArgument = q11EdgeS003G008082F01AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G008082F01AtanArgument q11EdgeS003G008082F01AtanMagnitude q11EdgeS003G008082F01AtanPositive q11EdgeS003G008082F01AtanValue
    q11EdgeS003G008082F01AtanMagnitude_exact q11EdgeS003G008082F01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G008082F01AtanArgument = N3.frac (78398178711880189) (4581854900000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (4581854900000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4581854899999999 rfl
  have hInt7 : (0 : Int) * 4581854900000000 ≤ (78398178711880189 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 78398178711880189 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G008082F01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G008082F01AtanPositive.lo = N3.frac (6041907480207757279207148222718745266936513217224455003442869956254819348988257126555568350115800723112337096137458946797378613828444554684001961287368171037187608733) (((78105926513671875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b1d71350b73c4158
  have hBridge10 : q11EdgeS003G008082F01AtanPositive.hi = N3.frac (6041907480211390642630178194344128396305029889864404865341678388644033098065492799611915328710183238268510632981911035263796564391369067327730498118756752856354418531) (((78105926513671875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_1126eb56cc17fd7b
  have hInt11 : 0 < ((78105926513671875 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 78105926513671875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt12 : (1662922657662 : Int) * ((78105926513671875 * 2 ^ 494 : Nat) : Int) ≤ (6041907480207757279207148222718745266936513217224455003442869956254819348988257126555568350115800723112337096137458946797378613828444554684001961287368171037187608733 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3647067875570652427700330909170327179869776185030577866177097059413010357378077690233310370981381457983078017764221485248337367656456092645502288910125907117822967808 rfl
  have hInt13 : (6041907480207757279207148222718745266936513217224455003442869956254819348988257126555568350115800723112337096137458946797378613828444554684001961287368171037187608733 : Int) * 1099511627776 < ((1662922657662 : Int)+1) * ((78105926513671875 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 347794722411843880895806795830615327017883000661002403437980362357582539642841126764393845282680923860513008155203552488181213720633134957390920689874092882177032191 rfl
  have hBridge14 : (rdn q11EdgeS003G008082F01AtanPositive.lo) = N3.frac (1662922657662) 1099511627776 := root129_rdn_cert (1662922657662 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((78105926513671875 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 78105926513671875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt16 : ((1662922657664 : Int)-1) * ((78105926513671875 * 2 ^ 494 : Nat) : Int) < (6041907480211390642630178194344128396305029889864404865341678388644033098065492799611915328710183238268510632981911035263796564391369067327730498118756752856354418531 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 3647130609145619506964290255795942373928712822724259287621269670353430288916170275804553843674675427518113296398752782898845198196823554385437925682384224189788717055 rfl
  have hInt17 : (6041907480211390642630178194344128396305029889864404865341678388644033098065492799611915328710183238268510632981911035263796564391369067327730498118756752856354418531 : Int) * 1099511627776 ≤ (1662922657664 : Int) * ((78105926513671875 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 347731988836876801631847449205000132958946362967320981993807751417162608104748541193150372589386954325477729520672254837673383180265673217455283917615775810211282944 rfl
  have hBridge18 : (rup q11EdgeS003G008082F01AtanPositive.hi) = N3.frac (1662922657664) 1099511627776 := root129_rup_cert (1662922657664 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G008082F01AtanValue.lo = N3.frac (831461328831) (549755813888) := rfl
  have hBridge20 : q11EdgeS003G008082F01AtanValue.hi = N3.frac (12991583263) (8589934592) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1662922657662 : Int) * 549755813888 = (831461328831 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G008082F01AtanPositive.lo) = q11EdgeS003G008082F01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1662922657664 : Int) * 8589934592 = (12991583263 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G008082F01AtanPositive.hi) = q11EdgeS003G008082F01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G008082F01 : EV := ⟨⟨((1904084582663 : Rat) / 1099511627776), ((476021145667 : Rat) / 274877906944)⟩, ⟨((2985866707107 : Rat) / 2199023255552), ((2985866707109 : Rat) / 2199023255552)⟩, ⟨((831461328831 : Rat) / 549755813888), ((12991583263 : Rat) / 8589934592)⟩⟩
theorem q11EdgeS003G008082F01AtU_exact : edge q11EdgeS003G008082F01U q11EdgeS003G008082Y = q11EdgeS003G008082F01 := by
  refine q11Edge082_exact q11EdgeS003G008082F01U q11EdgeS003G008082Y q11EdgeS003G008082F01LogArgument q11EdgeS003G008082F01AtanArgument q11EdgeS003G008082F01LogValue q11EdgeS003G008082F01AtanValue q11EdgeS003G008082F01
    q11EdgeS003G008082F01LogArgument_exact q11EdgeS003G008082F01AtanArgument_exact q11EdgeS003G008082F01LogValue_exact q11EdgeS003G008082F01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G008082F01U = N3.frac (78398178711880189) (20200162032805000) := rfl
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
  have hInt18 : (0 : Int) * 20200162032805000 ≤ (78398178711880189 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 78398178711880189 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G008082F01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (4040032406561 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4040032406560 rfl
  have hInt22 : (0 : Int) * 4040032406561 ≤ (916370980000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 916370980000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G008082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G008082F01LogValue.lo = N3.frac (2985866707107) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G008082F01LogValue.hi = N3.frac (2985866707109) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (2985866707107 : Int) * (2199023255552 : Int) = (2985866707107 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G008082F01LogValue.lo) = N3.frac (2985866707107) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2985866707109 : Int) * (2199023255552 : Int) = (2985866707109 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G008082F01LogValue.hi) = N3.frac (2985866707109) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G008082F01AtanValue.lo = N3.frac (831461328831) (549755813888) := rfl
  have hBridge37 : q11EdgeS003G008082F01AtanValue.hi = N3.frac (12991583263) (8589934592) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((2985866707107 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (786843451555 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G008082F01LogValue.lo) - (1 : Rat)) = N3.frac (786843451555) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (20200162032805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (8884125215211351464476672000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (78398178711880189 : Int) * (786843451555 : Int) * (8884125215211351464476672000 : Int) = (12337418706656306359277148779 : Int) * 20200162032805000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G008082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G008082F01LogValue.lo) - (1 : Rat))) = N3.frac (12337418706656306359277148779) (8884125215211351464476672000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (4040032406561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (69407228243838683316224 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (916370980000 : Int) * (831461328831 : Int) * (69407228243838683316224 : Int) = (23810219772905178886875 : Int) * 4040032406561 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS003G008082Y * q11EdgeS003G008082F01AtanValue.lo) = N3.frac (23810219772905178886875) (69407228243838683316224) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (8884125215211351464476672000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (69407228243838683316224 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (8884125215211351464476672000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((12337418706656306359277148779 : Int) * 69407228243838683316224 + (23810219772905178886875 : Int) * 8884125215211351464476672000) * (8884125215211351464476672000 : Int) = (15385126837588169256797148779 : Int) * 8884125215211351464476672000 * 69407228243838683316224 := rfl
  have hBridge57 : ((q11EdgeS003G008082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G008082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G008082Y * q11EdgeS003G008082F01AtanValue.lo)) = N3.frac (15385126837588169256797148779) (8884125215211351464476672000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2985866707109 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (786843451557 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G008082F01LogValue.hi) - (1 : Rat)) = N3.frac (786843451557) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (20200162032805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (44420626076056757322383360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (78398178711880189 : Int) * (786843451557 : Int) * (44420626076056757322383360000 : Int) = (61687093533438328153809504273 : Int) * 20200162032805000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G008082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G008082F01LogValue.hi) - (1 : Rat))) = N3.frac (61687093533438328153809504273) (44420626076056757322383360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (4040032406561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1084487941309979426816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (916370980000 : Int) * (12991583263 : Int) * (1084487941309979426816 : Int) = (372034683952090866875 : Int) * 4040032406561 * 8589934592 := rfl
  have hBridge72 : (q11EdgeS003G008082Y * q11EdgeS003G008082F01AtanValue.hi) = N3.frac (372034683952090866875) (1084487941309979426816) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (44420626076056757322383360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1084487941309979426816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (44420626076056757322383360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((61687093533438328153809504273 : Int) * 1084487941309979426816 + (372034683952090866875 : Int) * 44420626076056757322383360000) * (44420626076056757322383360000 : Int) = (76925634188115970061009504273 : Int) * 44420626076056757322383360000 * 1084487941309979426816 := rfl
  have hBridge77 : ((q11EdgeS003G008082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G008082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G008082Y * q11EdgeS003G008082F01AtanValue.hi)) = N3.frac (76925634188115970061009504273) (44420626076056757322383360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (8884125215211351464476672000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (1904084582663 : Int) * 8884125215211351464476672000 ≤ (15385126837588169256797148779 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5249948882555331414803349504 rfl
  have hInt80 : (15385126837588169256797148779 : Int) * 1099511627776 < ((1904084582663 : Int)+1) * 8884125215211351464476672000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3634176332656020049673322495 rfl
  have hBridge81 : (rdn ((q11EdgeS003G008082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G008082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G008082Y * q11EdgeS003G008082F01AtanValue.lo))) = N3.frac (1904084582663) 1099511627776 := root129_rdn_cert (1904084582663 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (44420626076056757322383360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((1904084582668 : Int)-1) * 44420626076056757322383360000 < (76925634188115970061009504273 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 41117869246225669627836366847 rfl
  have hInt84 : (76925634188115970061009504273 : Int) * 1099511627776 ≤ (1904084582668 : Int) * 44420626076056757322383360000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3302756829831087694546993152 rfl
  have hBridge85 : (rup ((q11EdgeS003G008082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G008082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G008082Y * q11EdgeS003G008082F01AtanValue.hi))) = N3.frac (1904084582668) 1099511627776 := root129_rup_cert (1904084582668 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G008082F01.g.lo = N3.frac (1904084582663) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1904084582663 : Int) * 1099511627776 = (1904084582663 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G008082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G008082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G008082Y * q11EdgeS003G008082F01AtanValue.lo))) = q11EdgeS003G008082F01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G008082F01.g.hi = N3.frac (476021145667) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1904084582668 : Int) * 274877906944 = (476021145667 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G008082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G008082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G008082Y * q11EdgeS003G008082F01AtanValue.hi))) = q11EdgeS003G008082F01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G008082F01.l.lo = N3.frac (2985866707107) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2985866707107 : Int) * 2199023255552 = (2985866707107 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G008082F01LogValue.lo) = q11EdgeS003G008082F01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G008082F01.l.hi = N3.frac (2985866707109) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2985866707109 : Int) * 2199023255552 = (2985866707109 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G008082F01LogValue.hi) = q11EdgeS003G008082F01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G008082F01.a.lo = N3.frac (831461328831) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (831461328831 : Int) * 549755813888 = (831461328831 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS003G008082F01AtanValue.lo = q11EdgeS003G008082F01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G008082F01.a.hi = N3.frac (12991583263) (8589934592) := rfl
  have hInt112 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (12991583263 : Int) * 8589934592 = (12991583263 : Int) * 8589934592 := rfl
  have hBridge115 : q11EdgeS003G008082F01AtanValue.hi = q11EdgeS003G008082F01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G008082F01_exact : edge (q11EdgeS003G008082X + frequencyEdge 1) q11EdgeS003G008082Y = q11EdgeS003G008082F01 := by
  rw [q11EdgeS003G008082F01U_exact]
  exact q11EdgeS003G008082F01AtU_exact

end Li2Lean.P0.Q11Data
end
