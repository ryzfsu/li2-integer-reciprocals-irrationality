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
def q11EdgeS003G008082F00U : Rat := ((58198016679075189 : Rat) / 20200162032805000)
def q11EdgeS003G008082F00LogArgument : Rat := ((3408002539702567900393160315385721 : Rat) / 408046546151576629896168025000000)
def q11EdgeS003G008082F00AtanArgument : Rat := ((8314002382725027 : Rat) / 654550700000000)
theorem q11EdgeS003G008082F00U_exact : q11EdgeS003G008082X + frequencyEdge 0 = q11EdgeS003G008082F00U := by
  have hBridge1 : q11EdgeS003G008082X = N3.frac (48097935662672689) (20200162032805000) := rfl
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (20200162032805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (20200162032805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((48097935662672689 : Int) * 2 + (1 : Int) * 20200162032805000) * (20200162032805000 : Int) = (58198016679075189 : Int) * 20200162032805000 * 2 := rfl
  have hBridge7 : (q11EdgeS003G008082X + frequencyEdge 0) = N3.frac (58198016679075189) (20200162032805000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G008082F00U = N3.frac (58198016679075189) (20200162032805000) := rfl
  have hInt9 : (20200162032805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (20200162032805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (58198016679075189 : Int) * 20200162032805000 = (58198016679075189 : Int) * 20200162032805000 := rfl
  have hBridge12 : (q11EdgeS003G008082X + frequencyEdge 0) = q11EdgeS003G008082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G008082F00LogArgument_exact : q11EdgeS003G008082F00U ^ 2 + q11EdgeS003G008082Y ^ 2 = q11EdgeS003G008082F00LogArgument := by
  have hBridge1 : q11EdgeS003G008082F00U = N3.frac (58198016679075189) (20200162032805000) := rfl
  have hInt2 : (20200162032805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (20200162032805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (408046546151576629896168025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (58198016679075189 : Int) * (58198016679075189 : Int) * (408046546151576629896168025000000 : Int) = (3387009145377913890393160315385721 : Int) * 20200162032805000 * 20200162032805000 := rfl
  have hBridge6 : (q11EdgeS003G008082F00U * q11EdgeS003G008082F00U) = N3.frac (3387009145377913890393160315385721) (408046546151576629896168025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082F00U ^ 2) = (q11EdgeS003G008082F00U * q11EdgeS003G008082F00U) := pow_two q11EdgeS003G008082F00U
  have hBridge8 : (q11EdgeS003G008082F00U ^ 2) = N3.frac (3387009145377913890393160315385721) (408046546151576629896168025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((3387009145377913890393160315385721 : Int) * 16321861846063065195846721 + (839735772986160400000000 : Int) * 408046546151576629896168025000000) * (408046546151576629896168025000000 : Int) = (3408002539702567900393160315385721 : Int) * 408046546151576629896168025000000 * 16321861846063065195846721 := rfl
  have hBridge21 : ((q11EdgeS003G008082F00U ^ 2) + (q11EdgeS003G008082Y ^ 2)) = N3.frac (3408002539702567900393160315385721) (408046546151576629896168025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G008082F00LogArgument = N3.frac (3408002539702567900393160315385721) (408046546151576629896168025000000) := rfl
  have hInt23 : (408046546151576629896168025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (408046546151576629896168025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3408002539702567900393160315385721 : Int) * 408046546151576629896168025000000 = (3408002539702567900393160315385721 : Int) * 408046546151576629896168025000000 := rfl
  have hBridge26 : ((q11EdgeS003G008082F00U ^ 2) + (q11EdgeS003G008082Y ^ 2)) = q11EdgeS003G008082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G008082F00AtanArgument_exact : q11EdgeS003G008082F00U / q11EdgeS003G008082Y = q11EdgeS003G008082F00AtanArgument := by
  have hBridge1 : q11EdgeS003G008082F00U = N3.frac (58198016679075189) (20200162032805000) := rfl
  have hBridge2 : q11EdgeS003G008082Y = N3.frac (916370980000) (4040032406561) := rfl
  have hInt3 : (20200162032805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4040032406561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (654550700000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (916370980000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (58198016679075189 : Int) * 4040032406561 * (654550700000000 : Int) = (8314002382725027 : Int) * 20200162032805000 * (916370980000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G008082F00U / q11EdgeS003G008082Y) = N3.frac (8314002382725027) (654550700000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G008082F00AtanArgument = N3.frac (8314002382725027) (654550700000000) := rfl
  have hInt10 : (654550700000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (654550700000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (8314002382725027 : Int) * 654550700000000 = (8314002382725027 : Int) * 654550700000000 := rfl
  have hBridge13 : (q11EdgeS003G008082F00U / q11EdgeS003G008082Y) = q11EdgeS003G008082F00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G008082F00LogK : Int := 3
def q11EdgeS003G008082F00LogDown : Rat := ((1147889393757 : Rat) / 1099511627776)
def q11EdgeS003G008082F00LogUp : Rat := ((573944696879 : Rat) / 549755813888)
def q11EdgeS003G008082F00LogY : Rat := ((48377765981 : Rat) / 2247401021533)
theorem q11EdgeS003G008082F00LogK_exact : logRed q11EdgeS003G008082F00LogArgument = q11EdgeS003G008082F00LogK := by
  have hBridge1 : q11EdgeS003G008082F00LogArgument = N3.frac (3408002539702567900393160315385721) (408046546151576629896168025000000) := rfl
  have hInt2 : (408046546151576629896168025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-86859669446466897418578641355319 : Int) * 3408002539702567900393160315385721 + (725451487981283475617150180552948 : Int) * 408046546151576629896168025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G008082F00LogArgument.num = (3408002539702567900393160315385721 : Int) ∧ q11EdgeS003G008082F00LogArgument.den = (408046546151576629896168025000000 : Nat) := N3.canonical hInt2 (-86859669446466897418578641355319) (725451487981283475617150180552948) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 111 ≤ 3408002539702567900393160315385721 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (3408002539702567900393160315385721 : Nat) < 2 ^ (111 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 3408002539702567900393160315385721 = 111 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 108 ≤ 408046546151576629896168025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (408046546151576629896168025000000 : Nat) < 2 ^ (108 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 408046546151576629896168025000000 = 108 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt13 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (408046546151576629896168025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3264372369212613039169344200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3408002539702567900393160315385721 : Int) * 1 * (3264372369212613039169344200000000 : Int) = (3408002539702567900393160315385721 : Int) * 408046546151576629896168025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS003G008082F00LogArgument / pow2z (3 : Int)) = N3.frac (3408002539702567900393160315385721) (3264372369212613039169344200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (3264372369212613039169344200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3264372369212613039169344199999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (3408002539702567900393160315385721 : Int) * 3 ≤ (4 : Int) * 3264372369212613039169344200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2833481857742748455497895853842837 rfl
  have hBridge42 : (q11EdgeS003G008082F00LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (3264372369212613039169344200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3264372369212613039169344199999999 rfl
  have hInt45 : (2 : Int) * 3264372369212613039169344200000000 ≤ (3408002539702567900393160315385721 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3695262880682477622840792546157163 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G008082F00LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (111 : Int) - 108 = 3 := rfl
  have he : (Nat.log2 q11EdgeS003G008082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G008082F00LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 3408002539702567900393160315385721 : Int) - (Nat.log2 408046546151576629896168025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G008082F00LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS003G008082F00LogDown_exact : rdn (q11EdgeS003G008082F00LogArgument / pow2z q11EdgeS003G008082F00LogK) = q11EdgeS003G008082F00LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G008082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS003G008082F00LogK]
  have hBridge8 : pow2z q11EdgeS003G008082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G008082F00LogArgument = N3.frac (3408002539702567900393160315385721) (408046546151576629896168025000000) := rfl
  have hInt10 : (408046546151576629896168025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3264372369212613039169344200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3408002539702567900393160315385721 : Int) * 1 * (3264372369212613039169344200000000 : Int) = (3408002539702567900393160315385721 : Int) * 408046546151576629896168025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS003G008082F00LogArgument / pow2z q11EdgeS003G008082F00LogK) = N3.frac (3408002539702567900393160315385721) (3264372369212613039169344200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3264372369212613039169344200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1147889393757 : Int) * 3264372369212613039169344200000000 ≤ (3408002539702567900393160315385721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 544346078518520149415474617386496 rfl
  have hInt18 : (3408002539702567900393160315385721 : Int) * 1099511627776 < ((1147889393757 : Int)+1) * 3264372369212613039169344200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2720026290694092889753869582613503 rfl
  have hBridge19 : (rdn (q11EdgeS003G008082F00LogArgument / pow2z q11EdgeS003G008082F00LogK)) = N3.frac (1147889393757) 1099511627776 := root129_rdn_cert (1147889393757 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G008082F00LogDown = N3.frac (1147889393757) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1147889393757 : Int) * 1099511627776 = (1147889393757 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G008082F00LogArgument / pow2z q11EdgeS003G008082F00LogK)) = q11EdgeS003G008082F00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G008082F00LogUp_exact : rup (q11EdgeS003G008082F00LogArgument / pow2z q11EdgeS003G008082F00LogK) = q11EdgeS003G008082F00LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G008082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS003G008082F00LogK]
  have hBridge8 : pow2z q11EdgeS003G008082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G008082F00LogArgument = N3.frac (3408002539702567900393160315385721) (408046546151576629896168025000000) := rfl
  have hInt10 : (408046546151576629896168025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3264372369212613039169344200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3408002539702567900393160315385721 : Int) * 1 * (3264372369212613039169344200000000 : Int) = (3408002539702567900393160315385721 : Int) * 408046546151576629896168025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS003G008082F00LogArgument / pow2z q11EdgeS003G008082F00LogK) = N3.frac (3408002539702567900393160315385721) (3264372369212613039169344200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3264372369212613039169344200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1147889393758 : Int)-1) * 3264372369212613039169344200000000 < (3408002539702567900393160315385721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 544346078518520149415474617386495 rfl
  have hInt18 : (3408002539702567900393160315385721 : Int) * 1099511627776 ≤ (1147889393758 : Int) * 3264372369212613039169344200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2720026290694092889753869582613504 rfl
  have hBridge19 : (rup (q11EdgeS003G008082F00LogArgument / pow2z q11EdgeS003G008082F00LogK)) = N3.frac (1147889393758) 1099511627776 := root129_rup_cert (1147889393758 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G008082F00LogUp = N3.frac (573944696879) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1147889393758 : Int) * 549755813888 = (573944696879 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G008082F00LogArgument / pow2z q11EdgeS003G008082F00LogK)) = q11EdgeS003G008082F00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G008082F00LogY_exact : logCoordinate q11EdgeS003G008082F00LogDown = q11EdgeS003G008082F00LogY := by
  have hBridge1 : q11EdgeS003G008082F00LogDown = N3.frac (1147889393757) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1147889393757 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (48377765981 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G008082F00LogDown - (1 : Rat)) = N3.frac (48377765981) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1147889393757 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2247401021533 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G008082F00LogDown + (1 : Rat)) = N3.frac (2247401021533) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2247401021533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2247401021533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (48377765981 : Int) * 1099511627776 * (2247401021533 : Int) = (48377765981 : Int) * 1099511627776 * (2247401021533 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G008082F00LogDown - (1 : Rat)) / (q11EdgeS003G008082F00LogDown + (1 : Rat))) = N3.frac (48377765981) (2247401021533) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G008082F00LogDown = ((q11EdgeS003G008082F00LogDown - (1 : Rat)) / (q11EdgeS003G008082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G008082F00LogDown = N3.frac (48377765981) (2247401021533) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G008082F00LogY = N3.frac (48377765981) (2247401021533) := rfl
  have hInt23 : (2247401021533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2247401021533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (48377765981 : Int) * 2247401021533 = (48377765981 : Int) * 2247401021533 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G008082F00LogDown = q11EdgeS003G008082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G008082F00LogH0 : Rat := ((11391372977703328476068195323424552676159235547215173812926121562341045867916882039425207015223131301700092932705102425686794572 : Rat) / 11389613276375556539520598277072802387611822445810502517411228571162519883619332051848269027852321303878114268489184463658740785)
def q11EdgeS003G008082F00LogH1 : Rat := ((751877940228569383217742077727824299163964048925707794819919795364755708095966058530059304256585609667 : Rat) / 2255006667947630087642861882920419426725324505887721188638958216777389418689288582578595496937389665065)
def q11EdgeS003G008082F00LogH2 : Rat := ((89322413501441321878522752491293668056474576401297316255511204774867765508192 : Rat) / 446464243262389118421161138543904662290272251767572665471996489770234490367585)
def q11EdgeS003G008082F00LogH3 : Rat := ((2526469394665905880600841728101306582828186191586335 : Rat) / 17678911849362831475594881515410620039779880218669253)
def q11EdgeS003G008082F00LogH4 : Rat := ((55579988541635102834402228 : Rat) / 500030323807169621037338811)
def q11EdgeS003G008082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G008082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G008082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G008082F00LogP1 : Rat := ((2340408241312400892361 : Rat) / 5050811351587571929670089)
def q11EdgeS003G008082F00LogP2 : Rat := ((5477510736003005327052471011549949108154321 : Rat) / 25510695309325875145158559185296710014112381267921)
def q11EdgeS003G008082F00LogP3 : Rat := ((12819611268418588310044800149394135673733261607270906982098041881 : Rat) / 128849709455234954811301915885686771223743795603917075172293359241048914969)
def q11EdgeS003G008082F00LogP4 : Rat := ((30003123863028185118390211434177944794436046799440311094845189155336795056615150971041 : Rat) / 650795575165261208554938494349327395880324532723729058770262111624066210299938984871167531583662241)
def q11EdgeS003G008082F00LogP5 : Rat := ((70219558354147922334781630060961893541185830445118594001869724499739150280305215519267855428386944069117801 : Rat) / 3287045678607664224969869632632843401908173866034777061301941867579370817783357013520423961862141790441014218900197536409449)
def q11EdgeS003G008082F00LogP6 : Rat := ((164342433073364846656382011333268451849870668858466991361492963230246873702551521255870815742655093261380194318192238494430018161 : Rat) / 16602247626698464115367667628074532849533695740925422743652958679823535980708562658890085413353203358332986368834697668569526894733361149732192270961)
theorem q11EdgeS003G008082F00LogH6_exact : hsum (q11EdgeS003G008082F00LogY ^ 2) 6 0 = q11EdgeS003G008082F00LogH6 := by
  have hBridge1 : q11EdgeS003G008082F00LogY = N3.frac (48377765981) (2247401021533) := rfl
  have hInt2 : (2247401021533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2247401021533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5050811351587571929670089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (48377765981 : Int) * (48377765981 : Int) * (5050811351587571929670089 : Int) = (2340408241312400892361 : Int) * 2247401021533 * 2247401021533 := rfl
  have hBridge6 : (q11EdgeS003G008082F00LogY * q11EdgeS003G008082F00LogY) = N3.frac (2340408241312400892361) (5050811351587571929670089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082F00LogY ^ 2) = (q11EdgeS003G008082F00LogY * q11EdgeS003G008082F00LogY) := pow_two q11EdgeS003G008082F00LogY
  have hBridge8 : (q11EdgeS003G008082F00LogY ^ 2) = N3.frac (2340408241312400892361) (5050811351587571929670089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G008082F00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G008082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G008082F00LogH5_exact : hsum (q11EdgeS003G008082F00LogY ^ 2) 5 1 = q11EdgeS003G008082F00LogH5 := by
  have hBridge1 : q11EdgeS003G008082F00LogY = N3.frac (48377765981) (2247401021533) := rfl
  have hInt2 : (2247401021533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2247401021533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5050811351587571929670089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (48377765981 : Int) * (48377765981 : Int) * (5050811351587571929670089 : Int) = (2340408241312400892361 : Int) * 2247401021533 * 2247401021533 := rfl
  have hBridge6 : (q11EdgeS003G008082F00LogY * q11EdgeS003G008082F00LogY) = N3.frac (2340408241312400892361) (5050811351587571929670089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082F00LogY ^ 2) = (q11EdgeS003G008082F00LogY * q11EdgeS003G008082F00LogY) := pow_two q11EdgeS003G008082F00LogY
  have hBridge8 : (q11EdgeS003G008082F00LogY ^ 2) = N3.frac (2340408241312400892361) (5050811351587571929670089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G008082F00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G008082F00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5050811351587571929670089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2340408241312400892361 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5050811351587571929670089 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G008082F00LogY ^ 2) * q11EdgeS003G008082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G008082F00LogY ^ 2) * q11EdgeS003G008082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G008082F00LogY ^ 2) * q11EdgeS003G008082F00LogH6)) = q11EdgeS003G008082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G008082F00LogY ^ 2) 5 0 q11EdgeS003G008082F00LogH6 q11EdgeS003G008082F00LogH5 q11EdgeS003G008082F00LogH6_exact hBridge32
theorem q11EdgeS003G008082F00LogH4_exact : hsum (q11EdgeS003G008082F00LogY ^ 2) 4 2 = q11EdgeS003G008082F00LogH4 := by
  have hBridge1 : q11EdgeS003G008082F00LogY = N3.frac (48377765981) (2247401021533) := rfl
  have hInt2 : (2247401021533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2247401021533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5050811351587571929670089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (48377765981 : Int) * (48377765981 : Int) * (5050811351587571929670089 : Int) = (2340408241312400892361 : Int) * 2247401021533 * 2247401021533 := rfl
  have hBridge6 : (q11EdgeS003G008082F00LogY * q11EdgeS003G008082F00LogY) = N3.frac (2340408241312400892361) (5050811351587571929670089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082F00LogY ^ 2) = (q11EdgeS003G008082F00LogY * q11EdgeS003G008082F00LogY) := pow_two q11EdgeS003G008082F00LogY
  have hBridge8 : (q11EdgeS003G008082F00LogY ^ 2) = N3.frac (2340408241312400892361) (5050811351587571929670089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G008082F00LogH4 = N3.frac (55579988541635102834402228) (500030323807169621037338811) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G008082F00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5050811351587571929670089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (55558924867463291226370979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2340408241312400892361 : Int) * (1 : Int) * (55558924867463291226370979 : Int) = (2340408241312400892361 : Int) * 5050811351587571929670089 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G008082F00LogY ^ 2) * q11EdgeS003G008082F00LogH5) = N3.frac (2340408241312400892361) (55558924867463291226370979) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (55558924867463291226370979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (500030323807169621037338811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 55558924867463291226370979 + (2340408241312400892361 : Int) * 9) * (500030323807169621037338811 : Int) = (55579988541635102834402228 : Int) * 9 * 55558924867463291226370979 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G008082F00LogY ^ 2) * q11EdgeS003G008082F00LogH5)) = N3.frac (55579988541635102834402228) (500030323807169621037338811) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (500030323807169621037338811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (500030323807169621037338811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (55579988541635102834402228 : Int) * 500030323807169621037338811 = (55579988541635102834402228 : Int) * 500030323807169621037338811 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G008082F00LogY ^ 2) * q11EdgeS003G008082F00LogH5)) = q11EdgeS003G008082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G008082F00LogY ^ 2) 4 1 q11EdgeS003G008082F00LogH5 q11EdgeS003G008082F00LogH4 q11EdgeS003G008082F00LogH5_exact hBridge32
theorem q11EdgeS003G008082F00LogH3_exact : hsum (q11EdgeS003G008082F00LogY ^ 2) 3 3 = q11EdgeS003G008082F00LogH3 := by
  have hBridge1 : q11EdgeS003G008082F00LogY = N3.frac (48377765981) (2247401021533) := rfl
  have hInt2 : (2247401021533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2247401021533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5050811351587571929670089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (48377765981 : Int) * (48377765981 : Int) * (5050811351587571929670089 : Int) = (2340408241312400892361 : Int) * 2247401021533 * 2247401021533 := rfl
  have hBridge6 : (q11EdgeS003G008082F00LogY * q11EdgeS003G008082F00LogY) = N3.frac (2340408241312400892361) (5050811351587571929670089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082F00LogY ^ 2) = (q11EdgeS003G008082F00LogY * q11EdgeS003G008082F00LogY) := pow_two q11EdgeS003G008082F00LogY
  have hBridge8 : (q11EdgeS003G008082F00LogY ^ 2) = N3.frac (2340408241312400892361) (5050811351587571929670089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G008082F00LogH3 = N3.frac (2526469394665905880600841728101306582828186191586335) (17678911849362831475594881515410620039779880218669253) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G008082F00LogH4 = N3.frac (55579988541635102834402228) (500030323807169621037338811) := rfl
  have hInt19 : (5050811351587571929670089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (500030323807169621037338811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2525558835623261639370697359344374291397125745524179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2340408241312400892361 : Int) * (55579988541635102834402228 : Int) * (2525558835623261639370697359344374291397125745524179 : Int) = (130079863234891604306338393847470204437206580308 : Int) * 5050811351587571929670089 * 500030323807169621037338811 := rfl
  have hBridge23 : ((q11EdgeS003G008082F00LogY ^ 2) * q11EdgeS003G008082F00LogH4) = N3.frac (130079863234891604306338393847470204437206580308) (2525558835623261639370697359344374291397125745524179) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2525558835623261639370697359344374291397125745524179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (17678911849362831475594881515410620039779880218669253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2525558835623261639370697359344374291397125745524179 + (130079863234891604306338393847470204437206580308 : Int) * 7) * (17678911849362831475594881515410620039779880218669253 : Int) = (2526469394665905880600841728101306582828186191586335 : Int) * 7 * 2525558835623261639370697359344374291397125745524179 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G008082F00LogY ^ 2) * q11EdgeS003G008082F00LogH4)) = N3.frac (2526469394665905880600841728101306582828186191586335) (17678911849362831475594881515410620039779880218669253) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (17678911849362831475594881515410620039779880218669253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (17678911849362831475594881515410620039779880218669253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2526469394665905880600841728101306582828186191586335 : Int) * 17678911849362831475594881515410620039779880218669253 = (2526469394665905880600841728101306582828186191586335 : Int) * 17678911849362831475594881515410620039779880218669253 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G008082F00LogY ^ 2) * q11EdgeS003G008082F00LogH4)) = q11EdgeS003G008082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G008082F00LogY ^ 2) 3 2 q11EdgeS003G008082F00LogH4 q11EdgeS003G008082F00LogH3 q11EdgeS003G008082F00LogH4_exact hBridge32
theorem q11EdgeS003G008082F00LogH2_exact : hsum (q11EdgeS003G008082F00LogY ^ 2) 2 4 = q11EdgeS003G008082F00LogH2 := by
  have hBridge1 : q11EdgeS003G008082F00LogY = N3.frac (48377765981) (2247401021533) := rfl
  have hInt2 : (2247401021533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2247401021533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5050811351587571929670089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (48377765981 : Int) * (48377765981 : Int) * (5050811351587571929670089 : Int) = (2340408241312400892361 : Int) * 2247401021533 * 2247401021533 := rfl
  have hBridge6 : (q11EdgeS003G008082F00LogY * q11EdgeS003G008082F00LogY) = N3.frac (2340408241312400892361) (5050811351587571929670089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082F00LogY ^ 2) = (q11EdgeS003G008082F00LogY * q11EdgeS003G008082F00LogY) := pow_two q11EdgeS003G008082F00LogY
  have hBridge8 : (q11EdgeS003G008082F00LogY ^ 2) = N3.frac (2340408241312400892361) (5050811351587571929670089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G008082F00LogH2 = N3.frac (89322413501441321878522752491293668056474576401297316255511204774867765508192) (446464243262389118421161138543904662290272251767572665471996489770234490367585) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G008082F00LogH3 = N3.frac (2526469394665905880600841728101306582828186191586335) (17678911849362831475594881515410620039779880218669253) := rfl
  have hInt19 : (5050811351587571929670089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (17678911849362831475594881515410620039779880218669253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (89292848652477823684232227708780932458054450353514533094399297954046898073517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2340408241312400892361 : Int) * (2526469394665905880600841728101306582828186191586335 : Int) * (89292848652477823684232227708780932458054450353514533094399297954046898073517 : Int) = (5912969792699638858104956502547119684025209556556632222381364164173486935 : Int) * 5050811351587571929670089 * 17678911849362831475594881515410620039779880218669253 := rfl
  have hBridge23 : ((q11EdgeS003G008082F00LogY ^ 2) * q11EdgeS003G008082F00LogH3) = N3.frac (5912969792699638858104956502547119684025209556556632222381364164173486935) (89292848652477823684232227708780932458054450353514533094399297954046898073517) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (89292848652477823684232227708780932458054450353514533094399297954046898073517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (446464243262389118421161138543904662290272251767572665471996489770234490367585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 89292848652477823684232227708780932458054450353514533094399297954046898073517 + (5912969792699638858104956502547119684025209556556632222381364164173486935 : Int) * 5) * (446464243262389118421161138543904662290272251767572665471996489770234490367585 : Int) = (89322413501441321878522752491293668056474576401297316255511204774867765508192 : Int) * 5 * 89292848652477823684232227708780932458054450353514533094399297954046898073517 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G008082F00LogY ^ 2) * q11EdgeS003G008082F00LogH3)) = N3.frac (89322413501441321878522752491293668056474576401297316255511204774867765508192) (446464243262389118421161138543904662290272251767572665471996489770234490367585) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (446464243262389118421161138543904662290272251767572665471996489770234490367585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (446464243262389118421161138543904662290272251767572665471996489770234490367585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (89322413501441321878522752491293668056474576401297316255511204774867765508192 : Int) * 446464243262389118421161138543904662290272251767572665471996489770234490367585 = (89322413501441321878522752491293668056474576401297316255511204774867765508192 : Int) * 446464243262389118421161138543904662290272251767572665471996489770234490367585 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G008082F00LogY ^ 2) * q11EdgeS003G008082F00LogH3)) = q11EdgeS003G008082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G008082F00LogY ^ 2) 2 3 q11EdgeS003G008082F00LogH3 q11EdgeS003G008082F00LogH2 q11EdgeS003G008082F00LogH3_exact hBridge32
theorem q11EdgeS003G008082F00LogH1_exact : hsum (q11EdgeS003G008082F00LogY ^ 2) 1 5 = q11EdgeS003G008082F00LogH1 := by
  have hBridge1 : q11EdgeS003G008082F00LogY = N3.frac (48377765981) (2247401021533) := rfl
  have hInt2 : (2247401021533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2247401021533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5050811351587571929670089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (48377765981 : Int) * (48377765981 : Int) * (5050811351587571929670089 : Int) = (2340408241312400892361 : Int) * 2247401021533 * 2247401021533 := rfl
  have hBridge6 : (q11EdgeS003G008082F00LogY * q11EdgeS003G008082F00LogY) = N3.frac (2340408241312400892361) (5050811351587571929670089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082F00LogY ^ 2) = (q11EdgeS003G008082F00LogY * q11EdgeS003G008082F00LogY) := pow_two q11EdgeS003G008082F00LogY
  have hBridge8 : (q11EdgeS003G008082F00LogY ^ 2) = N3.frac (2340408241312400892361) (5050811351587571929670089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G008082F00LogH1 = N3.frac (751877940228569383217742077727824299163964048925707794819919795364755708095966058530059304256585609667) (2255006667947630087642861882920419426725324505887721188638958216777389418689288582578595496937389665065) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G008082F00LogH2 = N3.frac (89322413501441321878522752491293668056474576401297316255511204774867765508192) (446464243262389118421161138543904662290272251767572665471996489770234490367585) := rfl
  have hInt19 : (5050811351587571929670089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (446464243262389118421161138543904662290272251767572665471996489770234490367585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2255006667947630087642861882920419426725324505887721188638958216777389418689288582578595496937389665065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2340408241312400892361 : Int) * (89322413501441321878522752491293668056474576401297316255511204774867765508192 : Int) * (2255006667947630087642861882920419426725324505887721188638958216777389418689288582578595496937389665065 : Int) = (209050912692687336788116754351156922189213629800731940267056438959235199536531003860805277455721312 : Int) * 5050811351587571929670089 * 446464243262389118421161138543904662290272251767572665471996489770234490367585 := rfl
  have hBridge23 : ((q11EdgeS003G008082F00LogY ^ 2) * q11EdgeS003G008082F00LogH2) = N3.frac (209050912692687336788116754351156922189213629800731940267056438959235199536531003860805277455721312) (2255006667947630087642861882920419426725324505887721188638958216777389418689288582578595496937389665065) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2255006667947630087642861882920419426725324505887721188638958216777389418689288582578595496937389665065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2255006667947630087642861882920419426725324505887721188638958216777389418689288582578595496937389665065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2255006667947630087642861882920419426725324505887721188638958216777389418689288582578595496937389665065 + (209050912692687336788116754351156922189213629800731940267056438959235199536531003860805277455721312 : Int) * 3) * (2255006667947630087642861882920419426725324505887721188638958216777389418689288582578595496937389665065 : Int) = (751877940228569383217742077727824299163964048925707794819919795364755708095966058530059304256585609667 : Int) * 3 * 2255006667947630087642861882920419426725324505887721188638958216777389418689288582578595496937389665065 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G008082F00LogY ^ 2) * q11EdgeS003G008082F00LogH2)) = N3.frac (751877940228569383217742077727824299163964048925707794819919795364755708095966058530059304256585609667) (2255006667947630087642861882920419426725324505887721188638958216777389418689288582578595496937389665065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2255006667947630087642861882920419426725324505887721188638958216777389418689288582578595496937389665065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2255006667947630087642861882920419426725324505887721188638958216777389418689288582578595496937389665065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (751877940228569383217742077727824299163964048925707794819919795364755708095966058530059304256585609667 : Int) * 2255006667947630087642861882920419426725324505887721188638958216777389418689288582578595496937389665065 = (751877940228569383217742077727824299163964048925707794819919795364755708095966058530059304256585609667 : Int) * 2255006667947630087642861882920419426725324505887721188638958216777389418689288582578595496937389665065 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G008082F00LogY ^ 2) * q11EdgeS003G008082F00LogH2)) = q11EdgeS003G008082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G008082F00LogY ^ 2) 1 4 q11EdgeS003G008082F00LogH2 q11EdgeS003G008082F00LogH1 q11EdgeS003G008082F00LogH2_exact hBridge32
theorem q11EdgeS003G008082F00LogH0_exact : hsum (q11EdgeS003G008082F00LogY ^ 2) 0 6 = q11EdgeS003G008082F00LogH0 := by
  have hBridge1 : q11EdgeS003G008082F00LogY = N3.frac (48377765981) (2247401021533) := rfl
  have hInt2 : (2247401021533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2247401021533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5050811351587571929670089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (48377765981 : Int) * (48377765981 : Int) * (5050811351587571929670089 : Int) = (2340408241312400892361 : Int) * 2247401021533 * 2247401021533 := rfl
  have hBridge6 : (q11EdgeS003G008082F00LogY * q11EdgeS003G008082F00LogY) = N3.frac (2340408241312400892361) (5050811351587571929670089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082F00LogY ^ 2) = (q11EdgeS003G008082F00LogY * q11EdgeS003G008082F00LogY) := pow_two q11EdgeS003G008082F00LogY
  have hBridge8 : (q11EdgeS003G008082F00LogY ^ 2) = N3.frac (2340408241312400892361) (5050811351587571929670089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G008082F00LogH0 = N3.frac (11391372977703328476068195323424552676159235547215173812926121562341045867916882039425207015223131301700092932705102425686794572) (11389613276375556539520598277072802387611822445810502517411228571162519883619332051848269027852321303878114268489184463658740785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G008082F00LogH1 = N3.frac (751877940228569383217742077727824299163964048925707794819919795364755708095966058530059304256585609667) (2255006667947630087642861882920419426725324505887721188638958216777389418689288582578595496937389665065) := rfl
  have hInt19 : (5050811351587571929670089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2255006667947630087642861882920419426725324505887721188638958216777389418689288582578595496937389665065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11389613276375556539520598277072802387611822445810502517411228571162519883619332051848269027852321303878114268489184463658740785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2340408241312400892361 : Int) * (751877940228569383217742077727824299163964048925707794819919795364755708095966058530059304256585609667 : Int) * (11389613276375556539520598277072802387611822445810502517411228571162519883619332051848269027852321303878114268489184463658740785 : Int) = (1759701327771936547597046351750288547413101404671295514892991178525984297549987576937987370809997821978664215917962028053787 : Int) * 5050811351587571929670089 * 2255006667947630087642861882920419426725324505887721188638958216777389418689288582578595496937389665065 := rfl
  have hBridge23 : ((q11EdgeS003G008082F00LogY ^ 2) * q11EdgeS003G008082F00LogH1) = N3.frac (1759701327771936547597046351750288547413101404671295514892991178525984297549987576937987370809997821978664215917962028053787) (11389613276375556539520598277072802387611822445810502517411228571162519883619332051848269027852321303878114268489184463658740785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11389613276375556539520598277072802387611822445810502517411228571162519883619332051848269027852321303878114268489184463658740785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11389613276375556539520598277072802387611822445810502517411228571162519883619332051848269027852321303878114268489184463658740785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 11389613276375556539520598277072802387611822445810502517411228571162519883619332051848269027852321303878114268489184463658740785 + (1759701327771936547597046351750288547413101404671295514892991178525984297549987576937987370809997821978664215917962028053787 : Int) * 1) * (11389613276375556539520598277072802387611822445810502517411228571162519883619332051848269027852321303878114268489184463658740785 : Int) = (11391372977703328476068195323424552676159235547215173812926121562341045867916882039425207015223131301700092932705102425686794572 : Int) * 1 * 11389613276375556539520598277072802387611822445810502517411228571162519883619332051848269027852321303878114268489184463658740785 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G008082F00LogY ^ 2) * q11EdgeS003G008082F00LogH1)) = N3.frac (11391372977703328476068195323424552676159235547215173812926121562341045867916882039425207015223131301700092932705102425686794572) (11389613276375556539520598277072802387611822445810502517411228571162519883619332051848269027852321303878114268489184463658740785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11389613276375556539520598277072802387611822445810502517411228571162519883619332051848269027852321303878114268489184463658740785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11389613276375556539520598277072802387611822445810502517411228571162519883619332051848269027852321303878114268489184463658740785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11391372977703328476068195323424552676159235547215173812926121562341045867916882039425207015223131301700092932705102425686794572 : Int) * 11389613276375556539520598277072802387611822445810502517411228571162519883619332051848269027852321303878114268489184463658740785 = (11391372977703328476068195323424552676159235547215173812926121562341045867916882039425207015223131301700092932705102425686794572 : Int) * 11389613276375556539520598277072802387611822445810502517411228571162519883619332051848269027852321303878114268489184463658740785 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G008082F00LogY ^ 2) * q11EdgeS003G008082F00LogH1)) = q11EdgeS003G008082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G008082F00LogY ^ 2) 0 5 q11EdgeS003G008082F00LogH1 q11EdgeS003G008082F00LogH0 q11EdgeS003G008082F00LogH1_exact hBridge32
theorem q11EdgeS003G008082F00LogP0_exact : (q11EdgeS003G008082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G008082F00LogP0 := by
  have hBridge1 : q11EdgeS003G008082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G008082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G008082F00LogP1_exact : (q11EdgeS003G008082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G008082F00LogP1 := by
  have hBridge1 : q11EdgeS003G008082F00LogP1 = N3.frac (2340408241312400892361) (5050811351587571929670089) := rfl
  have hBridge2 : q11EdgeS003G008082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G008082F00LogY = N3.frac (48377765981) (2247401021533) := rfl
  have hInt4 : (2247401021533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2247401021533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5050811351587571929670089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (48377765981 : Int) * (48377765981 : Int) * (5050811351587571929670089 : Int) = (2340408241312400892361 : Int) * 2247401021533 * 2247401021533 := rfl
  have hBridge8 : (q11EdgeS003G008082F00LogY * q11EdgeS003G008082F00LogY) = N3.frac (2340408241312400892361) (5050811351587571929670089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G008082F00LogY ^ 2) = (q11EdgeS003G008082F00LogY * q11EdgeS003G008082F00LogY) := pow_two q11EdgeS003G008082F00LogY
  have hBridge10 : (q11EdgeS003G008082F00LogY ^ 2) = N3.frac (2340408241312400892361) (5050811351587571929670089) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5050811351587571929670089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5050811351587571929670089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (2340408241312400892361 : Int) * (5050811351587571929670089 : Int) = (2340408241312400892361 : Int) * 1 * 5050811351587571929670089 := rfl
  have hBridge15 : (q11EdgeS003G008082F00LogP0 * (q11EdgeS003G008082F00LogY ^ 2)) = N3.frac (2340408241312400892361) (5050811351587571929670089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5050811351587571929670089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5050811351587571929670089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2340408241312400892361 : Int) * 5050811351587571929670089 = (2340408241312400892361 : Int) * 5050811351587571929670089 := rfl
  have hBridge19 : (q11EdgeS003G008082F00LogP0 * (q11EdgeS003G008082F00LogY ^ 2)) = q11EdgeS003G008082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G008082F00LogY ^ 2) 0 q11EdgeS003G008082F00LogP0 q11EdgeS003G008082F00LogP1 q11EdgeS003G008082F00LogP0_exact hBridge19
theorem q11EdgeS003G008082F00LogP2_exact : (q11EdgeS003G008082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G008082F00LogP2 := by
  have hBridge1 : q11EdgeS003G008082F00LogP2 = N3.frac (5477510736003005327052471011549949108154321) (25510695309325875145158559185296710014112381267921) := rfl
  have hBridge2 : q11EdgeS003G008082F00LogP1 = N3.frac (2340408241312400892361) (5050811351587571929670089) := rfl
  have hBridge3 : q11EdgeS003G008082F00LogY = N3.frac (48377765981) (2247401021533) := rfl
  have hInt4 : (2247401021533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2247401021533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5050811351587571929670089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (48377765981 : Int) * (48377765981 : Int) * (5050811351587571929670089 : Int) = (2340408241312400892361 : Int) * 2247401021533 * 2247401021533 := rfl
  have hBridge8 : (q11EdgeS003G008082F00LogY * q11EdgeS003G008082F00LogY) = N3.frac (2340408241312400892361) (5050811351587571929670089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G008082F00LogY ^ 2) = (q11EdgeS003G008082F00LogY * q11EdgeS003G008082F00LogY) := pow_two q11EdgeS003G008082F00LogY
  have hBridge10 : (q11EdgeS003G008082F00LogY ^ 2) = N3.frac (2340408241312400892361) (5050811351587571929670089) := hBridge9.trans hBridge8
  have hInt11 : (5050811351587571929670089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5050811351587571929670089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (25510695309325875145158559185296710014112381267921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2340408241312400892361 : Int) * (2340408241312400892361 : Int) * (25510695309325875145158559185296710014112381267921 : Int) = (5477510736003005327052471011549949108154321 : Int) * 5050811351587571929670089 * 5050811351587571929670089 := rfl
  have hBridge15 : (q11EdgeS003G008082F00LogP1 * (q11EdgeS003G008082F00LogY ^ 2)) = N3.frac (5477510736003005327052471011549949108154321) (25510695309325875145158559185296710014112381267921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (25510695309325875145158559185296710014112381267921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (25510695309325875145158559185296710014112381267921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5477510736003005327052471011549949108154321 : Int) * 25510695309325875145158559185296710014112381267921 = (5477510736003005327052471011549949108154321 : Int) * 25510695309325875145158559185296710014112381267921 := rfl
  have hBridge19 : (q11EdgeS003G008082F00LogP1 * (q11EdgeS003G008082F00LogY ^ 2)) = q11EdgeS003G008082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G008082F00LogY ^ 2) 1 q11EdgeS003G008082F00LogP1 q11EdgeS003G008082F00LogP2 q11EdgeS003G008082F00LogP1_exact hBridge19
theorem q11EdgeS003G008082F00LogP3_exact : (q11EdgeS003G008082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G008082F00LogP3 := by
  have hBridge1 : q11EdgeS003G008082F00LogP3 = N3.frac (12819611268418588310044800149394135673733261607270906982098041881) (128849709455234954811301915885686771223743795603917075172293359241048914969) := rfl
  have hBridge2 : q11EdgeS003G008082F00LogP2 = N3.frac (5477510736003005327052471011549949108154321) (25510695309325875145158559185296710014112381267921) := rfl
  have hBridge3 : q11EdgeS003G008082F00LogY = N3.frac (48377765981) (2247401021533) := rfl
  have hInt4 : (2247401021533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2247401021533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5050811351587571929670089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (48377765981 : Int) * (48377765981 : Int) * (5050811351587571929670089 : Int) = (2340408241312400892361 : Int) * 2247401021533 * 2247401021533 := rfl
  have hBridge8 : (q11EdgeS003G008082F00LogY * q11EdgeS003G008082F00LogY) = N3.frac (2340408241312400892361) (5050811351587571929670089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G008082F00LogY ^ 2) = (q11EdgeS003G008082F00LogY * q11EdgeS003G008082F00LogY) := pow_two q11EdgeS003G008082F00LogY
  have hBridge10 : (q11EdgeS003G008082F00LogY ^ 2) = N3.frac (2340408241312400892361) (5050811351587571929670089) := hBridge9.trans hBridge8
  have hInt11 : (25510695309325875145158559185296710014112381267921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5050811351587571929670089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (128849709455234954811301915885686771223743795603917075172293359241048914969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5477510736003005327052471011549949108154321 : Int) * (2340408241312400892361 : Int) * (128849709455234954811301915885686771223743795603917075172293359241048914969 : Int) = (12819611268418588310044800149394135673733261607270906982098041881 : Int) * 25510695309325875145158559185296710014112381267921 * 5050811351587571929670089 := rfl
  have hBridge15 : (q11EdgeS003G008082F00LogP2 * (q11EdgeS003G008082F00LogY ^ 2)) = N3.frac (12819611268418588310044800149394135673733261607270906982098041881) (128849709455234954811301915885686771223743795603917075172293359241048914969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (128849709455234954811301915885686771223743795603917075172293359241048914969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (128849709455234954811301915885686771223743795603917075172293359241048914969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (12819611268418588310044800149394135673733261607270906982098041881 : Int) * 128849709455234954811301915885686771223743795603917075172293359241048914969 = (12819611268418588310044800149394135673733261607270906982098041881 : Int) * 128849709455234954811301915885686771223743795603917075172293359241048914969 := rfl
  have hBridge19 : (q11EdgeS003G008082F00LogP2 * (q11EdgeS003G008082F00LogY ^ 2)) = q11EdgeS003G008082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G008082F00LogY ^ 2) 2 q11EdgeS003G008082F00LogP2 q11EdgeS003G008082F00LogP3 q11EdgeS003G008082F00LogP2_exact hBridge19
theorem q11EdgeS003G008082F00LogP4_exact : (q11EdgeS003G008082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G008082F00LogP4 := by
  have hBridge1 : q11EdgeS003G008082F00LogP4 = N3.frac (30003123863028185118390211434177944794436046799440311094845189155336795056615150971041) (650795575165261208554938494349327395880324532723729058770262111624066210299938984871167531583662241) := rfl
  have hBridge2 : q11EdgeS003G008082F00LogP3 = N3.frac (12819611268418588310044800149394135673733261607270906982098041881) (128849709455234954811301915885686771223743795603917075172293359241048914969) := rfl
  have hBridge3 : q11EdgeS003G008082F00LogY = N3.frac (48377765981) (2247401021533) := rfl
  have hInt4 : (2247401021533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2247401021533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5050811351587571929670089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (48377765981 : Int) * (48377765981 : Int) * (5050811351587571929670089 : Int) = (2340408241312400892361 : Int) * 2247401021533 * 2247401021533 := rfl
  have hBridge8 : (q11EdgeS003G008082F00LogY * q11EdgeS003G008082F00LogY) = N3.frac (2340408241312400892361) (5050811351587571929670089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G008082F00LogY ^ 2) = (q11EdgeS003G008082F00LogY * q11EdgeS003G008082F00LogY) := pow_two q11EdgeS003G008082F00LogY
  have hBridge10 : (q11EdgeS003G008082F00LogY ^ 2) = N3.frac (2340408241312400892361) (5050811351587571929670089) := hBridge9.trans hBridge8
  have hInt11 : (128849709455234954811301915885686771223743795603917075172293359241048914969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5050811351587571929670089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (650795575165261208554938494349327395880324532723729058770262111624066210299938984871167531583662241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12819611268418588310044800149394135673733261607270906982098041881 : Int) * (2340408241312400892361 : Int) * (650795575165261208554938494349327395880324532723729058770262111624066210299938984871167531583662241 : Int) = (30003123863028185118390211434177944794436046799440311094845189155336795056615150971041 : Int) * 128849709455234954811301915885686771223743795603917075172293359241048914969 * 5050811351587571929670089 := rfl
  have hBridge15 : (q11EdgeS003G008082F00LogP3 * (q11EdgeS003G008082F00LogY ^ 2)) = N3.frac (30003123863028185118390211434177944794436046799440311094845189155336795056615150971041) (650795575165261208554938494349327395880324532723729058770262111624066210299938984871167531583662241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (650795575165261208554938494349327395880324532723729058770262111624066210299938984871167531583662241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (650795575165261208554938494349327395880324532723729058770262111624066210299938984871167531583662241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (30003123863028185118390211434177944794436046799440311094845189155336795056615150971041 : Int) * 650795575165261208554938494349327395880324532723729058770262111624066210299938984871167531583662241 = (30003123863028185118390211434177944794436046799440311094845189155336795056615150971041 : Int) * 650795575165261208554938494349327395880324532723729058770262111624066210299938984871167531583662241 := rfl
  have hBridge19 : (q11EdgeS003G008082F00LogP3 * (q11EdgeS003G008082F00LogY ^ 2)) = q11EdgeS003G008082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G008082F00LogY ^ 2) 3 q11EdgeS003G008082F00LogP3 q11EdgeS003G008082F00LogP4 q11EdgeS003G008082F00LogP3_exact hBridge19
theorem q11EdgeS003G008082F00LogP5_exact : (q11EdgeS003G008082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G008082F00LogP5 := by
  have hBridge1 : q11EdgeS003G008082F00LogP5 = N3.frac (70219558354147922334781630060961893541185830445118594001869724499739150280305215519267855428386944069117801) (3287045678607664224969869632632843401908173866034777061301941867579370817783357013520423961862141790441014218900197536409449) := rfl
  have hBridge2 : q11EdgeS003G008082F00LogP4 = N3.frac (30003123863028185118390211434177944794436046799440311094845189155336795056615150971041) (650795575165261208554938494349327395880324532723729058770262111624066210299938984871167531583662241) := rfl
  have hBridge3 : q11EdgeS003G008082F00LogY = N3.frac (48377765981) (2247401021533) := rfl
  have hInt4 : (2247401021533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2247401021533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5050811351587571929670089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (48377765981 : Int) * (48377765981 : Int) * (5050811351587571929670089 : Int) = (2340408241312400892361 : Int) * 2247401021533 * 2247401021533 := rfl
  have hBridge8 : (q11EdgeS003G008082F00LogY * q11EdgeS003G008082F00LogY) = N3.frac (2340408241312400892361) (5050811351587571929670089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G008082F00LogY ^ 2) = (q11EdgeS003G008082F00LogY * q11EdgeS003G008082F00LogY) := pow_two q11EdgeS003G008082F00LogY
  have hBridge10 : (q11EdgeS003G008082F00LogY ^ 2) = N3.frac (2340408241312400892361) (5050811351587571929670089) := hBridge9.trans hBridge8
  have hInt11 : (650795575165261208554938494349327395880324532723729058770262111624066210299938984871167531583662241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5050811351587571929670089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3287045678607664224969869632632843401908173866034777061301941867579370817783357013520423961862141790441014218900197536409449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (30003123863028185118390211434177944794436046799440311094845189155336795056615150971041 : Int) * (2340408241312400892361 : Int) * (3287045678607664224969869632632843401908173866034777061301941867579370817783357013520423961862141790441014218900197536409449 : Int) = (70219558354147922334781630060961893541185830445118594001869724499739150280305215519267855428386944069117801 : Int) * 650795575165261208554938494349327395880324532723729058770262111624066210299938984871167531583662241 * 5050811351587571929670089 := rfl
  have hBridge15 : (q11EdgeS003G008082F00LogP4 * (q11EdgeS003G008082F00LogY ^ 2)) = N3.frac (70219558354147922334781630060961893541185830445118594001869724499739150280305215519267855428386944069117801) (3287045678607664224969869632632843401908173866034777061301941867579370817783357013520423961862141790441014218900197536409449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3287045678607664224969869632632843401908173866034777061301941867579370817783357013520423961862141790441014218900197536409449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3287045678607664224969869632632843401908173866034777061301941867579370817783357013520423961862141790441014218900197536409449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (70219558354147922334781630060961893541185830445118594001869724499739150280305215519267855428386944069117801 : Int) * 3287045678607664224969869632632843401908173866034777061301941867579370817783357013520423961862141790441014218900197536409449 = (70219558354147922334781630060961893541185830445118594001869724499739150280305215519267855428386944069117801 : Int) * 3287045678607664224969869632632843401908173866034777061301941867579370817783357013520423961862141790441014218900197536409449 := rfl
  have hBridge19 : (q11EdgeS003G008082F00LogP4 * (q11EdgeS003G008082F00LogY ^ 2)) = q11EdgeS003G008082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G008082F00LogY ^ 2) 4 q11EdgeS003G008082F00LogP4 q11EdgeS003G008082F00LogP5 q11EdgeS003G008082F00LogP4_exact hBridge19
theorem q11EdgeS003G008082F00LogP6_exact : (q11EdgeS003G008082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G008082F00LogP6 := by
  have hBridge1 : q11EdgeS003G008082F00LogP6 = N3.frac (164342433073364846656382011333268451849870668858466991361492963230246873702551521255870815742655093261380194318192238494430018161) (16602247626698464115367667628074532849533695740925422743652958679823535980708562658890085413353203358332986368834697668569526894733361149732192270961) := rfl
  have hBridge2 : q11EdgeS003G008082F00LogP5 = N3.frac (70219558354147922334781630060961893541185830445118594001869724499739150280305215519267855428386944069117801) (3287045678607664224969869632632843401908173866034777061301941867579370817783357013520423961862141790441014218900197536409449) := rfl
  have hBridge3 : q11EdgeS003G008082F00LogY = N3.frac (48377765981) (2247401021533) := rfl
  have hInt4 : (2247401021533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2247401021533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5050811351587571929670089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (48377765981 : Int) * (48377765981 : Int) * (5050811351587571929670089 : Int) = (2340408241312400892361 : Int) * 2247401021533 * 2247401021533 := rfl
  have hBridge8 : (q11EdgeS003G008082F00LogY * q11EdgeS003G008082F00LogY) = N3.frac (2340408241312400892361) (5050811351587571929670089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G008082F00LogY ^ 2) = (q11EdgeS003G008082F00LogY * q11EdgeS003G008082F00LogY) := pow_two q11EdgeS003G008082F00LogY
  have hBridge10 : (q11EdgeS003G008082F00LogY ^ 2) = N3.frac (2340408241312400892361) (5050811351587571929670089) := hBridge9.trans hBridge8
  have hInt11 : (3287045678607664224969869632632843401908173866034777061301941867579370817783357013520423961862141790441014218900197536409449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5050811351587571929670089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16602247626698464115367667628074532849533695740925422743652958679823535980708562658890085413353203358332986368834697668569526894733361149732192270961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (70219558354147922334781630060961893541185830445118594001869724499739150280305215519267855428386944069117801 : Int) * (2340408241312400892361 : Int) * (16602247626698464115367667628074532849533695740925422743652958679823535980708562658890085413353203358332986368834697668569526894733361149732192270961 : Int) = (164342433073364846656382011333268451849870668858466991361492963230246873702551521255870815742655093261380194318192238494430018161 : Int) * 3287045678607664224969869632632843401908173866034777061301941867579370817783357013520423961862141790441014218900197536409449 * 5050811351587571929670089 := rfl
  have hBridge15 : (q11EdgeS003G008082F00LogP5 * (q11EdgeS003G008082F00LogY ^ 2)) = N3.frac (164342433073364846656382011333268451849870668858466991361492963230246873702551521255870815742655093261380194318192238494430018161) (16602247626698464115367667628074532849533695740925422743652958679823535980708562658890085413353203358332986368834697668569526894733361149732192270961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (16602247626698464115367667628074532849533695740925422743652958679823535980708562658890085413353203358332986368834697668569526894733361149732192270961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (16602247626698464115367667628074532849533695740925422743652958679823535980708562658890085413353203358332986368834697668569526894733361149732192270961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (164342433073364846656382011333268451849870668858466991361492963230246873702551521255870815742655093261380194318192238494430018161 : Int) * 16602247626698464115367667628074532849533695740925422743652958679823535980708562658890085413353203358332986368834697668569526894733361149732192270961 = (164342433073364846656382011333268451849870668858466991361492963230246873702551521255870815742655093261380194318192238494430018161 : Int) * 16602247626698464115367667628074532849533695740925422743652958679823535980708562658890085413353203358332986368834697668569526894733361149732192270961 := rfl
  have hBridge19 : (q11EdgeS003G008082F00LogP5 * (q11EdgeS003G008082F00LogY ^ 2)) = q11EdgeS003G008082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G008082F00LogY ^ 2) 5 q11EdgeS003G008082F00LogP5 q11EdgeS003G008082F00LogP6 q11EdgeS003G008082F00LogP5_exact hBridge19
def q11EdgeS003G008082F00LogPositive : QI := ⟨((2333713849489 : Rat) / 1099511627776), ((2333713849491 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G008082F00LogPositive_exact : logPos q11EdgeS003G008082F00LogArgument q11EdgeS003G008082F00LogK = q11EdgeS003G008082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G008082F00LogArgument q11EdgeS003G008082F00LogK q11EdgeS003G008082F00LogDown q11EdgeS003G008082F00LogUp q11EdgeS003G008082F00LogY q11EdgeS003G008082F00LogH0 q11EdgeS003G008082F00LogP6 q11EdgeS003G008082F00LogPositive
    q11EdgeS003G008082F00LogDown_exact q11EdgeS003G008082F00LogUp_exact q11EdgeS003G008082F00LogY_exact q11EdgeS003G008082F00LogH0_exact q11EdgeS003G008082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G008082F00LogDown = N3.frac (1147889393757) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G008082F00LogUp = N3.frac (573944696879) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G008082F00LogY = N3.frac (48377765981) (2247401021533) := rfl
  have hBridge7 : q11EdgeS003G008082F00LogH0 = N3.frac (11391372977703328476068195323424552676159235547215173812926121562341045867916882039425207015223131301700092932705102425686794572) (11389613276375556539520598277072802387611822445810502517411228571162519883619332051848269027852321303878114268489184463658740785) := rfl
  have hBridge8 : q11EdgeS003G008082F00LogP6 = N3.frac (164342433073364846656382011333268451849870668858466991361492963230246873702551521255870815742655093261380194318192238494430018161) (16602247626698464115367667628074532849533695740925422743652958679823535980708562658890085413353203358332986368834697668569526894733361149732192270961) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1147889393757 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1147889393756 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G008082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2247401021533 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2247401021532 rfl
  have hInt15 : (0 : Int) * 2247401021533 ≤ (48377765981 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 48377765981 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G008082F00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2247401021533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (11389613276375556539520598277072802387611822445810502517411228571162519883619332051848269027852321303878114268489184463658740785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25597028512192244822669991053988735858929851188982341893770063209475203171808511126630928733913111727401012521524296196188726754913450323405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (48377765981 : Int) * (11391372977703328476068195323424552676159235547215173812926121562341045867916882039425207015223131301700092932705102425686794572 : Int) * (25597028512192244822669991053988735858929851188982341893770063209475203171808511126630928733913111727401012521524296196188726754913450323405 : Int) = (551089176117618755860000512353631616876838775195032154973979381784893219508869955262494680734944150611683003344359426434511191006237055132 : Int) * 2247401021533 * 11389613276375556539520598277072802387611822445810502517411228571162519883619332051848269027852321303878114268489184463658740785 := rfl
  have hBridge21 : (q11EdgeS003G008082F00LogY * q11EdgeS003G008082F00LogH0) = N3.frac (551089176117618755860000512353631616876838775195032154973979381784893219508869955262494680734944150611683003344359426434511191006237055132) (25597028512192244822669991053988735858929851188982341893770063209475203171808511126630928733913111727401012521524296196188726754913450323405) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (25597028512192244822669991053988735858929851188982341893770063209475203171808511126630928733913111727401012521524296196188726754913450323405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25597028512192244822669991053988735858929851188982341893770063209475203171808511126630928733913111727401012521524296196188726754913450323405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (551089176117618755860000512353631616876838775195032154973979381784893219508869955262494680734944150611683003344359426434511191006237055132 : Int) * (25597028512192244822669991053988735858929851188982341893770063209475203171808511126630928733913111727401012521524296196188726754913450323405 : Int) = (1102178352235237511720001024707263233753677550390064309947958763569786439017739910524989361469888301223366006688718852869022382012474110264 : Int) * 1 * 25597028512192244822669991053988735858929851188982341893770063209475203171808511126630928733913111727401012521524296196188726754913450323405 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G008082F00LogY * q11EdgeS003G008082F00LogH0)) = N3.frac (1102178352235237511720001024707263233753677550390064309947958763569786439017739910524989361469888301223366006688718852869022382012474110264) (25597028512192244822669991053988735858929851188982341893770063209475203171808511126630928733913111727401012521524296196188726754913450323405) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2247401021533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (16602247626698464115367667628074532849533695740925422743652958679823535980708562658890085413353203358332986368834697668569526894733361149732192270961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (37311908275985953097039439391214320235903793190860606388855530929073253839220604700749716581935611786455439813289663855158368210058273205562744279133318531603213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (48377765981 : Int) * (164342433073364846656382011333268451849870668858466991361492963230246873702551521255870815742655093261380194318192238494430018161 : Int) * (37311908275985953097039439391214320235903793190860606388855530929073253839220604700749716581935611786455439813289663855158368210058273205562744279133318531603213 : Int) = (7950519767971399155774399264418950963443209763150860518499455149931121076838900497912065546365738821396781105793809964854075190574437980941 : Int) * 2247401021533 * 16602247626698464115367667628074532849533695740925422743652958679823535980708562658890085413353203358332986368834697668569526894733361149732192270961 := rfl
  have hBridge31 : (q11EdgeS003G008082F00LogY * q11EdgeS003G008082F00LogP6) = N3.frac (7950519767971399155774399264418950963443209763150860518499455149931121076838900497912065546365738821396781105793809964854075190574437980941) (37311908275985953097039439391214320235903793190860606388855530929073253839220604700749716581935611786455439813289663855158368210058273205562744279133318531603213) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2247401021533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2247401021533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5050811351587571929670089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (48377765981 : Int) * (48377765981 : Int) * (5050811351587571929670089 : Int) = (2340408241312400892361 : Int) * 2247401021533 * 2247401021533 := rfl
  have hBridge36 : (q11EdgeS003G008082F00LogY * q11EdgeS003G008082F00LogY) = N3.frac (2340408241312400892361) (5050811351587571929670089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G008082F00LogY ^ 2) = (q11EdgeS003G008082F00LogY * q11EdgeS003G008082F00LogY) := pow_two q11EdgeS003G008082F00LogY
  have hBridge38 : (q11EdgeS003G008082F00LogY ^ 2) = N3.frac (2340408241312400892361) (5050811351587571929670089) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5050811351587571929670089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5050811351587571929670089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5050811351587571929670089 - (2340408241312400892361 : Int) * 1) * (5050811351587571929670089 : Int) = (5048470943346259528777728 : Int) * 1 * 5050811351587571929670089 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G008082F00LogY ^ 2)) = N3.frac (5048470943346259528777728) (5050811351587571929670089) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (37311908275985953097039439391214320235903793190860606388855530929073253839220604700749716581935611786455439813289663855158368210058273205562744279133318531603213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5050811351587571929670089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (37294618955211626045579622580785131952863881616495708863114232798350704910735283659636850210608480980547001219568394584397530064678726751726079189724095395659776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5048470943346259528777728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (7950519767971399155774399264418950963443209763150860518499455149931121076838900497912065546365738821396781105793809964854075190574437980941 : Int) * 5050811351587571929670089 * (37294618955211626045579622580785131952863881616495708863114232798350704910735283659636850210608480980547001219568394584397530064678726751726079189724095395659776 : Int) = (7950519767971399155774399264418950963443209763150860518499455149931121076838900497912065546365738821396781105793809964854075190574437980941 : Int) * 37311908275985953097039439391214320235903793190860606388855530929073253839220604700749716581935611786455439813289663855158368210058273205562744279133318531603213 * (5048470943346259528777728 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G008082F00LogY * q11EdgeS003G008082F00LogP6) / ((1 : Rat) - (q11EdgeS003G008082F00LogY ^ 2))) = N3.frac (7950519767971399155774399264418950963443209763150860518499455149931121076838900497912065546365738821396781105793809964854075190574437980941) (37294618955211626045579622580785131952863881616495708863114232798350704910735283659636850210608480980547001219568394584397530064678726751726079189724095395659776) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (37294618955211626045579622580785131952863881616495708863114232798350704910735283659636850210608480980547001219568394584397530064678726751726079189724095395659776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (18647309477605813022789811290392565976431940808247854431557116399175352455367641829818425105304240490273500609784197292198765032339363375863039594862047697829888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (7950519767971399155774399264418950963443209763150860518499455149931121076838900497912065546365738821396781105793809964854075190574437980941 : Int) * (18647309477605813022789811290392565976431940808247854431557116399175352455367641829818425105304240490273500609784197292198765032339363375863039594862047697829888 : Int) = (7950519767971399155774399264418950963443209763150860518499455149931121076838900497912065546365738821396781105793809964854075190574437980941 : Int) * 1 * 37294618955211626045579622580785131952863881616495708863114232798350704910735283659636850210608480980547001219568394584397530064678726751726079189724095395659776 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G008082F00LogY * q11EdgeS003G008082F00LogP6) / ((1 : Rat) - (q11EdgeS003G008082F00LogY ^ 2)))) = N3.frac (7950519767971399155774399264418950963443209763150860518499455149931121076838900497912065546365738821396781105793809964854075190574437980941) (18647309477605813022789811290392565976431940808247854431557116399175352455367641829818425105304240490273500609784197292198765032339363375863039594862047697829888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge60 : (q11EdgeS003G008082F00LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS003G008082F00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS003G008082F00LogK : Rat) = N3.frac (3) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS003G008082F00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((573944696879 : Int) * 1099511627776 - (1147889393757 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS003G008082F00LogUp - q11EdgeS003G008082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1147889393757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1147889393757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1147889393757 : Int) = (1 : Int) * 1099511627776 * (1147889393757 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G008082F00LogUp - q11EdgeS003G008082F00LogDown) / q11EdgeS003G008082F00LogDown) = N3.frac (1) (1147889393757) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (25597028512192244822669991053988735858929851188982341893770063209475203171808511126630928733913111727401012521524296196188726754913450323405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (18647309477605813022789811290392565976431940808247854431557116399175352455367641829818425105304240490273500609784197292198765032339363375863039594862047697829888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (7179214148878238013774077346801137900926297211175423956149489813682510695316542104480093665542132588755297734766915957496524537450654899707270244021888363664506880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((1102178352235237511720001024707263233753677550390064309947958763569786439017739910524989361469888301223366006688718852869022382012474110264 : Int) * 18647309477605813022789811290392565976431940808247854431557116399175352455367641829818425105304240490273500609784197292198765032339363375863039594862047697829888 - (7950519767971399155774399264418950963443209763150860518499455149931121076838900497912065546365738821396781105793809964854075190574437980941 : Int) * 25597028512192244822669991053988735858929851188982341893770063209475203171808511126630928733913111727401012521524296196188726754913450323405) * (7179214148878238013774077346801137900926297211175423956149489813682510695316542104480093665542132588755297734766915957496524537450654899707270244021888363664506880 : Int) = (309128632535825301968940893026448363499875978226003729534444124119312676021535783129805126132883063965090436594289112741911034328477965442907629585074955833971059 : Int) * 25597028512192244822669991053988735858929851188982341893770063209475203171808511126630928733913111727401012521524296196188726754913450323405 * 18647309477605813022789811290392565976431940808247854431557116399175352455367641829818425105304240490273500609784197292198765032339363375863039594862047697829888 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G008082F00LogY * q11EdgeS003G008082F00LogH0)) - ((2 : Rat) * ((q11EdgeS003G008082F00LogY * q11EdgeS003G008082F00LogP6) / ((1 : Rat) - (q11EdgeS003G008082F00LogY ^ 2))))) = N3.frac (309128632535825301968940893026448363499875978226003729534444124119312676021535783129805126132883063965090436594289112741911034328477965442907629585074955833971059) (7179214148878238013774077346801137900926297211175423956149489813682510695316542104480093665542132588755297734766915957496524537450654899707270244021888363664506880) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G008082F00LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (7179214148878238013774077346801137900926297211175423956149489813682510695316542104480093665542132588755297734766915957496524537450654899707270244021888363664506880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (684663214576553155305297598533738889782552453153173823943089467399836606532720766494759909204686411738900922276202769994404271836343278856970810320080601088000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((309128632535825301968940893026448363499875978226003729534444124119312676021535783129805126132883063965090436594289112741911034328477965442907629585074955833971059 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 7179214148878238013774077346801137900926297211175423956149489813682510695316542104480093665542132588755297734766915957496524537450654899707270244021888363664506880) * (684663214576553155305297598533738889782552453153173823943089467399836606532720766494759909204686411738900922276202769994404271836343278856970810320080601088000000000000000000000 : Int) = (1453197934182060212489265190828248250734251366504279773667718178241198227714964511758425802393617950212286650821532210104476778575738355882030344158911696149863568480115659208963 : Int) * 7179214148878238013774077346801137900926297211175423956149489813682510695316542104480093665542132588755297734766915957496524537450654899707270244021888363664506880 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G008082F00LogY * q11EdgeS003G008082F00LogH0)) - ((2 : Rat) * ((q11EdgeS003G008082F00LogY * q11EdgeS003G008082F00LogP6) / ((1 : Rat) - (q11EdgeS003G008082F00LogY ^ 2))))) + ((q11EdgeS003G008082F00LogK : Rat) * L2.lo)) = N3.frac (1453197934182060212489265190828248250734251366504279773667718178241198227714964511758425802393617950212286650821532210104476778575738355882030344158911696149863568480115659208963) (684663214576553155305297598533738889782552453153173823943089467399836606532720766494759909204686411738900922276202769994404271836343278856970810320080601088000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (25597028512192244822669991053988735858929851188982341893770063209475203171808511126630928733913111727401012521524296196188726754913450323405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (18647309477605813022789811290392565976431940808247854431557116399175352455367641829818425105304240490273500609784197292198765032339363375863039594862047697829888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7179214148878238013774077346801137900926297211175423956149489813682510695316542104480093665542132588755297734766915957496524537450654899707270244021888363664506880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((1102178352235237511720001024707263233753677550390064309947958763569786439017739910524989361469888301223366006688718852869022382012474110264 : Int) * 18647309477605813022789811290392565976431940808247854431557116399175352455367641829818425105304240490273500609784197292198765032339363375863039594862047697829888 + (7950519767971399155774399264418950963443209763150860518499455149931121076838900497912065546365738821396781105793809964854075190574437980941 : Int) * 25597028512192244822669991053988735858929851188982341893770063209475203171808511126630928733913111727401012521524296196188726754913450323405) * (7179214148878238013774077346801137900926297211175423956149489813682510695316542104480093665542132588755297734766915957496524537450654899707270244021888363664506880 : Int) = (309128632535825301975062793247786340849822265659606321776295395636938838620780363595252089362049017348482727064990731634386555779939199115845267481817273079295629 : Int) * 25597028512192244822669991053988735858929851188982341893770063209475203171808511126630928733913111727401012521524296196188726754913450323405 * 18647309477605813022789811290392565976431940808247854431557116399175352455367641829818425105304240490273500609784197292198765032339363375863039594862047697829888 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G008082F00LogY * q11EdgeS003G008082F00LogH0)) + ((2 : Rat) * ((q11EdgeS003G008082F00LogY * q11EdgeS003G008082F00LogP6) / ((1 : Rat) - (q11EdgeS003G008082F00LogY ^ 2))))) = N3.frac (309128632535825301975062793247786340849822265659606321776295395636938838620780363595252089362049017348482727064990731634386555779939199115845267481817273079295629) (7179214148878238013774077346801137900926297211175423956149489813682510695316542104480093665542132588755297734766915957496524537450654899707270244021888363664506880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (7179214148878238013774077346801137900926297211175423956149489813682510695316542104480093665542132588755297734766915957496524537450654899707270244021888363664506880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1147889393757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (7179214148878238013774077346801137900926297211175423956149489813682510695316542104480093665542132588755297734766915957496524537450654899707270244021888363664506880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((309128632535825301975062793247786340849822265659606321776295395636938838620780363595252089362049017348482727064990731634386555779939199115845267481817273079295629 : Int) * 1147889393757 + (1 : Int) * 7179214148878238013774077346801137900926297211175423956149489813682510695316542104480093665542132588755297734766915957496524537450654899707270244021888363664506880) * (7179214148878238013774077346801137900926297211175423956149489813682510695316542104480093665542132588755297734766915957496524537450654899707270244021888363664506880 : Int) = (309128632542079575416322610707167983145430824073344202262116600910836545436982250596617310309296346262929717342667185514264719590473472893977660808724727563939469 : Int) * 7179214148878238013774077346801137900926297211175423956149489813682510695316542104480093665542132588755297734766915957496524537450654899707270244021888363664506880 * 1147889393757 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G008082F00LogY * q11EdgeS003G008082F00LogH0)) + ((2 : Rat) * ((q11EdgeS003G008082F00LogY * q11EdgeS003G008082F00LogP6) / ((1 : Rat) - (q11EdgeS003G008082F00LogY ^ 2))))) + ((q11EdgeS003G008082F00LogUp - q11EdgeS003G008082F00LogDown) / q11EdgeS003G008082F00LogDown)) = N3.frac (309128632542079575416322610707167983145430824073344202262116600910836545436982250596617310309296346262929717342667185514264719590473472893977660808724727563939469) (7179214148878238013774077346801137900926297211175423956149489813682510695316542104480093665542132588755297734766915957496524537450654899707270244021888363664506880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G008082F00LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (7179214148878238013774077346801137900926297211175423956149489813682510695316542104480093665542132588755297734766915957496524537450654899707270244021888363664506880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (684663214576553155305297598533738889782552453153173823943089467399836606532720766494759909204686411738900922276202769994404271836343278856970810320080601088000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((309128632542079575416322610707167983145430824073344202262116600910836545436982250596617310309296346262929717342667185514264719590473472893977660808724727563939469 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 7179214148878238013774077346801137900926297211175423956149489813682510695316542104480093665542132588755297734766915957496524537450654899707270244021888363664506880) * (684663214576553155305297598533738889782552453153173823943089467399836606532720766494759909204686411738900922276202769994404271836343278856970810320080601088000000000000000000000 : Int) = (1453197934182656666486774132490784331446271961853376442524382012662837683632694360325230661198546053526808398577060132786153602999175117292129336014151729912708628898441623668477 : Int) * 7179214148878238013774077346801137900926297211175423956149489813682510695316542104480093665542132588755297734766915957496524537450654899707270244021888363664506880 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G008082F00LogY * q11EdgeS003G008082F00LogH0)) + ((2 : Rat) * ((q11EdgeS003G008082F00LogY * q11EdgeS003G008082F00LogP6) / ((1 : Rat) - (q11EdgeS003G008082F00LogY ^ 2))))) + ((q11EdgeS003G008082F00LogUp - q11EdgeS003G008082F00LogDown) / q11EdgeS003G008082F00LogDown)) + ((q11EdgeS003G008082F00LogK : Rat) * L2.hi)) = N3.frac (1453197934182656666486774132490784331446271961853376442524382012662837683632694360325230661198546053526808398577060132786153602999175117292129336014151729912708628898441623668477) (684663214576553155305297598533738889782552453153173823943089467399836606532720766494759909204686411738900922276202769994404271836343278856970810320080601088000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (684663214576553155305297598533738889782552453153173823943089467399836606532720766494759909204686411738900922276202769994404271836343278856970810320080601088000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (2333713849489 : Int) * 684663214576553155305297598533738889782552453153173823943089467399836606532720766494759909204686411738900922276202769994404271836343278856970810320080601088000000000000000000000 ≤ (1453197934182060212489265190828248250734251366504279773667718178241198227714964511758425802393617950212286650821532210104476778575738355882030344158911696149863568480115659208963 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 276454222761093184783433289015731585719395983727998076401709538472522264363005216228939133482910504728649541222041620104142262375634340207544848552122575860014745594192658956288 rfl
  have hInt114 : (1453197934182060212489265190828248250734251366504279773667718178241198227714964511758425802393617950212286650821532210104476778575738355882030344158911696149863568480115659208963 : Int) * 1099511627776 < ((2333713849489 : Int)+1) * 684663214576553155305297598533738889782552453153173823943089467399836606532720766494759909204686411738900922276202769994404271836343278856970810320080601088000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 408208991815459970521864309518007304063156469425175747541379928927314342169715550265820775721775907010251381054161149890262009460708938649425961767958025227985254405807341043711 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G008082F00LogY * q11EdgeS003G008082F00LogH0)) - ((2 : Rat) * ((q11EdgeS003G008082F00LogY * q11EdgeS003G008082F00LogP6) / ((1 : Rat) - (q11EdgeS003G008082F00LogY ^ 2))))) + ((q11EdgeS003G008082F00LogK : Rat) * L2.lo))) = N3.frac (2333713849489) 1099511627776 := root129_rdn_cert (2333713849489 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (684663214576553155305297598533738889782552453153173823943089467399836606532720766494759909204686411738900922276202769994404271836343278856970810320080601088000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((2333713849491 : Int)-1) * 684663214576553155305297598533738889782552453153173823943089467399836606532720766494759909204686411738900922276202769994404271836343278856970810320080601088000000000000000000000 < (1453197934182656666486774132490784331446271961853376442524382012662837683632694360325230661198546053526808398577060132786153602999175117292129336014151729912708628898441623668477 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 247599113879098725968205470487074578258736876344521662225157765762827394139875433686524150276331866622729388896195161097244212754974681402109716019012704206663429439554848817151 rfl
  have hInt118 : (1453197934182656666486774132490784331446271961853376442524382012662837683632694360325230661198546053526808398577060132786153602999175117292129336014151729912708628898441623668477 : Int) * 1099511627776 ≤ (2333713849491 : Int) * 684663214576553155305297598533738889782552453153173823943089467399836606532720766494759909204686411738900922276202769994404271836343278856970810320080601088000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 437064100697454429337092128046664311523815576808652161717931701637009212392845332808235758928354545116171533380007608897160059081368597454861094301067896881336570560445151182848 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G008082F00LogY * q11EdgeS003G008082F00LogH0)) + ((2 : Rat) * ((q11EdgeS003G008082F00LogY * q11EdgeS003G008082F00LogP6) / ((1 : Rat) - (q11EdgeS003G008082F00LogY ^ 2))))) + ((q11EdgeS003G008082F00LogUp - q11EdgeS003G008082F00LogDown) / q11EdgeS003G008082F00LogDown)) + ((q11EdgeS003G008082F00LogK : Rat) * L2.hi))) = N3.frac (2333713849491) 1099511627776 := root129_rup_cert (2333713849491 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G008082F00LogPositive.lo = N3.frac (2333713849489) (1099511627776) := rfl
  have hBridge121 : q11EdgeS003G008082F00LogPositive.hi = N3.frac (2333713849491) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (2333713849489 : Int) * 1099511627776 = (2333713849489 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G008082F00LogY * q11EdgeS003G008082F00LogH0)) - ((2 : Rat) * ((q11EdgeS003G008082F00LogY * q11EdgeS003G008082F00LogP6) / ((1 : Rat) - (q11EdgeS003G008082F00LogY ^ 2))))) + ((q11EdgeS003G008082F00LogK : Rat) * L2.lo))) = q11EdgeS003G008082F00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (2333713849491 : Int) * 1099511627776 = (2333713849491 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G008082F00LogY * q11EdgeS003G008082F00LogH0)) + ((2 : Rat) * ((q11EdgeS003G008082F00LogY * q11EdgeS003G008082F00LogP6) / ((1 : Rat) - (q11EdgeS003G008082F00LogY ^ 2))))) + ((q11EdgeS003G008082F00LogUp - q11EdgeS003G008082F00LogDown) / q11EdgeS003G008082F00LogDown)) + ((q11EdgeS003G008082F00LogK : Rat) * L2.hi))) = q11EdgeS003G008082F00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G008082F00LogValue : QI := ⟨((2333713849489 : Rat) / 1099511627776), ((2333713849491 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G008082F00LogValue_exact : logI q11EdgeS003G008082F00LogArgument = q11EdgeS003G008082F00LogValue := by
  refine q11LogI082_exact q11EdgeS003G008082F00LogArgument q11EdgeS003G008082F00LogK q11EdgeS003G008082F00LogPositive q11EdgeS003G008082F00LogValue q11EdgeS003G008082F00LogK_exact q11EdgeS003G008082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G008082F00LogArgument = N3.frac (3408002539702567900393160315385721) (408046546151576629896168025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (408046546151576629896168025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 408046546151576629896168024999999 rfl
  have hInt7 : (0 : Int) * 408046546151576629896168025000000 < (3408002539702567900393160315385721 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3408002539702567900393160315385720 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G008082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G008082F00LogPositive.lo = N3.frac (2333713849489) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G008082F00LogPositive.hi = N3.frac (2333713849491) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G008082F00LogValue.lo = N3.frac (2333713849489) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G008082F00LogValue.hi = N3.frac (2333713849491) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2333713849489 : Int) * 1099511627776 = (2333713849489 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G008082F00LogPositive.lo = q11EdgeS003G008082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2333713849491 : Int) * 1099511627776 = (2333713849491 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G008082F00LogPositive.hi = q11EdgeS003G008082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G008082F00AtanMagnitude : Rat := ((8314002382725027 : Rat) / 654550700000000)
def q11EdgeS003G008082F00AtanReduced : Rat := ((654550700000000 : Rat) / 8314002382725027)
def q11EdgeS003G008082F00AtanRatio : Rat := ((654550700000000 : Rat) / 8314002382725027)
def q11EdgeS003G008082F00AtanDown : Rat := ((86563134395 : Rat) / 1099511627776)
def q11EdgeS003G008082F00AtanUp : Rat := ((21640783599 : Rat) / 274877906944)
def q11EdgeS003G008082F00AtanIndex : Nat := 0
theorem q11EdgeS003G008082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G008082F00AtanArgument = q11EdgeS003G008082F00AtanMagnitude := by
  have hBridge1 : q11EdgeS003G008082F00AtanArgument = N3.frac (8314002382725027) (654550700000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (654550700000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 654550699999999 rfl
  have hInt5 : (0 : Int) * 654550700000000 ≤ (8314002382725027 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8314002382725027 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G008082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G008082F00AtanMagnitude = N3.frac (8314002382725027) (654550700000000) := rfl
  have hInt8 : (654550700000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (654550700000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8314002382725027 : Int) * 654550700000000 = (8314002382725027 : Int) * 654550700000000 := rfl
  have hBridge11 : q11EdgeS003G008082F00AtanArgument = q11EdgeS003G008082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G008082F00AtanReduced_exact : q11AtanPArg082 q11EdgeS003G008082F00AtanMagnitude = q11EdgeS003G008082F00AtanReduced := by
  have hBridge1 : q11EdgeS003G008082F00AtanMagnitude = N3.frac (8314002382725027) (654550700000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (654550700000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 654550699999999 rfl
  have hInt5 : (1 : Int) * 654550700000000 < (8314002382725027 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7659451682725026 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G008082F00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (654550700000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (8314002382725027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8314002382725027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 654550700000000 * (8314002382725027 : Int) = (654550700000000 : Int) * 1 * (8314002382725027 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G008082F00AtanMagnitude) = N3.frac (654550700000000) (8314002382725027) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G008082F00AtanReduced = N3.frac (654550700000000) (8314002382725027) := rfl
  have hInt14 : (8314002382725027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (8314002382725027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (654550700000000 : Int) * 8314002382725027 = (654550700000000 : Int) * 8314002382725027 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G008082F00AtanMagnitude) = q11EdgeS003G008082F00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G008082F00AtanIndex_exact : atIdx q11EdgeS003G008082F00AtanReduced = q11EdgeS003G008082F00AtanIndex := by
  have hBridge1 : q11EdgeS003G008082F00AtanReduced = N3.frac (654550700000000) (8314002382725027) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8314002382725027 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8314002382725026 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (654550700000000 : Int) * 8 < (1 : Int) * 8314002382725027 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3077596782725026 rfl
  have hBridge13 : q11EdgeS003G008082F00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS003G008082F00AtanIndex]
theorem q11EdgeS003G008082F00AtanRatio_exact : (q11EdgeS003G008082F00AtanReduced - (q11EdgeS003G008082F00AtanIndex : Rat) / 4) / (1 + q11EdgeS003G008082F00AtanReduced * ((q11EdgeS003G008082F00AtanIndex : Rat) / 4)) = q11EdgeS003G008082F00AtanRatio := by
  have hBridge1 : q11EdgeS003G008082F00AtanReduced = N3.frac (654550700000000) (8314002382725027) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS003G008082F00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS003G008082F00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS003G008082F00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G008082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (8314002382725027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8314002382725027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((654550700000000 : Int) * 1 - (0 : Int) * 8314002382725027) * (8314002382725027 : Int) = (654550700000000 : Int) * 8314002382725027 * 1 := rfl
  have hBridge16 : (q11EdgeS003G008082F00AtanReduced - ((q11EdgeS003G008082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (654550700000000) (8314002382725027) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (8314002382725027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (654550700000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 8314002382725027 * 1 := rfl
  have hBridge22 : (q11EdgeS003G008082F00AtanReduced * ((q11EdgeS003G008082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G008082F00AtanReduced * ((q11EdgeS003G008082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (8314002382725027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8314002382725027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (654550700000000 : Int) * 1 * (8314002382725027 : Int) = (654550700000000 : Int) * 8314002382725027 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G008082F00AtanReduced - ((q11EdgeS003G008082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G008082F00AtanReduced * ((q11EdgeS003G008082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (654550700000000) (8314002382725027) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G008082F00AtanRatio = N3.frac (654550700000000) (8314002382725027) := rfl
  have hInt35 : (8314002382725027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (8314002382725027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (654550700000000 : Int) * 8314002382725027 = (654550700000000 : Int) * 8314002382725027 := rfl
  have hBridge38 : ((q11EdgeS003G008082F00AtanReduced - ((q11EdgeS003G008082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G008082F00AtanReduced * ((q11EdgeS003G008082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G008082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G008082F00AtanDown_exact : rdn q11EdgeS003G008082F00AtanRatio = q11EdgeS003G008082F00AtanDown := by
  have hBridge1 : q11EdgeS003G008082F00AtanRatio = N3.frac (654550700000000) (8314002382725027) := rfl
  have hInt2 : 0 < (8314002382725027 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (86563134395 : Int) * 8314002382725027 ≤ (654550700000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2743504668996335 rfl
  have hInt4 : (654550700000000 : Int) * 1099511627776 < ((86563134395 : Int)+1) * 8314002382725027 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5570497713728691 rfl
  have hBridge5 : (rdn q11EdgeS003G008082F00AtanRatio) = N3.frac (86563134395) 1099511627776 := root129_rdn_cert (86563134395 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G008082F00AtanDown = N3.frac (86563134395) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (86563134395 : Int) * 1099511627776 = (86563134395 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G008082F00AtanRatio) = q11EdgeS003G008082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G008082F00AtanUp_exact : rup q11EdgeS003G008082F00AtanRatio = q11EdgeS003G008082F00AtanUp := by
  have hBridge1 : q11EdgeS003G008082F00AtanRatio = N3.frac (654550700000000) (8314002382725027) := rfl
  have hInt2 : 0 < (8314002382725027 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((86563134396 : Int)-1) * 8314002382725027 < (654550700000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2743504668996334 rfl
  have hInt4 : (654550700000000 : Int) * 1099511627776 ≤ (86563134396 : Int) * 8314002382725027 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5570497713728692 rfl
  have hBridge5 : (rup q11EdgeS003G008082F00AtanRatio) = N3.frac (86563134396) 1099511627776 := root129_rup_cert (86563134396 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G008082F00AtanUp = N3.frac (21640783599) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (86563134396 : Int) * 274877906944 = (21640783599 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G008082F00AtanRatio) = q11EdgeS003G008082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G008082F00AtanH0 : Rat := ((1785815624053431310845393222020752823652491124938445063030994369761238860139227702416861535684465909275940619016503908628793 : Rat) / (693 * 2 ^ 400))
def q11EdgeS003G008082F00AtanH1 : Rat := ((491586123779958449548609215676753025114293119541580899383462245347908665292152037073665222180816991 : Rat) / (693 * 2 ^ 320))
def q11EdgeS003G008082F00AtanH2 : Rat := ((1219030128321839800633006822824568272507100113469957530149933620015342934893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS003G008082F00AtanH3 : Rat := ((143994679945067512395574021197984488254055717973199 : Rat) / (693 * 2 ^ 160))
def q11EdgeS003G008082F00AtanH4 : Rat := ((13230745429634339433623711 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G008082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G008082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G008082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G008082F00AtanP1 : Rat := ((7493176236286832016025 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G008082F00AtanP2 : Rat := ((56147690108053693388487274969216965856800625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G008082F00AtanP3 : Rat := ((420724537240065162659483155751301218690680844372287214725230015625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G008082F00AtanP4 : Rat := ((3152563104470030571139266822725926122119523539784924291816875240155128479313561000390625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G008082F00AtanP5 : Rat := ((23622710937809474480755433160426392443160521415601748537430292942831031409968794416127819177051358781259765625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G008082F00AtanP6 : Rat := ((177009136235866977877112761048254290440677639197845659361047664007246217222246298630749917380703023319885895578374013063437744140625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G008082F00AtanH6_exact : hsum (-q11EdgeS003G008082F00AtanDown ^ 2) 6 0 = q11EdgeS003G008082F00AtanH6 := by
  have hBridge1 : q11EdgeS003G008082F00AtanDown = N3.frac (86563134395) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (86563134395 : Int) * (86563134395 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7493176236286832016025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G008082F00AtanDown * q11EdgeS003G008082F00AtanDown) = N3.frac (7493176236286832016025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082F00AtanDown ^ 2) = (q11EdgeS003G008082F00AtanDown * q11EdgeS003G008082F00AtanDown) := pow_two q11EdgeS003G008082F00AtanDown
  have hBridge8 : (q11EdgeS003G008082F00AtanDown ^ 2) = N3.frac (7493176236286832016025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G008082F00AtanDown ^ 2)) = N3.frac (-7493176236286832016025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7493176236286832016025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G008082F00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G008082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G008082F00AtanH5_exact : hsum (-q11EdgeS003G008082F00AtanDown ^ 2) 5 1 = q11EdgeS003G008082F00AtanH5 := by
  have hBridge1 : q11EdgeS003G008082F00AtanDown = N3.frac (86563134395) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (86563134395 : Int) * (86563134395 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7493176236286832016025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G008082F00AtanDown * q11EdgeS003G008082F00AtanDown) = N3.frac (7493176236286832016025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082F00AtanDown ^ 2) = (q11EdgeS003G008082F00AtanDown * q11EdgeS003G008082F00AtanDown) := pow_two q11EdgeS003G008082F00AtanDown
  have hBridge8 : (q11EdgeS003G008082F00AtanDown ^ 2) = N3.frac (7493176236286832016025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G008082F00AtanDown ^ 2)) = N3.frac (-7493176236286832016025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7493176236286832016025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G008082F00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G008082F00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-7493176236286832016025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G008082F00AtanDown ^ 2)) * q11EdgeS003G008082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G008082F00AtanDown ^ 2)) * q11EdgeS003G008082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G008082F00AtanDown ^ 2)) * q11EdgeS003G008082F00AtanH6)) = q11EdgeS003G008082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G008082F00AtanDown ^ 2) 5 0 q11EdgeS003G008082F00AtanH6 q11EdgeS003G008082F00AtanH5 q11EdgeS003G008082F00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_193e3f8522e7fadd : q11EdgeS003G008082F00AtanH4 = N3.frac (13230745429634339433623711) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G008082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G008082F00AtanH4_exact : hsum (-q11EdgeS003G008082F00AtanDown ^ 2) 4 2 = q11EdgeS003G008082F00AtanH4 := by
  have hBridge1 : q11EdgeS003G008082F00AtanDown = N3.frac (86563134395) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (86563134395 : Int) * (86563134395 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7493176236286832016025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G008082F00AtanDown * q11EdgeS003G008082F00AtanDown) = N3.frac (7493176236286832016025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082F00AtanDown ^ 2) = (q11EdgeS003G008082F00AtanDown * q11EdgeS003G008082F00AtanDown) := pow_two q11EdgeS003G008082F00AtanDown
  have hBridge8 : (q11EdgeS003G008082F00AtanDown ^ 2) = N3.frac (7493176236286832016025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G008082F00AtanDown ^ 2)) = N3.frac (-7493176236286832016025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7493176236286832016025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G008082F00AtanH4 = N3.frac (13230745429634339433623711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_193e3f8522e7fadd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G008082F00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-7493176236286832016025 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-7493176236286832016025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G008082F00AtanDown ^ 2)) * q11EdgeS003G008082F00AtanH5) = N3.frac (-7493176236286832016025) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-7493176236286832016025 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13230745429634339433623711 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G008082F00AtanDown ^ 2)) * q11EdgeS003G008082F00AtanH5)) = N3.frac (13230745429634339433623711) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13230745429634339433623711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13230745429634339433623711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G008082F00AtanDown ^ 2)) * q11EdgeS003G008082F00AtanH5)) = q11EdgeS003G008082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G008082F00AtanDown ^ 2) 4 1 q11EdgeS003G008082F00AtanH5 q11EdgeS003G008082F00AtanH4 q11EdgeS003G008082F00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_e870f2273239f2fe : q11EdgeS003G008082F00AtanH3 = N3.frac (143994679945067512395574021197984488254055717973199) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G008082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G008082F00AtanH3_exact : hsum (-q11EdgeS003G008082F00AtanDown ^ 2) 3 3 = q11EdgeS003G008082F00AtanH3 := by
  have hBridge1 : q11EdgeS003G008082F00AtanDown = N3.frac (86563134395) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (86563134395 : Int) * (86563134395 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7493176236286832016025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G008082F00AtanDown * q11EdgeS003G008082F00AtanDown) = N3.frac (7493176236286832016025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082F00AtanDown ^ 2) = (q11EdgeS003G008082F00AtanDown * q11EdgeS003G008082F00AtanDown) := pow_two q11EdgeS003G008082F00AtanDown
  have hBridge8 : (q11EdgeS003G008082F00AtanDown ^ 2) = N3.frac (7493176236286832016025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G008082F00AtanDown ^ 2)) = N3.frac (-7493176236286832016025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7493176236286832016025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G008082F00AtanH3 = N3.frac (143994679945067512395574021197984488254055717973199) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e870f2273239f2fe
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G008082F00AtanH4 = N3.frac (13230745429634339433623711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_193e3f8522e7fadd
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-7493176236286832016025 : Int) * (13230745429634339433623711 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-99140307241696643798682462989647241697371968775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G008082F00AtanDown ^ 2)) * q11EdgeS003G008082F00AtanH4) = N3.frac (-99140307241696643798682462989647241697371968775) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-99140307241696643798682462989647241697371968775 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143994679945067512395574021197984488254055717973199 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G008082F00AtanDown ^ 2)) * q11EdgeS003G008082F00AtanH4)) = N3.frac (143994679945067512395574021197984488254055717973199) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143994679945067512395574021197984488254055717973199 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143994679945067512395574021197984488254055717973199 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G008082F00AtanDown ^ 2)) * q11EdgeS003G008082F00AtanH4)) = q11EdgeS003G008082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G008082F00AtanDown ^ 2) 3 2 q11EdgeS003G008082F00AtanH4 q11EdgeS003G008082F00AtanH3 q11EdgeS003G008082F00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_49bfcb22b14a2b5c : q11EdgeS003G008082F00AtanH2 = N3.frac (1219030128321839800633006822824568272507100113469957530149933620015342934893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G008082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G008082F00AtanH2_exact : hsum (-q11EdgeS003G008082F00AtanDown ^ 2) 2 4 = q11EdgeS003G008082F00AtanH2 := by
  have hBridge1 : q11EdgeS003G008082F00AtanDown = N3.frac (86563134395) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (86563134395 : Int) * (86563134395 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7493176236286832016025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G008082F00AtanDown * q11EdgeS003G008082F00AtanDown) = N3.frac (7493176236286832016025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082F00AtanDown ^ 2) = (q11EdgeS003G008082F00AtanDown * q11EdgeS003G008082F00AtanDown) := pow_two q11EdgeS003G008082F00AtanDown
  have hBridge8 : (q11EdgeS003G008082F00AtanDown ^ 2) = N3.frac (7493176236286832016025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G008082F00AtanDown ^ 2)) = N3.frac (-7493176236286832016025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7493176236286832016025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G008082F00AtanH2 = N3.frac (1219030128321839800633006822824568272507100113469957530149933620015342934893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_49bfcb22b14a2b5c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G008082F00AtanH3 = N3.frac (143994679945067512395574021197984488254055717973199) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e870f2273239f2fe
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-7493176236286832016025 : Int) * (143994679945067512395574021197984488254055717973199 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-1078977513916107953643669038054851792269245412969281565667895496088513975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G008082F00AtanDown ^ 2)) * q11EdgeS003G008082F00AtanH3) = N3.frac (-1078977513916107953643669038054851792269245412969281565667895496088513975) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-1078977513916107953643669038054851792269245412969281565667895496088513975 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1219030128321839800633006822824568272507100113469957530149933620015342934893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G008082F00AtanDown ^ 2)) * q11EdgeS003G008082F00AtanH3)) = N3.frac (1219030128321839800633006822824568272507100113469957530149933620015342934893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1219030128321839800633006822824568272507100113469957530149933620015342934893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1219030128321839800633006822824568272507100113469957530149933620015342934893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G008082F00AtanDown ^ 2)) * q11EdgeS003G008082F00AtanH3)) = q11EdgeS003G008082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G008082F00AtanDown ^ 2) 2 3 q11EdgeS003G008082F00AtanH3 q11EdgeS003G008082F00AtanH2 q11EdgeS003G008082F00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_e4a3dbc2a5f88df4 : q11EdgeS003G008082F00AtanH1 = N3.frac (491586123779958449548609215676753025114293119541580899383462245347908665292152037073665222180816991) (((693 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G008082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G008082F00AtanH1_exact : hsum (-q11EdgeS003G008082F00AtanDown ^ 2) 1 5 = q11EdgeS003G008082F00AtanH1 := by
  have hBridge1 : q11EdgeS003G008082F00AtanDown = N3.frac (86563134395) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (86563134395 : Int) * (86563134395 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7493176236286832016025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G008082F00AtanDown * q11EdgeS003G008082F00AtanDown) = N3.frac (7493176236286832016025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082F00AtanDown ^ 2) = (q11EdgeS003G008082F00AtanDown * q11EdgeS003G008082F00AtanDown) := pow_two q11EdgeS003G008082F00AtanDown
  have hBridge8 : (q11EdgeS003G008082F00AtanDown ^ 2) = N3.frac (7493176236286832016025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G008082F00AtanDown ^ 2)) = N3.frac (-7493176236286832016025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7493176236286832016025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G008082F00AtanH1 = N3.frac (491586123779958449548609215676753025114293119541580899383462245347908665292152037073665222180816991) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e4a3dbc2a5f88df4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G008082F00AtanH2 = N3.frac (1219030128321839800633006822824568272507100113469957530149933620015342934893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_49bfcb22b14a2b5c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-7493176236286832016025 : Int) * (1219030128321839800633006822824568272507100113469957530149933620015342934893 : Int) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (-1826881517771779484640798448413513358931625122805890474304366059024091363175929981639019901532065 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G008082F00AtanDown ^ 2)) * q11EdgeS003G008082F00AtanH2) = N3.frac (-1826881517771779484640798448413513358931625122805890474304366059024091363175929981639019901532065) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 320 : Nat) : Int) + (-1826881517771779484640798448413513358931625122805890474304366059024091363175929981639019901532065 : Int) * 3) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (491586123779958449548609215676753025114293119541580899383462245347908665292152037073665222180816991 : Int) * 3 * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G008082F00AtanDown ^ 2)) * q11EdgeS003G008082F00AtanH2)) = N3.frac (491586123779958449548609215676753025114293119541580899383462245347908665292152037073665222180816991) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (491586123779958449548609215676753025114293119541580899383462245347908665292152037073665222180816991 : Int) * ((693 * 2 ^ 320 : Nat) : Int) = (491586123779958449548609215676753025114293119541580899383462245347908665292152037073665222180816991 : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G008082F00AtanDown ^ 2)) * q11EdgeS003G008082F00AtanH2)) = q11EdgeS003G008082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G008082F00AtanDown ^ 2) 1 4 q11EdgeS003G008082F00AtanH2 q11EdgeS003G008082F00AtanH1 q11EdgeS003G008082F00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_d13c0857040f8fe7 : q11EdgeS003G008082F00AtanH0 = N3.frac (1785815624053431310845393222020752823652491124938445063030994369761238860139227702416861535684465909275940619016503908628793) (((693 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G008082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G008082F00AtanH0_exact : hsum (-q11EdgeS003G008082F00AtanDown ^ 2) 0 6 = q11EdgeS003G008082F00AtanH0 := by
  have hBridge1 : q11EdgeS003G008082F00AtanDown = N3.frac (86563134395) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (86563134395 : Int) * (86563134395 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7493176236286832016025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G008082F00AtanDown * q11EdgeS003G008082F00AtanDown) = N3.frac (7493176236286832016025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082F00AtanDown ^ 2) = (q11EdgeS003G008082F00AtanDown * q11EdgeS003G008082F00AtanDown) := pow_two q11EdgeS003G008082F00AtanDown
  have hBridge8 : (q11EdgeS003G008082F00AtanDown ^ 2) = N3.frac (7493176236286832016025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G008082F00AtanDown ^ 2)) = N3.frac (-7493176236286832016025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7493176236286832016025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G008082F00AtanH0 = N3.frac (1785815624053431310845393222020752823652491124938445063030994369761238860139227702416861535684465909275940619016503908628793) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d13c0857040f8fe7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G008082F00AtanH1 = N3.frac (491586123779958449548609215676753025114293119541580899383462245347908665292152037073665222180816991) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e4a3dbc2a5f88df4
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-7493176236286832016025 : Int) * (491586123779958449548609215676753025114293119541580899383462245347908665292152037073665222180816991 : Int) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (-3683541460796341786158764177334405257994989492206831360652564321429941918443245461482694138669607909140279160610104280775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G008082F00AtanDown ^ 2)) * q11EdgeS003G008082F00AtanH1) = N3.frac (-3683541460796341786158764177334405257994989492206831360652564321429941918443245461482694138669607909140279160610104280775) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 400 : Nat) : Int) + (-3683541460796341786158764177334405257994989492206831360652564321429941918443245461482694138669607909140279160610104280775 : Int) * 1) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (1785815624053431310845393222020752823652491124938445063030994369761238860139227702416861535684465909275940619016503908628793 : Int) * 1 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G008082F00AtanDown ^ 2)) * q11EdgeS003G008082F00AtanH1)) = N3.frac (1785815624053431310845393222020752823652491124938445063030994369761238860139227702416861535684465909275940619016503908628793) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1785815624053431310845393222020752823652491124938445063030994369761238860139227702416861535684465909275940619016503908628793 : Int) * ((693 * 2 ^ 400 : Nat) : Int) = (1785815624053431310845393222020752823652491124938445063030994369761238860139227702416861535684465909275940619016503908628793 : Int) * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G008082F00AtanDown ^ 2)) * q11EdgeS003G008082F00AtanH1)) = q11EdgeS003G008082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G008082F00AtanDown ^ 2) 0 5 q11EdgeS003G008082F00AtanH1 q11EdgeS003G008082F00AtanH0 q11EdgeS003G008082F00AtanH1_exact hBridge33
theorem q11EdgeS003G008082F00AtanP0_exact : (q11EdgeS003G008082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G008082F00AtanP0 := by
  have hBridge1 : q11EdgeS003G008082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G008082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_2706422ed0f9d915 : q11EdgeS003G008082F00AtanP1 = N3.frac (7493176236286832016025) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G008082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G008082F00AtanP1_exact : (q11EdgeS003G008082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G008082F00AtanP1 := by
  have hBridge1 : q11EdgeS003G008082F00AtanP1 = N3.frac (7493176236286832016025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_2706422ed0f9d915
  have hBridge2 : q11EdgeS003G008082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G008082F00AtanDown = N3.frac (86563134395) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (86563134395 : Int) * (86563134395 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7493176236286832016025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G008082F00AtanDown * q11EdgeS003G008082F00AtanDown) = N3.frac (7493176236286832016025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G008082F00AtanDown ^ 2) = (q11EdgeS003G008082F00AtanDown * q11EdgeS003G008082F00AtanDown) := pow_two q11EdgeS003G008082F00AtanDown
  have hBridge10 : (q11EdgeS003G008082F00AtanDown ^ 2) = N3.frac (7493176236286832016025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (7493176236286832016025 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7493176236286832016025 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G008082F00AtanP0 * (q11EdgeS003G008082F00AtanDown ^ 2)) = N3.frac (7493176236286832016025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7493176236286832016025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (7493176236286832016025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G008082F00AtanP0 * (q11EdgeS003G008082F00AtanDown ^ 2)) = q11EdgeS003G008082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G008082F00AtanDown ^ 2) 0 q11EdgeS003G008082F00AtanP0 q11EdgeS003G008082F00AtanP1 q11EdgeS003G008082F00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_aa156879f9f2f16a : q11EdgeS003G008082F00AtanP2 = N3.frac (56147690108053693388487274969216965856800625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G008082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G008082F00AtanP2_exact : (q11EdgeS003G008082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G008082F00AtanP2 := by
  have hBridge1 : q11EdgeS003G008082F00AtanP2 = N3.frac (56147690108053693388487274969216965856800625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_aa156879f9f2f16a
  have hBridge2 : q11EdgeS003G008082F00AtanP1 = N3.frac (7493176236286832016025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_2706422ed0f9d915
  have hBridge3 : q11EdgeS003G008082F00AtanDown = N3.frac (86563134395) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (86563134395 : Int) * (86563134395 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7493176236286832016025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G008082F00AtanDown * q11EdgeS003G008082F00AtanDown) = N3.frac (7493176236286832016025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G008082F00AtanDown ^ 2) = (q11EdgeS003G008082F00AtanDown * q11EdgeS003G008082F00AtanDown) := pow_two q11EdgeS003G008082F00AtanDown
  have hBridge10 : (q11EdgeS003G008082F00AtanDown ^ 2) = N3.frac (7493176236286832016025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7493176236286832016025 : Int) * (7493176236286832016025 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (56147690108053693388487274969216965856800625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G008082F00AtanP1 * (q11EdgeS003G008082F00AtanDown ^ 2)) = N3.frac (56147690108053693388487274969216965856800625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (56147690108053693388487274969216965856800625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (56147690108053693388487274969216965856800625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G008082F00AtanP1 * (q11EdgeS003G008082F00AtanDown ^ 2)) = q11EdgeS003G008082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G008082F00AtanDown ^ 2) 1 q11EdgeS003G008082F00AtanP1 q11EdgeS003G008082F00AtanP2 q11EdgeS003G008082F00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_1015d8ee7e811143 : q11EdgeS003G008082F00AtanP3 = N3.frac (420724537240065162659483155751301218690680844372287214725230015625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G008082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G008082F00AtanP3_exact : (q11EdgeS003G008082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G008082F00AtanP3 := by
  have hBridge1 : q11EdgeS003G008082F00AtanP3 = N3.frac (420724537240065162659483155751301218690680844372287214725230015625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1015d8ee7e811143
  have hBridge2 : q11EdgeS003G008082F00AtanP2 = N3.frac (56147690108053693388487274969216965856800625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_aa156879f9f2f16a
  have hBridge3 : q11EdgeS003G008082F00AtanDown = N3.frac (86563134395) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (86563134395 : Int) * (86563134395 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7493176236286832016025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G008082F00AtanDown * q11EdgeS003G008082F00AtanDown) = N3.frac (7493176236286832016025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G008082F00AtanDown ^ 2) = (q11EdgeS003G008082F00AtanDown * q11EdgeS003G008082F00AtanDown) := pow_two q11EdgeS003G008082F00AtanDown
  have hBridge10 : (q11EdgeS003G008082F00AtanDown ^ 2) = N3.frac (7493176236286832016025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (56147690108053693388487274969216965856800625 : Int) * (7493176236286832016025 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (420724537240065162659483155751301218690680844372287214725230015625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G008082F00AtanP2 * (q11EdgeS003G008082F00AtanDown ^ 2)) = N3.frac (420724537240065162659483155751301218690680844372287214725230015625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (420724537240065162659483155751301218690680844372287214725230015625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (420724537240065162659483155751301218690680844372287214725230015625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G008082F00AtanP2 * (q11EdgeS003G008082F00AtanDown ^ 2)) = q11EdgeS003G008082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G008082F00AtanDown ^ 2) 2 q11EdgeS003G008082F00AtanP2 q11EdgeS003G008082F00AtanP3 q11EdgeS003G008082F00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_3c20361a950f056e : q11EdgeS003G008082F00AtanP4 = N3.frac (3152563104470030571139266822725926122119523539784924291816875240155128479313561000390625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G008082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G008082F00AtanP4_exact : (q11EdgeS003G008082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G008082F00AtanP4 := by
  have hBridge1 : q11EdgeS003G008082F00AtanP4 = N3.frac (3152563104470030571139266822725926122119523539784924291816875240155128479313561000390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_3c20361a950f056e
  have hBridge2 : q11EdgeS003G008082F00AtanP3 = N3.frac (420724537240065162659483155751301218690680844372287214725230015625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1015d8ee7e811143
  have hBridge3 : q11EdgeS003G008082F00AtanDown = N3.frac (86563134395) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (86563134395 : Int) * (86563134395 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7493176236286832016025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G008082F00AtanDown * q11EdgeS003G008082F00AtanDown) = N3.frac (7493176236286832016025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G008082F00AtanDown ^ 2) = (q11EdgeS003G008082F00AtanDown * q11EdgeS003G008082F00AtanDown) := pow_two q11EdgeS003G008082F00AtanDown
  have hBridge10 : (q11EdgeS003G008082F00AtanDown ^ 2) = N3.frac (7493176236286832016025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (420724537240065162659483155751301218690680844372287214725230015625 : Int) * (7493176236286832016025 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (3152563104470030571139266822725926122119523539784924291816875240155128479313561000390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G008082F00AtanP3 * (q11EdgeS003G008082F00AtanDown ^ 2)) = N3.frac (3152563104470030571139266822725926122119523539784924291816875240155128479313561000390625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3152563104470030571139266822725926122119523539784924291816875240155128479313561000390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (3152563104470030571139266822725926122119523539784924291816875240155128479313561000390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G008082F00AtanP3 * (q11EdgeS003G008082F00AtanDown ^ 2)) = q11EdgeS003G008082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G008082F00AtanDown ^ 2) 3 q11EdgeS003G008082F00AtanP3 q11EdgeS003G008082F00AtanP4 q11EdgeS003G008082F00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_8793b642f5afad88 : q11EdgeS003G008082F00AtanP5 = N3.frac (23622710937809474480755433160426392443160521415601748537430292942831031409968794416127819177051358781259765625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G008082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G008082F00AtanP5_exact : (q11EdgeS003G008082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G008082F00AtanP5 := by
  have hBridge1 : q11EdgeS003G008082F00AtanP5 = N3.frac (23622710937809474480755433160426392443160521415601748537430292942831031409968794416127819177051358781259765625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8793b642f5afad88
  have hBridge2 : q11EdgeS003G008082F00AtanP4 = N3.frac (3152563104470030571139266822725926122119523539784924291816875240155128479313561000390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_3c20361a950f056e
  have hBridge3 : q11EdgeS003G008082F00AtanDown = N3.frac (86563134395) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (86563134395 : Int) * (86563134395 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7493176236286832016025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G008082F00AtanDown * q11EdgeS003G008082F00AtanDown) = N3.frac (7493176236286832016025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G008082F00AtanDown ^ 2) = (q11EdgeS003G008082F00AtanDown * q11EdgeS003G008082F00AtanDown) := pow_two q11EdgeS003G008082F00AtanDown
  have hBridge10 : (q11EdgeS003G008082F00AtanDown ^ 2) = N3.frac (7493176236286832016025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3152563104470030571139266822725926122119523539784924291816875240155128479313561000390625 : Int) * (7493176236286832016025 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (23622710937809474480755433160426392443160521415601748537430292942831031409968794416127819177051358781259765625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G008082F00AtanP4 * (q11EdgeS003G008082F00AtanDown ^ 2)) = N3.frac (23622710937809474480755433160426392443160521415601748537430292942831031409968794416127819177051358781259765625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (23622710937809474480755433160426392443160521415601748537430292942831031409968794416127819177051358781259765625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (23622710937809474480755433160426392443160521415601748537430292942831031409968794416127819177051358781259765625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G008082F00AtanP4 * (q11EdgeS003G008082F00AtanDown ^ 2)) = q11EdgeS003G008082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G008082F00AtanDown ^ 2) 4 q11EdgeS003G008082F00AtanP4 q11EdgeS003G008082F00AtanP5 q11EdgeS003G008082F00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_4c939753a6bf2637 : q11EdgeS003G008082F00AtanP6 = N3.frac (177009136235866977877112761048254290440677639197845659361047664007246217222246298630749917380703023319885895578374013063437744140625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G008082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G008082F00AtanP6_exact : (q11EdgeS003G008082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G008082F00AtanP6 := by
  have hBridge1 : q11EdgeS003G008082F00AtanP6 = N3.frac (177009136235866977877112761048254290440677639197845659361047664007246217222246298630749917380703023319885895578374013063437744140625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_4c939753a6bf2637
  have hBridge2 : q11EdgeS003G008082F00AtanP5 = N3.frac (23622710937809474480755433160426392443160521415601748537430292942831031409968794416127819177051358781259765625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8793b642f5afad88
  have hBridge3 : q11EdgeS003G008082F00AtanDown = N3.frac (86563134395) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (86563134395 : Int) * (86563134395 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7493176236286832016025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G008082F00AtanDown * q11EdgeS003G008082F00AtanDown) = N3.frac (7493176236286832016025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G008082F00AtanDown ^ 2) = (q11EdgeS003G008082F00AtanDown * q11EdgeS003G008082F00AtanDown) := pow_two q11EdgeS003G008082F00AtanDown
  have hBridge10 : (q11EdgeS003G008082F00AtanDown ^ 2) = N3.frac (7493176236286832016025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (23622710937809474480755433160426392443160521415601748537430292942831031409968794416127819177051358781259765625 : Int) * (7493176236286832016025 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (177009136235866977877112761048254290440677639197845659361047664007246217222246298630749917380703023319885895578374013063437744140625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G008082F00AtanP5 * (q11EdgeS003G008082F00AtanDown ^ 2)) = N3.frac (177009136235866977877112761048254290440677639197845659361047664007246217222246298630749917380703023319885895578374013063437744140625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (177009136235866977877112761048254290440677639197845659361047664007246217222246298630749917380703023319885895578374013063437744140625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (177009136235866977877112761048254290440677639197845659361047664007246217222246298630749917380703023319885895578374013063437744140625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G008082F00AtanP5 * (q11EdgeS003G008082F00AtanDown ^ 2)) = q11EdgeS003G008082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G008082F00AtanDown ^ 2) 5 q11EdgeS003G008082F00AtanP5 q11EdgeS003G008082F00AtanP6 q11EdgeS003G008082F00AtanP5_exact hBridge19
def q11EdgeS003G008082F00AtanSeries : QI := ⟨((2429475911074167442203126568447699965834274903746744374765425199138439126882130512138399297192241979690929655680292439288042845079513411945560690377173782513305 : Rat) / (9009 * 2 ^ 520)), ((2429475911102312511830313034169845467416650195721545338147461785881784024465047185774584162496431797938103570114342809943686649141342965542545368655775006177639 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS003G008082F00AtanShifted : QI := ⟨((2429475911074167442203126568447699965834274903746744374765425199138439126882130512138399297192241979690929655680292439288042845079513411945560690377173782513305 : Rat) / (9009 * 2 ^ 520)), ((2429475911102312511830313034169845467416650195721545338147461785881784024465047185774584162496431797938103570114342809943686649141342965542545368655775006177639 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS003G008082F00AtanPositive : QI := ⟨((4400581717817504458032260710687192023976309174430982809694291753393587912146349740447698499482563243961990710151739769239894330074163924961533844085380676380420559538470218057 : Rat) / (859165191650390625 * 2 ^ 520)), ((4400581717820188581050697034904267100927150615845063586110878385482327545102473424081091907461790646332548901827006796224120553088532380964925659104351627629982126706914530999 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS003G008082F00AtanValue : QI := ⟨((820361937549 : Rat) / 549755813888), ((410180968775 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_c2fc64740a809a5d : q11EdgeS003G008082F00AtanSeries.lo = N3.frac (2429475911074167442203126568447699965834274903746744374765425199138439126882130512138399297192241979690929655680292439288042845079513411945560690377173782513305) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G008082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ab52505540181a63 : q11EdgeS003G008082F00AtanSeries.hi = N3.frac (2429475911102312511830313034169845467416650195721545338147461785881784024465047185774584162496431797938103570114342809943686649141342965542545368655775006177639) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G008082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G008082F00AtanSeries_exact : atser q11EdgeS003G008082F00AtanRatio = q11EdgeS003G008082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G008082F00AtanRatio q11EdgeS003G008082F00AtanDown q11EdgeS003G008082F00AtanUp q11EdgeS003G008082F00AtanH0 q11EdgeS003G008082F00AtanP6 q11EdgeS003G008082F00AtanSeries
    q11EdgeS003G008082F00AtanDown_exact q11EdgeS003G008082F00AtanUp_exact q11EdgeS003G008082F00AtanH0_exact q11EdgeS003G008082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G008082F00AtanDown = N3.frac (86563134395) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G008082F00AtanUp = N3.frac (21640783599) (274877906944) := rfl
  have hBridge6 : q11EdgeS003G008082F00AtanH0 = N3.frac (1785815624053431310845393222020752823652491124938445063030994369761238860139227702416861535684465909275940619016503908628793) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d13c0857040f8fe7
  have hBridge7 : q11EdgeS003G008082F00AtanP6 = N3.frac (177009136235866977877112761048254290440677639197845659361047664007246217222246298630749917380703023319885895578374013063437744140625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_4c939753a6bf2637
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (86563134395 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 86563134395 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G008082F00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (86563134395 : Int) * (1785815624053431310845393222020752823652491124938445063030994369761238860139227702416861535684465909275940619016503908628793 : Int) * (((693 * 2 ^ 440 : Nat) : Int) : Int) = (154585797869627969221610794544404500152906324024591356093476211680130443511928576015817851427560510818449124943965120565677008625635235 : Int) * 1099511627776 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G008082F00AtanDown * q11EdgeS003G008082F00AtanH0) = N3.frac (154585797869627969221610794544404500152906324024591356093476211680130443511928576015817851427560510818449124943965120565677008625635235) (((693 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (86563134395 : Int) * (177009136235866977877112761048254290440677639197845659361047664007246217222246298630749917380703023319885895578374013063437744140625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (15322465649128217625319003729189557223551742256754433805737758767460058555264669932164909577860942187222101855015725948385847106760545654296875 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G008082F00AtanDown * q11EdgeS003G008082F00AtanP6) = N3.frac (15322465649128217625319003729189557223551742256754433805737758767460058555264669932164909577860942187222101855015725948385847106760545654296875) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (15322465649128217625319003729189557223551742256754433805737758767460058555264669932164909577860942187222101855015725948385847106760545654296875 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (15322465649128217625319003729189557223551742256754433805737758767460058555264669932164909577860942187222101855015725948385847106760545654296875 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G008082F00AtanDown * q11EdgeS003G008082F00AtanP6) / (13 : Rat)) = N3.frac (15322465649128217625319003729189557223551742256754433805737758767460058555264669932164909577860942187222101855015725948385847106760545654296875) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((154585797869627969221610794544404500152906324024591356093476211680130443511928576015817851427560510818449124943965120565677008625635235 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (15322465649128217625319003729189557223551742256754433805737758767460058555264669932164909577860942187222101855015725948385847106760545654296875 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (2429475911074167442203126568447699965834274903746744374765425199138439126882130512138399297192241979690929655680292439288042845079513411945560690377173782513305 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G008082F00AtanDown * q11EdgeS003G008082F00AtanH0) - ((q11EdgeS003G008082F00AtanDown * q11EdgeS003G008082F00AtanP6) / (13 : Rat))) = N3.frac (2429475911074167442203126568447699965834274903746744374765425199138439126882130512138399297192241979690929655680292439288042845079513411945560690377173782513305) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((154585797869627969221610794544404500152906324024591356093476211680130443511928576015817851427560510818449124943965120565677008625635235 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (15322465649128217625319003729189557223551742256754433805737758767460058555264669932164909577860942187222101855015725948385847106760545654296875 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (2429475911074188679140516260157328657973443560473056217480193060783693879415782211779556894024767960255604570946163929121213896875677874729650660493450637982055 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G008082F00AtanDown * q11EdgeS003G008082F00AtanH0) + ((q11EdgeS003G008082F00AtanDown * q11EdgeS003G008082F00AtanP6) / (13 : Rat))) = N3.frac (2429475911074188679140516260157328657973443560473056217480193060783693879415782211779556894024767960255604570946163929121213896875677874729650660493450637982055) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((21640783599 : Int) * 1099511627776 - (86563134395 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS003G008082F00AtanUp - q11EdgeS003G008082F00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((2429475911074188679140516260157328657973443560473056217480193060783693879415782211779556894024767960255604570946163929121213896875677874729650660493450637982055 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 520 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (2429475911102312511830313034169845467416650195721545338147461785881784024465047185774584162496431797938103570114342809943686649141342965542545368655775006177639 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G008082F00AtanDown * q11EdgeS003G008082F00AtanH0) + ((q11EdgeS003G008082F00AtanDown * q11EdgeS003G008082F00AtanP6) / (13 : Rat))) + (q11EdgeS003G008082F00AtanUp - q11EdgeS003G008082F00AtanDown)) = N3.frac (2429475911102312511830313034169845467416650195721545338147461785881784024465047185774584162496431797938103570114342809943686649141342965542545368655775006177639) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G008082F00AtanSeries.lo = N3.frac (2429475911074167442203126568447699965834274903746744374765425199138439126882130512138399297192241979690929655680292439288042845079513411945560690377173782513305) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c2fc64740a809a5d
  have hBridge52 : q11EdgeS003G008082F00AtanSeries.hi = N3.frac (2429475911102312511830313034169845467416650195721545338147461785881784024465047185774584162496431797938103570114342809943686649141342965542545368655775006177639) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ab52505540181a63
  have hInt53 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (2429475911074167442203126568447699965834274903746744374765425199138439126882130512138399297192241979690929655680292439288042845079513411945560690377173782513305 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (2429475911074167442203126568447699965834274903746744374765425199138439126882130512138399297192241979690929655680292439288042845079513411945560690377173782513305 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G008082F00AtanDown * q11EdgeS003G008082F00AtanH0) - ((q11EdgeS003G008082F00AtanDown * q11EdgeS003G008082F00AtanP6) / (13 : Rat))) = q11EdgeS003G008082F00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (2429475911102312511830313034169845467416650195721545338147461785881784024465047185774584162496431797938103570114342809943686649141342965542545368655775006177639 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (2429475911102312511830313034169845467416650195721545338147461785881784024465047185774584162496431797938103570114342809943686649141342965542545368655775006177639 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G008082F00AtanDown * q11EdgeS003G008082F00AtanH0) + ((q11EdgeS003G008082F00AtanDown * q11EdgeS003G008082F00AtanP6) / (13 : Rat))) + (q11EdgeS003G008082F00AtanUp - q11EdgeS003G008082F00AtanDown)) = q11EdgeS003G008082F00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_0a6bfc024886a0a1 : q11EdgeS003G008082F00AtanShifted.lo = N3.frac (2429475911074167442203126568447699965834274903746744374765425199138439126882130512138399297192241979690929655680292439288042845079513411945560690377173782513305) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G008082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_39460548fead93e4 : q11EdgeS003G008082F00AtanShifted.hi = N3.frac (2429475911102312511830313034169845467416650195721545338147461785881784024465047185774584162496431797938103570114342809943686649141342965542545368655775006177639) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G008082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G008082F00AtanShifted_exact : atanS q11EdgeS003G008082F00AtanReduced = q11EdgeS003G008082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G008082F00AtanReduced q11EdgeS003G008082F00AtanRatio q11EdgeS003G008082F00AtanIndex q11EdgeS003G008082F00AtanSeries q11EdgeS003G008082F00AtanShifted
    q11EdgeS003G008082F00AtanIndex_exact q11EdgeS003G008082F00AtanRatio_exact q11EdgeS003G008082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G008082F00AtanSeries.lo = N3.frac (2429475911074167442203126568447699965834274903746744374765425199138439126882130512138399297192241979690929655680292439288042845079513411945560690377173782513305) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c2fc64740a809a5d
  have hBridge5 : q11EdgeS003G008082F00AtanSeries.hi = N3.frac (2429475911102312511830313034169845467416650195721545338147461785881784024465047185774584162496431797938103570114342809943686649141342965542545368655775006177639) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ab52505540181a63
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt8 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt9 : ((0 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (2429475911074167442203126568447699965834274903746744374765425199138439126882130512138399297192241979690929655680292439288042845079513411945560690377173782513305 : Int) * 1) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (2429475911074167442203126568447699965834274903746744374765425199138439126882130512138399297192241979690929655680292439288042845079513411945560690377173782513305 : Int) * 1 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS003G008082F00AtanSeries.lo) = N3.frac (2429475911074167442203126568447699965834274903746744374765425199138439126882130512138399297192241979690929655680292439288042845079513411945560690377173782513305) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt13 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt14 : ((0 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (2429475911102312511830313034169845467416650195721545338147461785881784024465047185774584162496431797938103570114342809943686649141342965542545368655775006177639 : Int) * 1) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (2429475911102312511830313034169845467416650195721545338147461785881784024465047185774584162496431797938103570114342809943686649141342965542545368655775006177639 : Int) * 1 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS003G008082F00AtanSeries.hi) = N3.frac (2429475911102312511830313034169845467416650195721545338147461785881784024465047185774584162496431797938103570114342809943686649141342965542545368655775006177639) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS003G008082F00AtanShifted.lo = N3.frac (2429475911074167442203126568447699965834274903746744374765425199138439126882130512138399297192241979690929655680292439288042845079513411945560690377173782513305) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0a6bfc024886a0a1
  have hBridge17 : q11EdgeS003G008082F00AtanShifted.hi = N3.frac (2429475911102312511830313034169845467416650195721545338147461785881784024465047185774584162496431797938103570114342809943686649141342965542545368655775006177639) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_39460548fead93e4
  have hInt18 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt19 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt20 : (2429475911074167442203126568447699965834274903746744374765425199138439126882130512138399297192241979690929655680292439288042845079513411945560690377173782513305 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (2429475911074167442203126568447699965834274903746744374765425199138439126882130512138399297192241979690929655680292439288042845079513411945560690377173782513305 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS003G008082F00AtanSeries.lo) = q11EdgeS003G008082F00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt23 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt24 : (2429475911102312511830313034169845467416650195721545338147461785881784024465047185774584162496431797938103570114342809943686649141342965542545368655775006177639 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (2429475911102312511830313034169845467416650195721545338147461785881784024465047185774584162496431797938103570114342809943686649141342965542545368655775006177639 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS003G008082F00AtanSeries.hi) = q11EdgeS003G008082F00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS003G008082F00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_972537a563cbd795 : q11EdgeS003G008082F00AtanPositive.lo = N3.frac (4400581717817504458032260710687192023976309174430982809694291753393587912146349740447698499482563243961990710151739769239894330074163924961533844085380676380420559538470218057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G008082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_504c7fdd1b850c66 : q11EdgeS003G008082F00AtanPositive.hi = N3.frac (4400581717820188581050697034904267100927150615845063586110878385482327545102473424081091907461790646332548901827006796224120553088532380964925659104351627629982126706914530999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G008082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G008082F00AtanPositive_exact : atanP q11EdgeS003G008082F00AtanMagnitude = q11EdgeS003G008082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G008082F00AtanMagnitude q11EdgeS003G008082F00AtanReduced q11EdgeS003G008082F00AtanShifted q11EdgeS003G008082F00AtanPositive
    q11EdgeS003G008082F00AtanReduced_exact q11EdgeS003G008082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G008082F00AtanMagnitude = N3.frac (8314002382725027) (654550700000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (654550700000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 654550699999999 rfl
  have hInt7 : (1 : Int) * 654550700000000 < (8314002382725027 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7659451682725026 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G008082F00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G008082F00AtanShifted.lo = N3.frac (2429475911074167442203126568447699965834274903746744374765425199138439126882130512138399297192241979690929655680292439288042845079513411945560690377173782513305) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0a6bfc024886a0a1
  have hBridge24 : q11EdgeS003G008082F00AtanShifted.hi = N3.frac (2429475911102312511830313034169845467416650195721545338147461785881784024465047185774584162496431797938103570114342809943686649141342965542545368655775006177639) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_39460548fead93e4
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) - (2429475911102312511830313034169845467416650195721545338147461785881784024465047185774584162496431797938103570114342809943686649141342965542545368655775006177639 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4400581717817504458032260710687192023976309174430982809694291753393587912146349740447698499482563243961990710151739769239894330074163924961533844085380676380420559538470218057 : Int) * 100000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G008082F00AtanShifted.hi) = N3.frac (4400581717817504458032260710687192023976309174430982809694291753393587912146349740447698499482563243961990710151739769239894330074163924961533844085380676380420559538470218057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) - (2429475911074167442203126568447699965834274903746744374765425199138439126882130512138399297192241979690929655680292439288042845079513411945560690377173782513305 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4400581717820188581050697034904267100927150615845063586110878385482327545102473424081091907461790646332548901827006796224120553088532380964925659104351627629982126706914530999 : Int) * 200000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G008082F00AtanShifted.lo) = N3.frac (4400581717820188581050697034904267100927150615845063586110878385482327545102473424081091907461790646332548901827006796224120553088532380964925659104351627629982126706914530999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G008082F00AtanPositive.lo = N3.frac (4400581717817504458032260710687192023976309174430982809694291753393587912146349740447698499482563243961990710151739769239894330074163924961533844085380676380420559538470218057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_972537a563cbd795
  have hBridge46 : q11EdgeS003G008082F00AtanPositive.hi = N3.frac (4400581717820188581050697034904267100927150615845063586110878385482327545102473424081091907461790646332548901827006796224120553088532380964925659104351627629982126706914530999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_504c7fdd1b850c66
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4400581717817504458032260710687192023976309174430982809694291753393587912146349740447698499482563243961990710151739769239894330074163924961533844085380676380420559538470218057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4400581717817504458032260710687192023976309174430982809694291753393587912146349740447698499482563243961990710151739769239894330074163924961533844085380676380420559538470218057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G008082F00AtanShifted.hi) = q11EdgeS003G008082F00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4400581717820188581050697034904267100927150615845063586110878385482327545102473424081091907461790646332548901827006796224120553088532380964925659104351627629982126706914530999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4400581717820188581050697034904267100927150615845063586110878385482327545102473424081091907461790646332548901827006796224120553088532380964925659104351627629982126706914530999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G008082F00AtanShifted.lo) = q11EdgeS003G008082F00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G008082F00AtanValue_exact : atanI q11EdgeS003G008082F00AtanArgument = q11EdgeS003G008082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G008082F00AtanArgument q11EdgeS003G008082F00AtanMagnitude q11EdgeS003G008082F00AtanPositive q11EdgeS003G008082F00AtanValue
    q11EdgeS003G008082F00AtanMagnitude_exact q11EdgeS003G008082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G008082F00AtanArgument = N3.frac (8314002382725027) (654550700000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (654550700000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 654550699999999 rfl
  have hInt7 : (0 : Int) * 654550700000000 ≤ (8314002382725027 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8314002382725027 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G008082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G008082F00AtanPositive.lo = N3.frac (4400581717817504458032260710687192023976309174430982809694291753393587912146349740447698499482563243961990710151739769239894330074163924961533844085380676380420559538470218057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_972537a563cbd795
  have hBridge10 : q11EdgeS003G008082F00AtanPositive.hi = N3.frac (4400581717820188581050697034904267100927150615845063586110878385482327545102473424081091907461790646332548901827006796224120553088532380964925659104351627629982126706914530999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_504c7fdd1b850c66
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1640723875098 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4400581717817504458032260710687192023976309174430982809694291753393587912146349740447698499482563243961990710151739769239894330074163924961533844085380676380420559538470218057 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1143359085257280630198139751803438024439645805159514312217212846800386957305944254494662384497643139995565069752325659561104512962299508932721245738939070400112748749737951232 rfl
  have hInt13 : (4400581717817504458032260710687192023976309174430982809694291753393587912146349740447698499482563243961990710151739769239894330074163924961533844085380676380420559538470218057 : Int) * 1099511627776 < ((1640723875098 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1805638513396353580496742846068546051792327014120682756628284346717419979875027051999675641678763915181668743978193208411099313459888641669022424766329767999887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS003G008082F00AtanPositive.lo) = N3.frac (1640723875098) 1099511627776 := root129_rdn_cert (1640723875098 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1640723875100 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4400581717820188581050697034904267100927150615845063586110878385482327545102473424081091907461790646332548901827006796224120553088532380964925659104351627629982126706914530999 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1145585955755599717625563785751585930281766710430397376983464365114906199062608985828712333637794551422192494908497533941555183457285266954812504098250155705878453218101428223 rfl
  have hInt17 : (4400581717820188581050697034904267100927150615845063586110878385482327545102473424081091907461790646332548901827006796224120553088532380964925659104351627629982126706914530999 : Int) * 1099511627776 ≤ (1640723875100 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1803411642898034493069318812120398145950206108849799691862032828402900738118362320665625692538612503755041318822021334030648642964902883646931166407018682694121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS003G008082F00AtanPositive.hi) = N3.frac (1640723875100) 1099511627776 := root129_rup_cert (1640723875100 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G008082F00AtanValue.lo = N3.frac (820361937549) (549755813888) := rfl
  have hBridge20 : q11EdgeS003G008082F00AtanValue.hi = N3.frac (410180968775) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1640723875098 : Int) * 549755813888 = (820361937549 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G008082F00AtanPositive.lo) = q11EdgeS003G008082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1640723875100 : Int) * 274877906944 = (410180968775 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G008082F00AtanPositive.hi) = q11EdgeS003G008082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G008082F00 : EV := ⟨⟨((566179688277 : Rat) / 1099511627776), ((283089844141 : Rat) / 549755813888)⟩, ⟨((2333713849489 : Rat) / 2199023255552), ((2333713849491 : Rat) / 2199023255552)⟩, ⟨((820361937549 : Rat) / 549755813888), ((410180968775 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS003G008082F00AtU_exact : edge q11EdgeS003G008082F00U q11EdgeS003G008082Y = q11EdgeS003G008082F00 := by
  refine q11Edge082_exact q11EdgeS003G008082F00U q11EdgeS003G008082Y q11EdgeS003G008082F00LogArgument q11EdgeS003G008082F00AtanArgument q11EdgeS003G008082F00LogValue q11EdgeS003G008082F00AtanValue q11EdgeS003G008082F00
    q11EdgeS003G008082F00LogArgument_exact q11EdgeS003G008082F00AtanArgument_exact q11EdgeS003G008082F00LogValue_exact q11EdgeS003G008082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G008082F00U = N3.frac (58198016679075189) (20200162032805000) := rfl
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
  have hInt18 : (0 : Int) * 20200162032805000 ≤ (58198016679075189 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 58198016679075189 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G008082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (4040032406561 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4040032406560 rfl
  have hInt22 : (0 : Int) * 4040032406561 ≤ (916370980000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 916370980000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G008082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G008082F00LogValue.lo = N3.frac (2333713849489) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G008082F00LogValue.hi = N3.frac (2333713849491) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (2333713849489 : Int) * (2199023255552 : Int) = (2333713849489 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G008082F00LogValue.lo) = N3.frac (2333713849489) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2333713849491 : Int) * (2199023255552 : Int) = (2333713849491 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G008082F00LogValue.hi) = N3.frac (2333713849491) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G008082F00AtanValue.lo = N3.frac (820361937549) (549755813888) := rfl
  have hBridge37 : q11EdgeS003G008082F00AtanValue.hi = N3.frac (410180968775) (274877906944) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((2333713849489 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (134690593937 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G008082F00LogValue.lo) - (1 : Rat)) = N3.frac (134690593937) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (20200162032805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (44420626076056757322383360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (58198016679075189 : Int) * (134690593937 : Int) * (44420626076056757322383360000 : Int) = (7838725432460069526290529093 : Int) * 20200162032805000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G008082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G008082F00LogValue.lo) - (1 : Rat))) = N3.frac (7838725432460069526290529093) (44420626076056757322383360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (4040032406561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (69407228243838683316224 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (916370980000 : Int) * (820361937549 : Int) * (69407228243838683316224 : Int) = (23492371020827372750625 : Int) * 4040032406561 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS003G008082Y * q11EdgeS003G008082F00AtanValue.lo) = N3.frac (23492371020827372750625) (69407228243838683316224) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (44420626076056757322383360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (69407228243838683316224 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (44420626076056757322383360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((7838725432460069526290529093 : Int) * 69407228243838683316224 + (23492371020827372750625 : Int) * 44420626076056757322383360000) * (44420626076056757322383360000 : Int) = (22873842885789588086690529093 : Int) * 44420626076056757322383360000 * 69407228243838683316224 := rfl
  have hBridge57 : ((q11EdgeS003G008082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G008082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS003G008082Y * q11EdgeS003G008082F00AtanValue.lo)) = N3.frac (22873842885789588086690529093) (44420626076056757322383360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2333713849491 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (134690593939 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G008082F00LogValue.hi) - (1 : Rat)) = N3.frac (134690593939) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (20200162032805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (44420626076056757322383360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (58198016679075189 : Int) * (134690593939 : Int) * (44420626076056757322383360000 : Int) = (7838725432576465559648679471 : Int) * 20200162032805000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G008082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G008082F00LogValue.hi) - (1 : Rat))) = N3.frac (7838725432576465559648679471) (44420626076056757322383360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (4040032406561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (34703614121919341658112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (916370980000 : Int) * (410180968775 : Int) * (34703614121919341658112 : Int) = (11746185510428004671875 : Int) * 4040032406561 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS003G008082Y * q11EdgeS003G008082F00AtanValue.hi) = N3.frac (11746185510428004671875) (34703614121919341658112) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (44420626076056757322383360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (34703614121919341658112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (44420626076056757322383360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((7838725432576465559648679471 : Int) * 34703614121919341658112 + (11746185510428004671875 : Int) * 44420626076056757322383360000) * (44420626076056757322383360000 : Int) = (22873842885924311539648679471 : Int) * 44420626076056757322383360000 * 34703614121919341658112 := rfl
  have hBridge77 : ((q11EdgeS003G008082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G008082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS003G008082Y * q11EdgeS003G008082F00AtanValue.hi)) = N3.frac (22873842885924311539648679471) (44420626076056757322383360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (44420626076056757322383360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (566179688277 : Int) * 44420626076056757322383360000 ≤ (22873842885789588086690529093 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 35994702083193084315244167168 rfl
  have hInt80 : (22873842885789588086690529093 : Int) * 1099511627776 < ((566179688277 : Int)+1) * 44420626076056757322383360000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8425923992863673007139192831 rfl
  have hBridge81 : (rdn ((q11EdgeS003G008082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G008082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS003G008082Y * q11EdgeS003G008082F00AtanValue.lo))) = N3.frac (566179688277) 1099511627776 := root129_rdn_cert (566179688277 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (44420626076056757322383360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((566179688282 : Int)-1) * 44420626076056757322383360000 < (22873842885924311539648679471 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6442200840585339546680426495 rfl
  have hInt84 : (22873842885924311539648679471 : Int) * 1099511627776 ≤ (566179688282 : Int) * 44420626076056757322383360000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 37978425235471417775702933504 rfl
  have hBridge85 : (rup ((q11EdgeS003G008082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G008082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS003G008082Y * q11EdgeS003G008082F00AtanValue.hi))) = N3.frac (566179688282) 1099511627776 := root129_rup_cert (566179688282 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G008082F00.g.lo = N3.frac (566179688277) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (566179688277 : Int) * 1099511627776 = (566179688277 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G008082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G008082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS003G008082Y * q11EdgeS003G008082F00AtanValue.lo))) = q11EdgeS003G008082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G008082F00.g.hi = N3.frac (283089844141) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (566179688282 : Int) * 549755813888 = (283089844141 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G008082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G008082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS003G008082Y * q11EdgeS003G008082F00AtanValue.hi))) = q11EdgeS003G008082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G008082F00.l.lo = N3.frac (2333713849489) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2333713849489 : Int) * 2199023255552 = (2333713849489 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G008082F00LogValue.lo) = q11EdgeS003G008082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G008082F00.l.hi = N3.frac (2333713849491) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2333713849491 : Int) * 2199023255552 = (2333713849491 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G008082F00LogValue.hi) = q11EdgeS003G008082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G008082F00.a.lo = N3.frac (820361937549) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (820361937549 : Int) * 549755813888 = (820361937549 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS003G008082F00AtanValue.lo = q11EdgeS003G008082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G008082F00.a.hi = N3.frac (410180968775) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (410180968775 : Int) * 274877906944 = (410180968775 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS003G008082F00AtanValue.hi = q11EdgeS003G008082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G008082F00_exact : edge (q11EdgeS003G008082X + frequencyEdge 0) q11EdgeS003G008082Y = q11EdgeS003G008082F00 := by
  rw [q11EdgeS003G008082F00U_exact]
  exact q11EdgeS003G008082F00AtU_exact

end Li2Lean.P0.Q11Data
end
