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
def q11EdgeS003G008082F02U : Rat := ((98598340744685189 : Rat) / 20200162032805000)
def q11EdgeS003G008082F02LogArgument : Rat := ((9742626191929701480528550715965721 : Rat) / 408046546151576629896168025000000)
def q11EdgeS003G008082F02AtanArgument : Rat := ((98598340744685189 : Rat) / 4581854900000000)
theorem q11EdgeS003G008082F02U_exact : q11EdgeS003G008082X + frequencyEdge 2 = q11EdgeS003G008082F02U := by
  have hBridge1 : q11EdgeS003G008082X = N3.frac (48097935662672689) (20200162032805000) := rfl
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (20200162032805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (20200162032805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((48097935662672689 : Int) * 2 + (5 : Int) * 20200162032805000) * (20200162032805000 : Int) = (98598340744685189 : Int) * 20200162032805000 * 2 := rfl
  have hBridge7 : (q11EdgeS003G008082X + frequencyEdge 2) = N3.frac (98598340744685189) (20200162032805000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G008082F02U = N3.frac (98598340744685189) (20200162032805000) := rfl
  have hInt9 : (20200162032805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (20200162032805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (98598340744685189 : Int) * 20200162032805000 = (98598340744685189 : Int) * 20200162032805000 := rfl
  have hBridge12 : (q11EdgeS003G008082X + frequencyEdge 2) = q11EdgeS003G008082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G008082F02LogArgument_exact : q11EdgeS003G008082F02U ^ 2 + q11EdgeS003G008082Y ^ 2 = q11EdgeS003G008082F02LogArgument := by
  have hBridge1 : q11EdgeS003G008082F02U = N3.frac (98598340744685189) (20200162032805000) := rfl
  have hInt2 : (20200162032805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (20200162032805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (408046546151576629896168025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (98598340744685189 : Int) * (98598340744685189 : Int) * (408046546151576629896168025000000 : Int) = (9721632797605047470528550715965721 : Int) * 20200162032805000 * 20200162032805000 := rfl
  have hBridge6 : (q11EdgeS003G008082F02U * q11EdgeS003G008082F02U) = N3.frac (9721632797605047470528550715965721) (408046546151576629896168025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082F02U ^ 2) = (q11EdgeS003G008082F02U * q11EdgeS003G008082F02U) := pow_two q11EdgeS003G008082F02U
  have hBridge8 : (q11EdgeS003G008082F02U ^ 2) = N3.frac (9721632797605047470528550715965721) (408046546151576629896168025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((9721632797605047470528550715965721 : Int) * 16321861846063065195846721 + (839735772986160400000000 : Int) * 408046546151576629896168025000000) * (408046546151576629896168025000000 : Int) = (9742626191929701480528550715965721 : Int) * 408046546151576629896168025000000 * 16321861846063065195846721 := rfl
  have hBridge21 : ((q11EdgeS003G008082F02U ^ 2) + (q11EdgeS003G008082Y ^ 2)) = N3.frac (9742626191929701480528550715965721) (408046546151576629896168025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G008082F02LogArgument = N3.frac (9742626191929701480528550715965721) (408046546151576629896168025000000) := rfl
  have hInt23 : (408046546151576629896168025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (408046546151576629896168025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9742626191929701480528550715965721 : Int) * 408046546151576629896168025000000 = (9742626191929701480528550715965721 : Int) * 408046546151576629896168025000000 := rfl
  have hBridge26 : ((q11EdgeS003G008082F02U ^ 2) + (q11EdgeS003G008082Y ^ 2)) = q11EdgeS003G008082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G008082F02AtanArgument_exact : q11EdgeS003G008082F02U / q11EdgeS003G008082Y = q11EdgeS003G008082F02AtanArgument := by
  have hBridge1 : q11EdgeS003G008082F02U = N3.frac (98598340744685189) (20200162032805000) := rfl
  have hBridge2 : q11EdgeS003G008082Y = N3.frac (916370980000) (4040032406561) := rfl
  have hInt3 : (20200162032805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4040032406561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4581854900000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (916370980000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (98598340744685189 : Int) * 4040032406561 * (4581854900000000 : Int) = (98598340744685189 : Int) * 20200162032805000 * (916370980000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G008082F02U / q11EdgeS003G008082Y) = N3.frac (98598340744685189) (4581854900000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G008082F02AtanArgument = N3.frac (98598340744685189) (4581854900000000) := rfl
  have hInt10 : (4581854900000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (4581854900000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (98598340744685189 : Int) * 4581854900000000 = (98598340744685189 : Int) * 4581854900000000 := rfl
  have hBridge13 : (q11EdgeS003G008082F02U / q11EdgeS003G008082Y) = q11EdgeS003G008082F02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G008082F02LogK : Int := 5
def q11EdgeS003G008082F02LogDown : Rat := ((820382111131 : Rat) / 1099511627776)
def q11EdgeS003G008082F02LogUp : Rat := ((205095527783 : Rat) / 274877906944)
def q11EdgeS003G008082F02LogY : Rat := ((-279129516645 : Rat) / 1919893738907)
theorem q11EdgeS003G008082F02LogK_exact : logRed q11EdgeS003G008082F02LogArgument = q11EdgeS003G008082F02LogK := by
  have hBridge1 : q11EdgeS003G008082F02LogArgument = N3.frac (9742626191929701480528550715965721) (408046546151576629896168025000000) := rfl
  have hInt2 : (408046546151576629896168025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (161281142296019970434283762264681 : Int) * 9742626191929701480528550715965721 + (-3850790788494642632340328066487957 : Int) * 408046546151576629896168025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G008082F02LogArgument.num = (9742626191929701480528550715965721 : Int) ∧ q11EdgeS003G008082F02LogArgument.den = (408046546151576629896168025000000 : Nat) := N3.canonical hInt2 (161281142296019970434283762264681) (-3850790788494642632340328066487957) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 112 ≤ 9742626191929701480528550715965721 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (9742626191929701480528550715965721 : Nat) < 2 ^ (112 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 9742626191929701480528550715965721 = 112 := N3.log2 hInt5 hInt6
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
  have hInt21 : (9742626191929701480528550715965721 : Int) * 1 * (6528744738425226078338688400000000 : Int) = (9742626191929701480528550715965721 : Int) * 408046546151576629896168025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS003G008082F02LogArgument / pow2z (4 : Int)) = N3.frac (9742626191929701480528550715965721) (6528744738425226078338688400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (6528744738425226078338688400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6528744738425226078338688399999999 rfl
  have hInt41 : (4 : Int) * 6528744738425226078338688400000000 < (9742626191929701480528550715965721 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3112899622088200128230898547897162 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS003G008082F02LogArgument / pow2z (4 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (112 : Int) - 108 = 4 := rfl
  have he : (Nat.log2 q11EdgeS003G008082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G008082F02LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 9742626191929701480528550715965721 : Int) - (Nat.log2 408046546151576629896168025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS003G008082F02LogArgument (4) he hBridge42
theorem q11EdgeS003G008082F02LogDown_exact : rdn (q11EdgeS003G008082F02LogArgument / pow2z q11EdgeS003G008082F02LogK) = q11EdgeS003G008082F02LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G008082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS003G008082F02LogK]
  have hBridge8 : pow2z q11EdgeS003G008082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G008082F02LogArgument = N3.frac (9742626191929701480528550715965721) (408046546151576629896168025000000) := rfl
  have hInt10 : (408046546151576629896168025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (13057489476850452156677376800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9742626191929701480528550715965721 : Int) * 1 * (13057489476850452156677376800000000 : Int) = (9742626191929701480528550715965721 : Int) * 408046546151576629896168025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS003G008082F02LogArgument / pow2z q11EdgeS003G008082F02LogK) = N3.frac (9742626191929701480528550715965721) (13057489476850452156677376800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (13057489476850452156677376800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (820382111131 : Int) * 13057489476850452156677376800000000 ≤ (9742626191929701480528550715965721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12327576350805608902478967727466496 rfl
  have hInt18 : (9742626191929701480528550715965721 : Int) * 1099511627776 < ((820382111131 : Int)+1) * 13057489476850452156677376800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 729913126044843254198409072533503 rfl
  have hBridge19 : (rdn (q11EdgeS003G008082F02LogArgument / pow2z q11EdgeS003G008082F02LogK)) = N3.frac (820382111131) 1099511627776 := root129_rdn_cert (820382111131 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G008082F02LogDown = N3.frac (820382111131) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (820382111131 : Int) * 1099511627776 = (820382111131 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G008082F02LogArgument / pow2z q11EdgeS003G008082F02LogK)) = q11EdgeS003G008082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G008082F02LogUp_exact : rup (q11EdgeS003G008082F02LogArgument / pow2z q11EdgeS003G008082F02LogK) = q11EdgeS003G008082F02LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G008082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS003G008082F02LogK]
  have hBridge8 : pow2z q11EdgeS003G008082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G008082F02LogArgument = N3.frac (9742626191929701480528550715965721) (408046546151576629896168025000000) := rfl
  have hInt10 : (408046546151576629896168025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (13057489476850452156677376800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9742626191929701480528550715965721 : Int) * 1 * (13057489476850452156677376800000000 : Int) = (9742626191929701480528550715965721 : Int) * 408046546151576629896168025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS003G008082F02LogArgument / pow2z q11EdgeS003G008082F02LogK) = N3.frac (9742626191929701480528550715965721) (13057489476850452156677376800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (13057489476850452156677376800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((820382111132 : Int)-1) * 13057489476850452156677376800000000 < (9742626191929701480528550715965721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12327576350805608902478967727466495 rfl
  have hInt18 : (9742626191929701480528550715965721 : Int) * 1099511627776 ≤ (820382111132 : Int) * 13057489476850452156677376800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 729913126044843254198409072533504 rfl
  have hBridge19 : (rup (q11EdgeS003G008082F02LogArgument / pow2z q11EdgeS003G008082F02LogK)) = N3.frac (820382111132) 1099511627776 := root129_rup_cert (820382111132 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G008082F02LogUp = N3.frac (205095527783) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (820382111132 : Int) * 274877906944 = (205095527783 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G008082F02LogArgument / pow2z q11EdgeS003G008082F02LogK)) = q11EdgeS003G008082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G008082F02LogY_exact : logCoordinate q11EdgeS003G008082F02LogDown = q11EdgeS003G008082F02LogY := by
  have hBridge1 : q11EdgeS003G008082F02LogDown = N3.frac (820382111131) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((820382111131 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-279129516645 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G008082F02LogDown - (1 : Rat)) = N3.frac (-279129516645) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((820382111131 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1919893738907 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G008082F02LogDown + (1 : Rat)) = N3.frac (1919893738907) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1919893738907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1919893738907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-279129516645 : Int) * 1099511627776 * (1919893738907 : Int) = (-279129516645 : Int) * 1099511627776 * (1919893738907 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G008082F02LogDown - (1 : Rat)) / (q11EdgeS003G008082F02LogDown + (1 : Rat))) = N3.frac (-279129516645) (1919893738907) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G008082F02LogDown = ((q11EdgeS003G008082F02LogDown - (1 : Rat)) / (q11EdgeS003G008082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G008082F02LogDown = N3.frac (-279129516645) (1919893738907) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G008082F02LogY = N3.frac (-279129516645) (1919893738907) := rfl
  have hInt23 : (1919893738907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1919893738907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-279129516645 : Int) * 1919893738907 = (-279129516645 : Int) * 1919893738907 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G008082F02LogDown = q11EdgeS003G008082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G008082F02LogH0 : Rat := ((7537945561826742165781386363902840481365417851982308547162862233874165885348349839756488029499028631977737075772044278104164 : Rat) / 7484531287758305305848114600281519387413995150000851179970645135190009297718657220835584805125506415015410394364811679530739)
def q11EdgeS003G008082F02LogH1 : Rat := ((2056681578288783298143064252262696183968830460040848521111334810000071215261961096830406405961781771 : Rat) / 6091601407158985365892506864982236350146109484115337492379760329043528750185965083609965411473791233)
def q11EdgeS003G008082F02LogH2 : Rat := ((559334975421445173562008619532341338852207239627959601054167825346706460064 : Rat) / 2754392602631755872482604264689274823505522108802736345348719856647903179695)
def q11EdgeS003G008082F02LogH3 : Rat := ((151951448841312384558017068635685206173811678381511 : Rat) / 1046163333082473808321932367108374027833654144516477)
def q11EdgeS003G008082F02LogH4 : Rat := ((41247131239199540729605364 : Rat) / 364913204900735688669910251)
def q11EdgeS003G008082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G008082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G008082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G008082F02LogP1 : Rat := ((77913287062471332056025 : Rat) / 3685991968694299885554649)
def q11EdgeS003G008082F02LogP2 : Rat := ((6070480300879062651409419137204136753738800625 : Rat) / 13586536793278880627557563209199662699138365513201)
def q11EdgeS003G008082F02LogP3 : Rat := ((472971074289467751266017501342025860373945382209484991754398805015625 : Rat) / 50079865502395561317865532085259542245554947432777024460885815575416421449)
def q11EdgeS003G008082F02LogP4 : Rat := ((36850731083360755016466043358784376429563907475105683234079028114832136980949567613500390625 : Rat) / 184593982035120768663409298938855646974124529821676893708477585728591780308665608594241376105266401)
def q11EdgeS003G008082F02LogP5 : Rat := ((2871161589359821688150520173317013053063171983469510621708814286887765828208327297736409597374864485410421884765625 : Rat) / 680411935250755027804374054571047217037635922727350107270058648653637208883514292803234982284136946819582763124073789048249)
def q11EdgeS003G008082F02LogP6 : Rat := ((223701637114533222493097893648073801784674704274747927069033798264163912985733286753615791616747892539163348514835472977752987656494140625 : Rat) / 2507992928738029027197155901859118461351808836993858579025550378563382159281278409262560525275125774605900009176584275472733610915749943173187259601)
theorem q11EdgeS003G008082F02LogH6_exact : hsum (q11EdgeS003G008082F02LogY ^ 2) 6 0 = q11EdgeS003G008082F02LogH6 := by
  have hBridge1 : q11EdgeS003G008082F02LogY = N3.frac (-279129516645) (1919893738907) := rfl
  have hInt2 : (1919893738907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1919893738907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3685991968694299885554649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-279129516645 : Int) * (-279129516645 : Int) * (3685991968694299885554649 : Int) = (77913287062471332056025 : Int) * 1919893738907 * 1919893738907 := rfl
  have hBridge6 : (q11EdgeS003G008082F02LogY * q11EdgeS003G008082F02LogY) = N3.frac (77913287062471332056025) (3685991968694299885554649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082F02LogY ^ 2) = (q11EdgeS003G008082F02LogY * q11EdgeS003G008082F02LogY) := pow_two q11EdgeS003G008082F02LogY
  have hBridge8 : (q11EdgeS003G008082F02LogY ^ 2) = N3.frac (77913287062471332056025) (3685991968694299885554649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G008082F02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G008082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G008082F02LogH5_exact : hsum (q11EdgeS003G008082F02LogY ^ 2) 5 1 = q11EdgeS003G008082F02LogH5 := by
  have hBridge1 : q11EdgeS003G008082F02LogY = N3.frac (-279129516645) (1919893738907) := rfl
  have hInt2 : (1919893738907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1919893738907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3685991968694299885554649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-279129516645 : Int) * (-279129516645 : Int) * (3685991968694299885554649 : Int) = (77913287062471332056025 : Int) * 1919893738907 * 1919893738907 := rfl
  have hBridge6 : (q11EdgeS003G008082F02LogY * q11EdgeS003G008082F02LogY) = N3.frac (77913287062471332056025) (3685991968694299885554649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082F02LogY ^ 2) = (q11EdgeS003G008082F02LogY * q11EdgeS003G008082F02LogY) := pow_two q11EdgeS003G008082F02LogY
  have hBridge8 : (q11EdgeS003G008082F02LogY ^ 2) = N3.frac (77913287062471332056025) (3685991968694299885554649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G008082F02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G008082F02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3685991968694299885554649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (77913287062471332056025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3685991968694299885554649 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G008082F02LogY ^ 2) * q11EdgeS003G008082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G008082F02LogY ^ 2) * q11EdgeS003G008082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G008082F02LogY ^ 2) * q11EdgeS003G008082F02LogH6)) = q11EdgeS003G008082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G008082F02LogY ^ 2) 5 0 q11EdgeS003G008082F02LogH6 q11EdgeS003G008082F02LogH5 q11EdgeS003G008082F02LogH6_exact hBridge32
theorem q11EdgeS003G008082F02LogH4_exact : hsum (q11EdgeS003G008082F02LogY ^ 2) 4 2 = q11EdgeS003G008082F02LogH4 := by
  have hBridge1 : q11EdgeS003G008082F02LogY = N3.frac (-279129516645) (1919893738907) := rfl
  have hInt2 : (1919893738907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1919893738907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3685991968694299885554649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-279129516645 : Int) * (-279129516645 : Int) * (3685991968694299885554649 : Int) = (77913287062471332056025 : Int) * 1919893738907 * 1919893738907 := rfl
  have hBridge6 : (q11EdgeS003G008082F02LogY * q11EdgeS003G008082F02LogY) = N3.frac (77913287062471332056025) (3685991968694299885554649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082F02LogY ^ 2) = (q11EdgeS003G008082F02LogY * q11EdgeS003G008082F02LogY) := pow_two q11EdgeS003G008082F02LogY
  have hBridge8 : (q11EdgeS003G008082F02LogY ^ 2) = N3.frac (77913287062471332056025) (3685991968694299885554649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G008082F02LogH4 = N3.frac (41247131239199540729605364) (364913204900735688669910251) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G008082F02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3685991968694299885554649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (40545911655637298741101139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (77913287062471332056025 : Int) * (1 : Int) * (40545911655637298741101139 : Int) = (77913287062471332056025 : Int) * 3685991968694299885554649 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G008082F02LogY ^ 2) * q11EdgeS003G008082F02LogH5) = N3.frac (77913287062471332056025) (40545911655637298741101139) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40545911655637298741101139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (364913204900735688669910251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 40545911655637298741101139 + (77913287062471332056025 : Int) * 9) * (364913204900735688669910251 : Int) = (41247131239199540729605364 : Int) * 9 * 40545911655637298741101139 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G008082F02LogY ^ 2) * q11EdgeS003G008082F02LogH5)) = N3.frac (41247131239199540729605364) (364913204900735688669910251) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (364913204900735688669910251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (364913204900735688669910251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (41247131239199540729605364 : Int) * 364913204900735688669910251 = (41247131239199540729605364 : Int) * 364913204900735688669910251 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G008082F02LogY ^ 2) * q11EdgeS003G008082F02LogH5)) = q11EdgeS003G008082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G008082F02LogY ^ 2) 4 1 q11EdgeS003G008082F02LogH5 q11EdgeS003G008082F02LogH4 q11EdgeS003G008082F02LogH5_exact hBridge32
theorem q11EdgeS003G008082F02LogH3_exact : hsum (q11EdgeS003G008082F02LogY ^ 2) 3 3 = q11EdgeS003G008082F02LogH3 := by
  have hBridge1 : q11EdgeS003G008082F02LogY = N3.frac (-279129516645) (1919893738907) := rfl
  have hInt2 : (1919893738907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1919893738907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3685991968694299885554649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-279129516645 : Int) * (-279129516645 : Int) * (3685991968694299885554649 : Int) = (77913287062471332056025 : Int) * 1919893738907 * 1919893738907 := rfl
  have hBridge6 : (q11EdgeS003G008082F02LogY * q11EdgeS003G008082F02LogY) = N3.frac (77913287062471332056025) (3685991968694299885554649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082F02LogY ^ 2) = (q11EdgeS003G008082F02LogY * q11EdgeS003G008082F02LogY) := pow_two q11EdgeS003G008082F02LogY
  have hBridge8 : (q11EdgeS003G008082F02LogY ^ 2) = N3.frac (77913287062471332056025) (3685991968694299885554649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G008082F02LogH3 = N3.frac (151951448841312384558017068635685206173811678381511) (1046163333082473808321932367108374027833654144516477) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G008082F02LogH4 = N3.frac (41247131239199540729605364) (364913204900735688669910251) := rfl
  have hInt19 : (3685991968694299885554649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (364913204900735688669910251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (149451904726067686903133195301196289690522020645211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (77913287062471332056025 : Int) * (41247131239199540729605364 : Int) * (149451904726067686903133195301196289690522020645211 : Int) = (357077730749242522126267619212702354755665390900 : Int) * 3685991968694299885554649 * 364913204900735688669910251 := rfl
  have hBridge23 : ((q11EdgeS003G008082F02LogY ^ 2) * q11EdgeS003G008082F02LogH4) = N3.frac (357077730749242522126267619212702354755665390900) (149451904726067686903133195301196289690522020645211) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (149451904726067686903133195301196289690522020645211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1046163333082473808321932367108374027833654144516477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 149451904726067686903133195301196289690522020645211 + (357077730749242522126267619212702354755665390900 : Int) * 7) * (1046163333082473808321932367108374027833654144516477 : Int) = (151951448841312384558017068635685206173811678381511 : Int) * 7 * 149451904726067686903133195301196289690522020645211 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G008082F02LogY ^ 2) * q11EdgeS003G008082F02LogH4)) = N3.frac (151951448841312384558017068635685206173811678381511) (1046163333082473808321932367108374027833654144516477) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1046163333082473808321932367108374027833654144516477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1046163333082473808321932367108374027833654144516477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (151951448841312384558017068635685206173811678381511 : Int) * 1046163333082473808321932367108374027833654144516477 = (151951448841312384558017068635685206173811678381511 : Int) * 1046163333082473808321932367108374027833654144516477 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G008082F02LogY ^ 2) * q11EdgeS003G008082F02LogH4)) = q11EdgeS003G008082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G008082F02LogY ^ 2) 3 2 q11EdgeS003G008082F02LogH4 q11EdgeS003G008082F02LogH3 q11EdgeS003G008082F02LogH4_exact hBridge32
theorem q11EdgeS003G008082F02LogH2_exact : hsum (q11EdgeS003G008082F02LogY ^ 2) 2 4 = q11EdgeS003G008082F02LogH2 := by
  have hBridge1 : q11EdgeS003G008082F02LogY = N3.frac (-279129516645) (1919893738907) := rfl
  have hInt2 : (1919893738907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1919893738907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3685991968694299885554649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-279129516645 : Int) * (-279129516645 : Int) * (3685991968694299885554649 : Int) = (77913287062471332056025 : Int) * 1919893738907 * 1919893738907 := rfl
  have hBridge6 : (q11EdgeS003G008082F02LogY * q11EdgeS003G008082F02LogY) = N3.frac (77913287062471332056025) (3685991968694299885554649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082F02LogY ^ 2) = (q11EdgeS003G008082F02LogY * q11EdgeS003G008082F02LogY) := pow_two q11EdgeS003G008082F02LogY
  have hBridge8 : (q11EdgeS003G008082F02LogY ^ 2) = N3.frac (77913287062471332056025) (3685991968694299885554649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G008082F02LogH2 = N3.frac (559334975421445173562008619532341338852207239627959601054167825346706460064) (2754392602631755872482604264689274823505522108802736345348719856647903179695) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G008082F02LogH3 = N3.frac (151951448841312384558017068635685206173811678381511) (1046163333082473808321932367108374027833654144516477) := rfl
  have hInt19 : (3685991968694299885554649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1046163333082473808321932367108374027833654144516477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (550878520526351174496520852937854964701104421760547269069743971329580635939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (77913287062471332056025 : Int) * (151951448841312384558017068635685206173811678381511 : Int) * (550878520526351174496520852937854964701104421760547269069743971329580635939 : Int) = (1691290979018799813097553318897274830220563573482466396884770803425164825 : Int) * 3685991968694299885554649 * 1046163333082473808321932367108374027833654144516477 := rfl
  have hBridge23 : ((q11EdgeS003G008082F02LogY ^ 2) * q11EdgeS003G008082F02LogH3) = N3.frac (1691290979018799813097553318897274830220563573482466396884770803425164825) (550878520526351174496520852937854964701104421760547269069743971329580635939) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (550878520526351174496520852937854964701104421760547269069743971329580635939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2754392602631755872482604264689274823505522108802736345348719856647903179695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 550878520526351174496520852937854964701104421760547269069743971329580635939 + (1691290979018799813097553318897274830220563573482466396884770803425164825 : Int) * 5) * (2754392602631755872482604264689274823505522108802736345348719856647903179695 : Int) = (559334975421445173562008619532341338852207239627959601054167825346706460064 : Int) * 5 * 550878520526351174496520852937854964701104421760547269069743971329580635939 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G008082F02LogY ^ 2) * q11EdgeS003G008082F02LogH3)) = N3.frac (559334975421445173562008619532341338852207239627959601054167825346706460064) (2754392602631755872482604264689274823505522108802736345348719856647903179695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2754392602631755872482604264689274823505522108802736345348719856647903179695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2754392602631755872482604264689274823505522108802736345348719856647903179695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (559334975421445173562008619532341338852207239627959601054167825346706460064 : Int) * 2754392602631755872482604264689274823505522108802736345348719856647903179695 = (559334975421445173562008619532341338852207239627959601054167825346706460064 : Int) * 2754392602631755872482604264689274823505522108802736345348719856647903179695 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G008082F02LogY ^ 2) * q11EdgeS003G008082F02LogH3)) = q11EdgeS003G008082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G008082F02LogY ^ 2) 2 3 q11EdgeS003G008082F02LogH3 q11EdgeS003G008082F02LogH2 q11EdgeS003G008082F02LogH3_exact hBridge32
theorem q11EdgeS003G008082F02LogH1_exact : hsum (q11EdgeS003G008082F02LogY ^ 2) 1 5 = q11EdgeS003G008082F02LogH1 := by
  have hBridge1 : q11EdgeS003G008082F02LogY = N3.frac (-279129516645) (1919893738907) := rfl
  have hInt2 : (1919893738907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1919893738907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3685991968694299885554649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-279129516645 : Int) * (-279129516645 : Int) * (3685991968694299885554649 : Int) = (77913287062471332056025 : Int) * 1919893738907 * 1919893738907 := rfl
  have hBridge6 : (q11EdgeS003G008082F02LogY * q11EdgeS003G008082F02LogY) = N3.frac (77913287062471332056025) (3685991968694299885554649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082F02LogY ^ 2) = (q11EdgeS003G008082F02LogY * q11EdgeS003G008082F02LogY) := pow_two q11EdgeS003G008082F02LogY
  have hBridge8 : (q11EdgeS003G008082F02LogY ^ 2) = N3.frac (77913287062471332056025) (3685991968694299885554649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G008082F02LogH1 = N3.frac (2056681578288783298143064252262696183968830460040848521111334810000071215261961096830406405961781771) (6091601407158985365892506864982236350146109484115337492379760329043528750185965083609965411473791233) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G008082F02LogH2 = N3.frac (559334975421445173562008619532341338852207239627959601054167825346706460064) (2754392602631755872482604264689274823505522108802736345348719856647903179695) := rfl
  have hInt19 : (3685991968694299885554649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2754392602631755872482604264689274823505522108802736345348719856647903179695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2030533802386328455297502288327412116715369828038445830793253443014509583395321694536655137157930411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (77913287062471332056025 : Int) * (559334975421445173562008619532341338852207239627959601054167825346706460064 : Int) * (2030533802386328455297502288327412116715369828038445830793253443014509583395321694536655137157930411 : Int) = (8715925300818280948520654645094689084486877334134230106027122328520543955546467431250422934617120 : Int) * 3685991968694299885554649 * 2754392602631755872482604264689274823505522108802736345348719856647903179695 := rfl
  have hBridge23 : ((q11EdgeS003G008082F02LogY ^ 2) * q11EdgeS003G008082F02LogH2) = N3.frac (8715925300818280948520654645094689084486877334134230106027122328520543955546467431250422934617120) (2030533802386328455297502288327412116715369828038445830793253443014509583395321694536655137157930411) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2030533802386328455297502288327412116715369828038445830793253443014509583395321694536655137157930411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6091601407158985365892506864982236350146109484115337492379760329043528750185965083609965411473791233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2030533802386328455297502288327412116715369828038445830793253443014509583395321694536655137157930411 + (8715925300818280948520654645094689084486877334134230106027122328520543955546467431250422934617120 : Int) * 3) * (6091601407158985365892506864982236350146109484115337492379760329043528750185965083609965411473791233 : Int) = (2056681578288783298143064252262696183968830460040848521111334810000071215261961096830406405961781771 : Int) * 3 * 2030533802386328455297502288327412116715369828038445830793253443014509583395321694536655137157930411 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G008082F02LogY ^ 2) * q11EdgeS003G008082F02LogH2)) = N3.frac (2056681578288783298143064252262696183968830460040848521111334810000071215261961096830406405961781771) (6091601407158985365892506864982236350146109484115337492379760329043528750185965083609965411473791233) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6091601407158985365892506864982236350146109484115337492379760329043528750185965083609965411473791233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6091601407158985365892506864982236350146109484115337492379760329043528750185965083609965411473791233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2056681578288783298143064252262696183968830460040848521111334810000071215261961096830406405961781771 : Int) * 6091601407158985365892506864982236350146109484115337492379760329043528750185965083609965411473791233 = (2056681578288783298143064252262696183968830460040848521111334810000071215261961096830406405961781771 : Int) * 6091601407158985365892506864982236350146109484115337492379760329043528750185965083609965411473791233 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G008082F02LogY ^ 2) * q11EdgeS003G008082F02LogH2)) = q11EdgeS003G008082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G008082F02LogY ^ 2) 1 4 q11EdgeS003G008082F02LogH2 q11EdgeS003G008082F02LogH1 q11EdgeS003G008082F02LogH2_exact hBridge32
theorem q11EdgeS003G008082F02LogH0_exact : hsum (q11EdgeS003G008082F02LogY ^ 2) 0 6 = q11EdgeS003G008082F02LogH0 := by
  have hBridge1 : q11EdgeS003G008082F02LogY = N3.frac (-279129516645) (1919893738907) := rfl
  have hInt2 : (1919893738907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1919893738907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3685991968694299885554649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-279129516645 : Int) * (-279129516645 : Int) * (3685991968694299885554649 : Int) = (77913287062471332056025 : Int) * 1919893738907 * 1919893738907 := rfl
  have hBridge6 : (q11EdgeS003G008082F02LogY * q11EdgeS003G008082F02LogY) = N3.frac (77913287062471332056025) (3685991968694299885554649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082F02LogY ^ 2) = (q11EdgeS003G008082F02LogY * q11EdgeS003G008082F02LogY) := pow_two q11EdgeS003G008082F02LogY
  have hBridge8 : (q11EdgeS003G008082F02LogY ^ 2) = N3.frac (77913287062471332056025) (3685991968694299885554649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G008082F02LogH0 = N3.frac (7537945561826742165781386363902840481365417851982308547162862233874165885348349839756488029499028631977737075772044278104164) (7484531287758305305848114600281519387413995150000851179970645135190009297718657220835584805125506415015410394364811679530739) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G008082F02LogH1 = N3.frac (2056681578288783298143064252262696183968830460040848521111334810000071215261961096830406405961781771) (6091601407158985365892506864982236350146109484115337492379760329043528750185965083609965411473791233) := rfl
  have hInt19 : (3685991968694299885554649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6091601407158985365892506864982236350146109484115337492379760329043528750185965083609965411473791233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7484531287758305305848114600281519387413995150000851179970645135190009297718657220835584805125506415015410394364811679530739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (77913287062471332056025 : Int) * (2056681578288783298143064252262696183968830460040848521111334810000071215261961096830406405961781771 : Int) * (7484531287758305305848114600281519387413995150000851179970645135190009297718657220835584805125506415015410394364811679530739 : Int) = (53414274068436859933271763621321093951422701981457367192217098684156587629692618920903224373522216962326681407232598573425 : Int) * 3685991968694299885554649 * 6091601407158985365892506864982236350146109484115337492379760329043528750185965083609965411473791233 := rfl
  have hBridge23 : ((q11EdgeS003G008082F02LogY ^ 2) * q11EdgeS003G008082F02LogH1) = N3.frac (53414274068436859933271763621321093951422701981457367192217098684156587629692618920903224373522216962326681407232598573425) (7484531287758305305848114600281519387413995150000851179970645135190009297718657220835584805125506415015410394364811679530739) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7484531287758305305848114600281519387413995150000851179970645135190009297718657220835584805125506415015410394364811679530739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7484531287758305305848114600281519387413995150000851179970645135190009297718657220835584805125506415015410394364811679530739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7484531287758305305848114600281519387413995150000851179970645135190009297718657220835584805125506415015410394364811679530739 + (53414274068436859933271763621321093951422701981457367192217098684156587629692618920903224373522216962326681407232598573425 : Int) * 1) * (7484531287758305305848114600281519387413995150000851179970645135190009297718657220835584805125506415015410394364811679530739 : Int) = (7537945561826742165781386363902840481365417851982308547162862233874165885348349839756488029499028631977737075772044278104164 : Int) * 1 * 7484531287758305305848114600281519387413995150000851179970645135190009297718657220835584805125506415015410394364811679530739 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G008082F02LogY ^ 2) * q11EdgeS003G008082F02LogH1)) = N3.frac (7537945561826742165781386363902840481365417851982308547162862233874165885348349839756488029499028631977737075772044278104164) (7484531287758305305848114600281519387413995150000851179970645135190009297718657220835584805125506415015410394364811679530739) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7484531287758305305848114600281519387413995150000851179970645135190009297718657220835584805125506415015410394364811679530739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7484531287758305305848114600281519387413995150000851179970645135190009297718657220835584805125506415015410394364811679530739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7537945561826742165781386363902840481365417851982308547162862233874165885348349839756488029499028631977737075772044278104164 : Int) * 7484531287758305305848114600281519387413995150000851179970645135190009297718657220835584805125506415015410394364811679530739 = (7537945561826742165781386363902840481365417851982308547162862233874165885348349839756488029499028631977737075772044278104164 : Int) * 7484531287758305305848114600281519387413995150000851179970645135190009297718657220835584805125506415015410394364811679530739 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G008082F02LogY ^ 2) * q11EdgeS003G008082F02LogH1)) = q11EdgeS003G008082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G008082F02LogY ^ 2) 0 5 q11EdgeS003G008082F02LogH1 q11EdgeS003G008082F02LogH0 q11EdgeS003G008082F02LogH1_exact hBridge32
theorem q11EdgeS003G008082F02LogP0_exact : (q11EdgeS003G008082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G008082F02LogP0 := by
  have hBridge1 : q11EdgeS003G008082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G008082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G008082F02LogP1_exact : (q11EdgeS003G008082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G008082F02LogP1 := by
  have hBridge1 : q11EdgeS003G008082F02LogP1 = N3.frac (77913287062471332056025) (3685991968694299885554649) := rfl
  have hBridge2 : q11EdgeS003G008082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G008082F02LogY = N3.frac (-279129516645) (1919893738907) := rfl
  have hInt4 : (1919893738907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1919893738907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3685991968694299885554649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-279129516645 : Int) * (-279129516645 : Int) * (3685991968694299885554649 : Int) = (77913287062471332056025 : Int) * 1919893738907 * 1919893738907 := rfl
  have hBridge8 : (q11EdgeS003G008082F02LogY * q11EdgeS003G008082F02LogY) = N3.frac (77913287062471332056025) (3685991968694299885554649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G008082F02LogY ^ 2) = (q11EdgeS003G008082F02LogY * q11EdgeS003G008082F02LogY) := pow_two q11EdgeS003G008082F02LogY
  have hBridge10 : (q11EdgeS003G008082F02LogY ^ 2) = N3.frac (77913287062471332056025) (3685991968694299885554649) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3685991968694299885554649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3685991968694299885554649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (77913287062471332056025 : Int) * (3685991968694299885554649 : Int) = (77913287062471332056025 : Int) * 1 * 3685991968694299885554649 := rfl
  have hBridge15 : (q11EdgeS003G008082F02LogP0 * (q11EdgeS003G008082F02LogY ^ 2)) = N3.frac (77913287062471332056025) (3685991968694299885554649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3685991968694299885554649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3685991968694299885554649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (77913287062471332056025 : Int) * 3685991968694299885554649 = (77913287062471332056025 : Int) * 3685991968694299885554649 := rfl
  have hBridge19 : (q11EdgeS003G008082F02LogP0 * (q11EdgeS003G008082F02LogY ^ 2)) = q11EdgeS003G008082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G008082F02LogY ^ 2) 0 q11EdgeS003G008082F02LogP0 q11EdgeS003G008082F02LogP1 q11EdgeS003G008082F02LogP0_exact hBridge19
theorem q11EdgeS003G008082F02LogP2_exact : (q11EdgeS003G008082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G008082F02LogP2 := by
  have hBridge1 : q11EdgeS003G008082F02LogP2 = N3.frac (6070480300879062651409419137204136753738800625) (13586536793278880627557563209199662699138365513201) := rfl
  have hBridge2 : q11EdgeS003G008082F02LogP1 = N3.frac (77913287062471332056025) (3685991968694299885554649) := rfl
  have hBridge3 : q11EdgeS003G008082F02LogY = N3.frac (-279129516645) (1919893738907) := rfl
  have hInt4 : (1919893738907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1919893738907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3685991968694299885554649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-279129516645 : Int) * (-279129516645 : Int) * (3685991968694299885554649 : Int) = (77913287062471332056025 : Int) * 1919893738907 * 1919893738907 := rfl
  have hBridge8 : (q11EdgeS003G008082F02LogY * q11EdgeS003G008082F02LogY) = N3.frac (77913287062471332056025) (3685991968694299885554649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G008082F02LogY ^ 2) = (q11EdgeS003G008082F02LogY * q11EdgeS003G008082F02LogY) := pow_two q11EdgeS003G008082F02LogY
  have hBridge10 : (q11EdgeS003G008082F02LogY ^ 2) = N3.frac (77913287062471332056025) (3685991968694299885554649) := hBridge9.trans hBridge8
  have hInt11 : (3685991968694299885554649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3685991968694299885554649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13586536793278880627557563209199662699138365513201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (77913287062471332056025 : Int) * (77913287062471332056025 : Int) * (13586536793278880627557563209199662699138365513201 : Int) = (6070480300879062651409419137204136753738800625 : Int) * 3685991968694299885554649 * 3685991968694299885554649 := rfl
  have hBridge15 : (q11EdgeS003G008082F02LogP1 * (q11EdgeS003G008082F02LogY ^ 2)) = N3.frac (6070480300879062651409419137204136753738800625) (13586536793278880627557563209199662699138365513201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13586536793278880627557563209199662699138365513201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13586536793278880627557563209199662699138365513201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6070480300879062651409419137204136753738800625 : Int) * 13586536793278880627557563209199662699138365513201 = (6070480300879062651409419137204136753738800625 : Int) * 13586536793278880627557563209199662699138365513201 := rfl
  have hBridge19 : (q11EdgeS003G008082F02LogP1 * (q11EdgeS003G008082F02LogY ^ 2)) = q11EdgeS003G008082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G008082F02LogY ^ 2) 1 q11EdgeS003G008082F02LogP1 q11EdgeS003G008082F02LogP2 q11EdgeS003G008082F02LogP1_exact hBridge19
theorem q11EdgeS003G008082F02LogP3_exact : (q11EdgeS003G008082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G008082F02LogP3 := by
  have hBridge1 : q11EdgeS003G008082F02LogP3 = N3.frac (472971074289467751266017501342025860373945382209484991754398805015625) (50079865502395561317865532085259542245554947432777024460885815575416421449) := rfl
  have hBridge2 : q11EdgeS003G008082F02LogP2 = N3.frac (6070480300879062651409419137204136753738800625) (13586536793278880627557563209199662699138365513201) := rfl
  have hBridge3 : q11EdgeS003G008082F02LogY = N3.frac (-279129516645) (1919893738907) := rfl
  have hInt4 : (1919893738907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1919893738907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3685991968694299885554649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-279129516645 : Int) * (-279129516645 : Int) * (3685991968694299885554649 : Int) = (77913287062471332056025 : Int) * 1919893738907 * 1919893738907 := rfl
  have hBridge8 : (q11EdgeS003G008082F02LogY * q11EdgeS003G008082F02LogY) = N3.frac (77913287062471332056025) (3685991968694299885554649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G008082F02LogY ^ 2) = (q11EdgeS003G008082F02LogY * q11EdgeS003G008082F02LogY) := pow_two q11EdgeS003G008082F02LogY
  have hBridge10 : (q11EdgeS003G008082F02LogY ^ 2) = N3.frac (77913287062471332056025) (3685991968694299885554649) := hBridge9.trans hBridge8
  have hInt11 : (13586536793278880627557563209199662699138365513201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3685991968694299885554649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (50079865502395561317865532085259542245554947432777024460885815575416421449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6070480300879062651409419137204136753738800625 : Int) * (77913287062471332056025 : Int) * (50079865502395561317865532085259542245554947432777024460885815575416421449 : Int) = (472971074289467751266017501342025860373945382209484991754398805015625 : Int) * 13586536793278880627557563209199662699138365513201 * 3685991968694299885554649 := rfl
  have hBridge15 : (q11EdgeS003G008082F02LogP2 * (q11EdgeS003G008082F02LogY ^ 2)) = N3.frac (472971074289467751266017501342025860373945382209484991754398805015625) (50079865502395561317865532085259542245554947432777024460885815575416421449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (50079865502395561317865532085259542245554947432777024460885815575416421449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (50079865502395561317865532085259542245554947432777024460885815575416421449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (472971074289467751266017501342025860373945382209484991754398805015625 : Int) * 50079865502395561317865532085259542245554947432777024460885815575416421449 = (472971074289467751266017501342025860373945382209484991754398805015625 : Int) * 50079865502395561317865532085259542245554947432777024460885815575416421449 := rfl
  have hBridge19 : (q11EdgeS003G008082F02LogP2 * (q11EdgeS003G008082F02LogY ^ 2)) = q11EdgeS003G008082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G008082F02LogY ^ 2) 2 q11EdgeS003G008082F02LogP2 q11EdgeS003G008082F02LogP3 q11EdgeS003G008082F02LogP2_exact hBridge19
theorem q11EdgeS003G008082F02LogP4_exact : (q11EdgeS003G008082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G008082F02LogP4 := by
  have hBridge1 : q11EdgeS003G008082F02LogP4 = N3.frac (36850731083360755016466043358784376429563907475105683234079028114832136980949567613500390625) (184593982035120768663409298938855646974124529821676893708477585728591780308665608594241376105266401) := rfl
  have hBridge2 : q11EdgeS003G008082F02LogP3 = N3.frac (472971074289467751266017501342025860373945382209484991754398805015625) (50079865502395561317865532085259542245554947432777024460885815575416421449) := rfl
  have hBridge3 : q11EdgeS003G008082F02LogY = N3.frac (-279129516645) (1919893738907) := rfl
  have hInt4 : (1919893738907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1919893738907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3685991968694299885554649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-279129516645 : Int) * (-279129516645 : Int) * (3685991968694299885554649 : Int) = (77913287062471332056025 : Int) * 1919893738907 * 1919893738907 := rfl
  have hBridge8 : (q11EdgeS003G008082F02LogY * q11EdgeS003G008082F02LogY) = N3.frac (77913287062471332056025) (3685991968694299885554649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G008082F02LogY ^ 2) = (q11EdgeS003G008082F02LogY * q11EdgeS003G008082F02LogY) := pow_two q11EdgeS003G008082F02LogY
  have hBridge10 : (q11EdgeS003G008082F02LogY ^ 2) = N3.frac (77913287062471332056025) (3685991968694299885554649) := hBridge9.trans hBridge8
  have hInt11 : (50079865502395561317865532085259542245554947432777024460885815575416421449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3685991968694299885554649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (184593982035120768663409298938855646974124529821676893708477585728591780308665608594241376105266401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (472971074289467751266017501342025860373945382209484991754398805015625 : Int) * (77913287062471332056025 : Int) * (184593982035120768663409298938855646974124529821676893708477585728591780308665608594241376105266401 : Int) = (36850731083360755016466043358784376429563907475105683234079028114832136980949567613500390625 : Int) * 50079865502395561317865532085259542245554947432777024460885815575416421449 * 3685991968694299885554649 := rfl
  have hBridge15 : (q11EdgeS003G008082F02LogP3 * (q11EdgeS003G008082F02LogY ^ 2)) = N3.frac (36850731083360755016466043358784376429563907475105683234079028114832136980949567613500390625) (184593982035120768663409298938855646974124529821676893708477585728591780308665608594241376105266401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (184593982035120768663409298938855646974124529821676893708477585728591780308665608594241376105266401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (184593982035120768663409298938855646974124529821676893708477585728591780308665608594241376105266401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (36850731083360755016466043358784376429563907475105683234079028114832136980949567613500390625 : Int) * 184593982035120768663409298938855646974124529821676893708477585728591780308665608594241376105266401 = (36850731083360755016466043358784376429563907475105683234079028114832136980949567613500390625 : Int) * 184593982035120768663409298938855646974124529821676893708477585728591780308665608594241376105266401 := rfl
  have hBridge19 : (q11EdgeS003G008082F02LogP3 * (q11EdgeS003G008082F02LogY ^ 2)) = q11EdgeS003G008082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G008082F02LogY ^ 2) 3 q11EdgeS003G008082F02LogP3 q11EdgeS003G008082F02LogP4 q11EdgeS003G008082F02LogP3_exact hBridge19
theorem q11EdgeS003G008082F02LogP5_exact : (q11EdgeS003G008082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G008082F02LogP5 := by
  have hBridge1 : q11EdgeS003G008082F02LogP5 = N3.frac (2871161589359821688150520173317013053063171983469510621708814286887765828208327297736409597374864485410421884765625) (680411935250755027804374054571047217037635922727350107270058648653637208883514292803234982284136946819582763124073789048249) := rfl
  have hBridge2 : q11EdgeS003G008082F02LogP4 = N3.frac (36850731083360755016466043358784376429563907475105683234079028114832136980949567613500390625) (184593982035120768663409298938855646974124529821676893708477585728591780308665608594241376105266401) := rfl
  have hBridge3 : q11EdgeS003G008082F02LogY = N3.frac (-279129516645) (1919893738907) := rfl
  have hInt4 : (1919893738907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1919893738907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3685991968694299885554649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-279129516645 : Int) * (-279129516645 : Int) * (3685991968694299885554649 : Int) = (77913287062471332056025 : Int) * 1919893738907 * 1919893738907 := rfl
  have hBridge8 : (q11EdgeS003G008082F02LogY * q11EdgeS003G008082F02LogY) = N3.frac (77913287062471332056025) (3685991968694299885554649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G008082F02LogY ^ 2) = (q11EdgeS003G008082F02LogY * q11EdgeS003G008082F02LogY) := pow_two q11EdgeS003G008082F02LogY
  have hBridge10 : (q11EdgeS003G008082F02LogY ^ 2) = N3.frac (77913287062471332056025) (3685991968694299885554649) := hBridge9.trans hBridge8
  have hInt11 : (184593982035120768663409298938855646974124529821676893708477585728591780308665608594241376105266401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3685991968694299885554649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (680411935250755027804374054571047217037635922727350107270058648653637208883514292803234982284136946819582763124073789048249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (36850731083360755016466043358784376429563907475105683234079028114832136980949567613500390625 : Int) * (77913287062471332056025 : Int) * (680411935250755027804374054571047217037635922727350107270058648653637208883514292803234982284136946819582763124073789048249 : Int) = (2871161589359821688150520173317013053063171983469510621708814286887765828208327297736409597374864485410421884765625 : Int) * 184593982035120768663409298938855646974124529821676893708477585728591780308665608594241376105266401 * 3685991968694299885554649 := rfl
  have hBridge15 : (q11EdgeS003G008082F02LogP4 * (q11EdgeS003G008082F02LogY ^ 2)) = N3.frac (2871161589359821688150520173317013053063171983469510621708814286887765828208327297736409597374864485410421884765625) (680411935250755027804374054571047217037635922727350107270058648653637208883514292803234982284136946819582763124073789048249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (680411935250755027804374054571047217037635922727350107270058648653637208883514292803234982284136946819582763124073789048249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (680411935250755027804374054571047217037635922727350107270058648653637208883514292803234982284136946819582763124073789048249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2871161589359821688150520173317013053063171983469510621708814286887765828208327297736409597374864485410421884765625 : Int) * 680411935250755027804374054571047217037635922727350107270058648653637208883514292803234982284136946819582763124073789048249 = (2871161589359821688150520173317013053063171983469510621708814286887765828208327297736409597374864485410421884765625 : Int) * 680411935250755027804374054571047217037635922727350107270058648653637208883514292803234982284136946819582763124073789048249 := rfl
  have hBridge19 : (q11EdgeS003G008082F02LogP4 * (q11EdgeS003G008082F02LogY ^ 2)) = q11EdgeS003G008082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G008082F02LogY ^ 2) 4 q11EdgeS003G008082F02LogP4 q11EdgeS003G008082F02LogP5 q11EdgeS003G008082F02LogP4_exact hBridge19
theorem q11EdgeS003G008082F02LogP6_exact : (q11EdgeS003G008082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G008082F02LogP6 := by
  have hBridge1 : q11EdgeS003G008082F02LogP6 = N3.frac (223701637114533222493097893648073801784674704274747927069033798264163912985733286753615791616747892539163348514835472977752987656494140625) (2507992928738029027197155901859118461351808836993858579025550378563382159281278409262560525275125774605900009176584275472733610915749943173187259601) := rfl
  have hBridge2 : q11EdgeS003G008082F02LogP5 = N3.frac (2871161589359821688150520173317013053063171983469510621708814286887765828208327297736409597374864485410421884765625) (680411935250755027804374054571047217037635922727350107270058648653637208883514292803234982284136946819582763124073789048249) := rfl
  have hBridge3 : q11EdgeS003G008082F02LogY = N3.frac (-279129516645) (1919893738907) := rfl
  have hInt4 : (1919893738907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1919893738907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3685991968694299885554649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-279129516645 : Int) * (-279129516645 : Int) * (3685991968694299885554649 : Int) = (77913287062471332056025 : Int) * 1919893738907 * 1919893738907 := rfl
  have hBridge8 : (q11EdgeS003G008082F02LogY * q11EdgeS003G008082F02LogY) = N3.frac (77913287062471332056025) (3685991968694299885554649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G008082F02LogY ^ 2) = (q11EdgeS003G008082F02LogY * q11EdgeS003G008082F02LogY) := pow_two q11EdgeS003G008082F02LogY
  have hBridge10 : (q11EdgeS003G008082F02LogY ^ 2) = N3.frac (77913287062471332056025) (3685991968694299885554649) := hBridge9.trans hBridge8
  have hInt11 : (680411935250755027804374054571047217037635922727350107270058648653637208883514292803234982284136946819582763124073789048249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3685991968694299885554649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2507992928738029027197155901859118461351808836993858579025550378563382159281278409262560525275125774605900009176584275472733610915749943173187259601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2871161589359821688150520173317013053063171983469510621708814286887765828208327297736409597374864485410421884765625 : Int) * (77913287062471332056025 : Int) * (2507992928738029027197155901859118461351808836993858579025550378563382159281278409262560525275125774605900009176584275472733610915749943173187259601 : Int) = (223701637114533222493097893648073801784674704274747927069033798264163912985733286753615791616747892539163348514835472977752987656494140625 : Int) * 680411935250755027804374054571047217037635922727350107270058648653637208883514292803234982284136946819582763124073789048249 * 3685991968694299885554649 := rfl
  have hBridge15 : (q11EdgeS003G008082F02LogP5 * (q11EdgeS003G008082F02LogY ^ 2)) = N3.frac (223701637114533222493097893648073801784674704274747927069033798264163912985733286753615791616747892539163348514835472977752987656494140625) (2507992928738029027197155901859118461351808836993858579025550378563382159281278409262560525275125774605900009176584275472733610915749943173187259601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2507992928738029027197155901859118461351808836993858579025550378563382159281278409262560525275125774605900009176584275472733610915749943173187259601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2507992928738029027197155901859118461351808836993858579025550378563382159281278409262560525275125774605900009176584275472733610915749943173187259601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (223701637114533222493097893648073801784674704274747927069033798264163912985733286753615791616747892539163348514835472977752987656494140625 : Int) * 2507992928738029027197155901859118461351808836993858579025550378563382159281278409262560525275125774605900009176584275472733610915749943173187259601 = (223701637114533222493097893648073801784674704274747927069033798264163912985733286753615791616747892539163348514835472977752987656494140625 : Int) * 2507992928738029027197155901859118461351808836993858579025550378563382159281278409262560525275125774605900009176584275472733610915749943173187259601 := rfl
  have hBridge19 : (q11EdgeS003G008082F02LogP5 * (q11EdgeS003G008082F02LogY ^ 2)) = q11EdgeS003G008082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G008082F02LogY ^ 2) 5 q11EdgeS003G008082F02LogP5 q11EdgeS003G008082F02LogP6 q11EdgeS003G008082F02LogP5_exact hBridge19
def q11EdgeS003G008082F02LogPositive : QI := ⟨((3488623663273 : Rat) / 1099511627776), ((1744311831667 : Rat) / 549755813888)⟩
theorem q11EdgeS003G008082F02LogPositive_exact : logPos q11EdgeS003G008082F02LogArgument q11EdgeS003G008082F02LogK = q11EdgeS003G008082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G008082F02LogArgument q11EdgeS003G008082F02LogK q11EdgeS003G008082F02LogDown q11EdgeS003G008082F02LogUp q11EdgeS003G008082F02LogY q11EdgeS003G008082F02LogH0 q11EdgeS003G008082F02LogP6 q11EdgeS003G008082F02LogPositive
    q11EdgeS003G008082F02LogDown_exact q11EdgeS003G008082F02LogUp_exact q11EdgeS003G008082F02LogY_exact q11EdgeS003G008082F02LogH0_exact q11EdgeS003G008082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G008082F02LogDown = N3.frac (820382111131) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G008082F02LogUp = N3.frac (205095527783) (274877906944) := rfl
  have hBridge6 : q11EdgeS003G008082F02LogY = N3.frac (-279129516645) (1919893738907) := rfl
  have hBridge7 : q11EdgeS003G008082F02LogH0 = N3.frac (7537945561826742165781386363902840481365417851982308547162862233874165885348349839756488029499028631977737075772044278104164) (7484531287758305305848114600281519387413995150000851179970645135190009297718657220835584805125506415015410394364811679530739) := rfl
  have hBridge8 : q11EdgeS003G008082F02LogP6 = N3.frac (223701637114533222493097893648073801784674704274747927069033798264163912985733286753615791616747892539163348514835472977752987656494140625) (2507992928738029027197155901859118461351808836993858579025550378563382159281278409262560525275125774605900009176584275472733610915749943173187259601) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (820382111131 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 820382111130 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G008082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1919893738907 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1919893738906 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-279129516645 : Int) * 1 < (0 : Int) * 1919893738907 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 279129516644 rfl
  have hBridge16 : q11EdgeS003G008082F02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G008082F02LogY) = N3.frac (279129516645) (1919893738907) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-279129516645) (1919893738907))
  have hInt18 : (1919893738907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (7484531287758305305848114600281519387413995150000851179970645135190009297718657220835584805125506415015410394364811679530739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (14369504758020716292186752912591102051477063386433498476146324639104837428469166117081544494226285488515749908060089658769212777946762273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-279129516645 : Int) * (7537945561826742165781386363902840481365417851982308547162862233874165885348349839756488029499028631977737075772044278104164 : Int) * (14369504758020716292186752912591102051477063386433498476146324639104837428469166117081544494226285488515749908060089658769212777946762273 : Int) = (-2104063101169021503969598834494193939306068214642275939860821921436020869329833378219591708176792363540961340361146459550753254281809780 : Int) * 1919893738907 * 7484531287758305305848114600281519387413995150000851179970645135190009297718657220835584805125506415015410394364811679530739 := rfl
  have hBridge22 : (q11EdgeS003G008082F02LogY * q11EdgeS003G008082F02LogH0) = N3.frac (-2104063101169021503969598834494193939306068214642275939860821921436020869329833378219591708176792363540961340361146459550753254281809780) (14369504758020716292186752912591102051477063386433498476146324639104837428469166117081544494226285488515749908060089658769212777946762273) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (14369504758020716292186752912591102051477063386433498476146324639104837428469166117081544494226285488515749908060089658769212777946762273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14369504758020716292186752912591102051477063386433498476146324639104837428469166117081544494226285488515749908060089658769212777946762273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-2104063101169021503969598834494193939306068214642275939860821921436020869329833378219591708176792363540961340361146459550753254281809780 : Int) * (14369504758020716292186752912591102051477063386433498476146324639104837428469166117081544494226285488515749908060089658769212777946762273 : Int) = (-4208126202338043007939197668988387878612136429284551879721643842872041738659666756439183416353584727081922680722292919101506508563619560 : Int) * 1 * 14369504758020716292186752912591102051477063386433498476146324639104837428469166117081544494226285488515749908060089658769212777946762273 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G008082F02LogY * q11EdgeS003G008082F02LogH0)) = N3.frac (-4208126202338043007939197668988387878612136429284551879721643842872041738659666756439183416353584727081922680722292919101506508563619560) (14369504758020716292186752912591102051477063386433498476146324639104837428469166117081544494226285488515749908060089658769212777946762273) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1919893738907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2507992928738029027197155901859118461351808836993858579025550378563382159281278409262560525275125774605900009176584275472733610915749943173187259601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4815079921107171758143443635056884495135753245563662445482162044983541037062032617045910667522847098252805923039817995032530187193046146572643267667421122996107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (279129516645 : Int) * (223701637114533222493097893648073801784674704274747927069033798264163912985733286753615791616747892539163348514835472977752987656494140625 : Int) * (4815079921107171758143443635056884495135753245563662445482162044983541037062032617045910667522847098252805923039817995032530187193046146572643267667421122996107 : Int) = (62441729840474850899292656902654456027443788572768704161995115656644513056759571112423957120021882331279067203645704183980150282761860767930908203125 : Int) * 1919893738907 * 2507992928738029027197155901859118461351808836993858579025550378563382159281278409262560525275125774605900009176584275472733610915749943173187259601 := rfl
  have hBridge32 : ((-q11EdgeS003G008082F02LogY) * q11EdgeS003G008082F02LogP6) = N3.frac (62441729840474850899292656902654456027443788572768704161995115656644513056759571112423957120021882331279067203645704183980150282761860767930908203125) (4815079921107171758143443635056884495135753245563662445482162044983541037062032617045910667522847098252805923039817995032530187193046146572643267667421122996107) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1919893738907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1919893738907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3685991968694299885554649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-279129516645 : Int) * (-279129516645 : Int) * (3685991968694299885554649 : Int) = (77913287062471332056025 : Int) * 1919893738907 * 1919893738907 := rfl
  have hBridge37 : (q11EdgeS003G008082F02LogY * q11EdgeS003G008082F02LogY) = N3.frac (77913287062471332056025) (3685991968694299885554649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G008082F02LogY ^ 2) = (q11EdgeS003G008082F02LogY * q11EdgeS003G008082F02LogY) := pow_two q11EdgeS003G008082F02LogY
  have hBridge39 : (q11EdgeS003G008082F02LogY ^ 2) = N3.frac (77913287062471332056025) (3685991968694299885554649) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3685991968694299885554649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3685991968694299885554649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3685991968694299885554649 - (77913287062471332056025 : Int) * 1) * (3685991968694299885554649 : Int) = (3608078681631828553498624 : Int) * 1 * 3685991968694299885554649 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G008082F02LogY ^ 2)) = N3.frac (3608078681631828553498624) (3685991968694299885554649) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (4815079921107171758143443635056884495135753245563662445482162044983541037062032617045910667522847098252805923039817995032530187193046146572643267667421122996107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3685991968694299885554649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4713300343911061237812746755810346792839641449020389147044072490342494264254027487042581392634187144335375130242019211118084371960860866058159543925046123692032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3608078681631828553498624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (62441729840474850899292656902654456027443788572768704161995115656644513056759571112423957120021882331279067203645704183980150282761860767930908203125 : Int) * 3685991968694299885554649 * (4713300343911061237812746755810346792839641449020389147044072490342494264254027487042581392634187144335375130242019211118084371960860866058159543925046123692032 : Int) = (62441729840474850899292656902654456027443788572768704161995115656644513056759571112423957120021882331279067203645704183980150282761860767930908203125 : Int) * 4815079921107171758143443635056884495135753245563662445482162044983541037062032617045910667522847098252805923039817995032530187193046146572643267667421122996107 * (3608078681631828553498624 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G008082F02LogY) * q11EdgeS003G008082F02LogP6) / ((1 : Rat) - (q11EdgeS003G008082F02LogY ^ 2))) = N3.frac (62441729840474850899292656902654456027443788572768704161995115656644513056759571112423957120021882331279067203645704183980150282761860767930908203125) (4713300343911061237812746755810346792839641449020389147044072490342494264254027487042581392634187144335375130242019211118084371960860866058159543925046123692032) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4713300343911061237812746755810346792839641449020389147044072490342494264254027487042581392634187144335375130242019211118084371960860866058159543925046123692032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2356650171955530618906373377905173396419820724510194573522036245171247132127013743521290696317093572167687565121009605559042185980430433029079771962523061846016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (62441729840474850899292656902654456027443788572768704161995115656644513056759571112423957120021882331279067203645704183980150282761860767930908203125 : Int) * (2356650171955530618906373377905173396419820724510194573522036245171247132127013743521290696317093572167687565121009605559042185980430433029079771962523061846016 : Int) = (62441729840474850899292656902654456027443788572768704161995115656644513056759571112423957120021882331279067203645704183980150282761860767930908203125 : Int) * 1 * 4713300343911061237812746755810346792839641449020389147044072490342494264254027487042581392634187144335375130242019211118084371960860866058159543925046123692032 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G008082F02LogY) * q11EdgeS003G008082F02LogP6) / ((1 : Rat) - (q11EdgeS003G008082F02LogY ^ 2)))) = N3.frac (62441729840474850899292656902654456027443788572768704161995115656644513056759571112423957120021882331279067203645704183980150282761860767930908203125) (2356650171955530618906373377905173396419820724510194573522036245171247132127013743521290696317093572167687565121009605559042185980430433029079771962523061846016) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge61 : (q11EdgeS003G008082F02LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS003G008082F02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G008082F02LogK : Rat) = N3.frac (5) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G008082F02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((205095527783 : Int) * 1099511627776 - (820382111131 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS003G008082F02LogUp - q11EdgeS003G008082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (820382111131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (820382111131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (820382111131 : Int) = (1 : Int) * 1099511627776 * (820382111131 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G008082F02LogUp - q11EdgeS003G008082F02LogDown) / q11EdgeS003G008082F02LogDown) = N3.frac (1) (820382111131) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (14369504758020716292186752912591102051477063386433498476146324639104837428469166117081544494226285488515749908060089658769212777946762273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2356650171955530618906373377905173396419820724510194573522036245171247132127013743521290696317093572167687565121009605559042185980430433029079771962523061846016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (2356650171955530618906373377905173396419820724510194573522036245171247132127013743521290696317093572167687565121009605559042185980430433029079771962523061846016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-4208126202338043007939197668988387878612136429284551879721643842872041738659666756439183416353584727081922680722292919101506508563619560 : Int) * 2356650171955530618906373377905173396419820724510194573522036245171247132127013743521290696317093572167687565121009605559042185980430433029079771962523061846016 - (62441729840474850899292656902654456027443788572768704161995115656644513056759571112423957120021882331279067203645704183980150282761860767930908203125 : Int) * 14369504758020716292186752912591102051477063386433498476146324639104837428469166117081544494226285488515749908060089658769212777946762273) * (2356650171955530618906373377905173396419820724510194573522036245171247132127013743521290696317093572167687565121009605559042185980430433029079771962523061846016 : Int) = (-690147747347541712729994691980860487509374724391669581563708818619952582779264675505569003097638783435044697380162508731943306602237567035057487875354677270645 : Int) * 14369504758020716292186752912591102051477063386433498476146324639104837428469166117081544494226285488515749908060089658769212777946762273 * 2356650171955530618906373377905173396419820724510194573522036245171247132127013743521290696317093572167687565121009605559042185980430433029079771962523061846016 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G008082F02LogY * q11EdgeS003G008082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G008082F02LogY) * q11EdgeS003G008082F02LogP6) / ((1 : Rat) - (q11EdgeS003G008082F02LogY ^ 2))))) = N3.frac (-690147747347541712729994691980860487509374724391669581563708818619952582779264675505569003097638783435044697380162508731943306602237567035057487875354677270645) (2356650171955530618906373377905173396419820724510194573522036245171247132127013743521290696317093572167687565121009605559042185980430433029079771962523061846016) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G008082F02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (2356650171955530618906373377905173396419820724510194573522036245171247132127013743521290696317093572167687565121009605559042185980430433029079771962523061846016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (224747674174836217775952661314503993646604607058543641426280617253422463619901060440186566955289227692383533966160736614135950658839267065914132305385881600000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-690147747347541712729994691980860487509374724391669581563708818619952582779264675505569003097638783435044697380162508731943306602237567035057487875354677270645 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 2356650171955530618906373377905173396419820724510194573522036245171247132127013743521290696317093572167687565121009605559042185980430433029079771962523061846016) * (224747674174836217775952661314503993646604607058543641426280617253422463619901060440186566955289227692383533966160736614135950658839267065914132305385881600000000000000000000 : Int) = (713098465341366768396317625471982908669466817457579445454068347795447822061241574569962838865825003020109427462691926079197318089060962926980105726769618997446709550974682011 : Int) * 2356650171955530618906373377905173396419820724510194573522036245171247132127013743521290696317093572167687565121009605559042185980430433029079771962523061846016 * 200000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G008082F02LogY * q11EdgeS003G008082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G008082F02LogY) * q11EdgeS003G008082F02LogP6) / ((1 : Rat) - (q11EdgeS003G008082F02LogY ^ 2))))) + ((q11EdgeS003G008082F02LogK : Rat) * L2.lo)) = N3.frac (713098465341366768396317625471982908669466817457579445454068347795447822061241574569962838865825003020109427462691926079197318089060962926980105726769618997446709550974682011) (224747674174836217775952661314503993646604607058543641426280617253422463619901060440186566955289227692383533966160736614135950658839267065914132305385881600000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (14369504758020716292186752912591102051477063386433498476146324639104837428469166117081544494226285488515749908060089658769212777946762273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2356650171955530618906373377905173396419820724510194573522036245171247132127013743521290696317093572167687565121009605559042185980430433029079771962523061846016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (2356650171955530618906373377905173396419820724510194573522036245171247132127013743521290696317093572167687565121009605559042185980430433029079771962523061846016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-4208126202338043007939197668988387878612136429284551879721643842872041738659666756439183416353584727081922680722292919101506508563619560 : Int) * 2356650171955530618906373377905173396419820724510194573522036245171247132127013743521290696317093572167687565121009605559042185980430433029079771962523061846016 + (62441729840474850899292656902654456027443788572768704161995115656644513056759571112423957120021882331279067203645704183980150282761860767930908203125 : Int) * 14369504758020716292186752912591102051477063386433498476146324639104837428469166117081544494226285488515749908060089658769212777946762273) * (2356650171955530618906373377905173396419820724510194573522036245171247132127013743521290696317093572167687565121009605559042185980430433029079771962523061846016 : Int) = (-690147747222658253049044990182275173704065812336782004418171410295962351465975649392049860872790869195000932717604374324651898234277266469533766339492860864395 : Int) * 14369504758020716292186752912591102051477063386433498476146324639104837428469166117081544494226285488515749908060089658769212777946762273 * 2356650171955530618906373377905173396419820724510194573522036245171247132127013743521290696317093572167687565121009605559042185980430433029079771962523061846016 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G008082F02LogY * q11EdgeS003G008082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G008082F02LogY) * q11EdgeS003G008082F02LogP6) / ((1 : Rat) - (q11EdgeS003G008082F02LogY ^ 2))))) = N3.frac (-690147747222658253049044990182275173704065812336782004418171410295962351465975649392049860872790869195000932717604374324651898234277266469533766339492860864395) (2356650171955530618906373377905173396419820724510194573522036245171247132127013743521290696317093572167687565121009605559042185980430433029079771962523061846016) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (2356650171955530618906373377905173396419820724510194573522036245171247132127013743521290696317093572167687565121009605559042185980430433029079771962523061846016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (820382111131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (2356650171955530618906373377905173396419820724510194573522036245171247132127013743521290696317093572167687565121009605559042185980430433029079771962523061846016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-690147747222658253049044990182275173704065812336782004418171410295962351465975649392049860872790869195000932717604374324651898234277266469533766339492860864395 : Int) * 820382111131 + (1 : Int) * 2356650171955530618906373377905173396419820724510194573522036245171247132127013743521290696317093572167687565121009605559042185980430433029079771962523061846016) * (2356650171955530618906373377905173396419820724510194573522036245171247132127013743521290696317093572167687565121009605559042185980430433029079771962523061846016 : Int) = (-690147747219785628036894747498211220990337275670870499161963078146020158572975304747596773090751292034023675664665458045447448866434749826952976626428290738059 : Int) * 2356650171955530618906373377905173396419820724510194573522036245171247132127013743521290696317093572167687565121009605559042185980430433029079771962523061846016 * 820382111131 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G008082F02LogY * q11EdgeS003G008082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G008082F02LogY) * q11EdgeS003G008082F02LogP6) / ((1 : Rat) - (q11EdgeS003G008082F02LogY ^ 2))))) + ((q11EdgeS003G008082F02LogUp - q11EdgeS003G008082F02LogDown) / q11EdgeS003G008082F02LogDown)) = N3.frac (-690147747219785628036894747498211220990337275670870499161963078146020158572975304747596773090751292034023675664665458045447448866434749826952976626428290738059) (2356650171955530618906373377905173396419820724510194573522036245171247132127013743521290696317093572167687565121009605559042185980430433029079771962523061846016) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G008082F02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (2356650171955530618906373377905173396419820724510194573522036245171247132127013743521290696317093572167687565121009605559042185980430433029079771962523061846016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (224747674174836217775952661314503993646604607058543641426280617253422463619901060440186566955289227692383533966160736614135950658839267065914132305385881600000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-690147747219785628036894747498211220990337275670870499161963078146020158572975304747596773090751292034023675664665458045447448866434749826952976626428290738059 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 2356650171955530618906373377905173396419820724510194573522036245171247132127013743521290696317093572167687565121009605559042185980430433029079771962523061846016) * (224747674174836217775952661314503993646604607058543641426280617253422463619901060440186566955289227692383533966160736614135950658839267065914132305385881600000000000000000000 : Int) = (713098465353550538071084470730927126314498681205207175764875084178550563023641968245178413670848440531422625094249630866197430199333166871748984871326478843345471191505517669 : Int) * 2356650171955530618906373377905173396419820724510194573522036245171247132127013743521290696317093572167687565121009605559042185980430433029079771962523061846016 * 100000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G008082F02LogY * q11EdgeS003G008082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G008082F02LogY) * q11EdgeS003G008082F02LogP6) / ((1 : Rat) - (q11EdgeS003G008082F02LogY ^ 2))))) + ((q11EdgeS003G008082F02LogUp - q11EdgeS003G008082F02LogDown) / q11EdgeS003G008082F02LogDown)) + ((q11EdgeS003G008082F02LogK : Rat) * L2.hi)) = N3.frac (713098465353550538071084470730927126314498681205207175764875084178550563023641968245178413670848440531422625094249630866197430199333166871748984871326478843345471191505517669) (224747674174836217775952661314503993646604607058543641426280617253422463619901060440186566955289227692383533966160736614135950658839267065914132305385881600000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (224747674174836217775952661314503993646604607058543641426280617253422463619901060440186566955289227692383533966160736614135950658839267065914132305385881600000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (3488623663273 : Int) * 224747674174836217775952661314503993646604607058543641426280617253422463619901060440186566955289227692383533966160736614135950658839267065914132305385881600000000000000000000 ≤ (713098465341366768396317625471982908669466817457579445454068347795447822061241574569962838865825003020109427462691926079197318089060962926980105726769618997446709550974682011 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 149951495728011384580654311210520758026198375150046988221453087101917476324085042066451212362592025214505367803849840510847357554142879932556266779318329407258665278595137536 rfl
  have hInt115 : (713098465341366768396317625471982908669466817457579445454068347795447822061241574569962838865825003020109427462691926079197318089060962926980105726769618997446709550974682011 : Int) * 1099511627776 < ((3488623663273 : Int)+1) * 224747674174836217775952661314503993646604607058543641426280617253422463619901060440186566955289227692383533966160736614135950658839267065914132305385881600000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 74796178446824833195298350103983235620406231908496653204827530151504987295816018373735354592697202477878166162310896103288593104696387133357865526067552192741334721404862463 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G008082F02LogY * q11EdgeS003G008082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G008082F02LogY) * q11EdgeS003G008082F02LogP6) / ((1 : Rat) - (q11EdgeS003G008082F02LogY ^ 2))))) + ((q11EdgeS003G008082F02LogK : Rat) * L2.lo))) = N3.frac (3488623663273) 1099511627776 := root129_rdn_cert (3488623663273 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (224747674174836217775952661314503993646604607058543641426280617253422463619901060440186566955289227692383533966160736614135950658839267065914132305385881600000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((3488623663334 : Int)-1) * 224747674174836217775952661314503993646604607058543641426280617253422463619901060440186566955289227692383533966160736614135950658839267065914132305385881600000000000000000000 < (713098465353550538071084470730927126314498681205207175764875084178550563023641968245178413670848440531422625094249630866197430199333166871748984871326478843345471191505517669 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 61287472788598461961559598412087007771131364148877626976033508912699321229513137234070794940230706897093226663166273922571687783665564316439707807405362489945956327719174143 rfl
  have hInt119 : (713098465353550538071084470730927126314498681205207175764875084178550563023641968245178413670848440531422625094249630866197430199333166871748984871326478843345471191505517669 : Int) * 1099511627776 ≤ (3488623663334 : Int) * 224747674174836217775952661314503993646604607058543641426280617253422463619901060440186566955289227692383533966160736614135950658839267065914132305385881600000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 163460201386237755814393062902416985875473242909666014450247108340723142390387923206115772015058520795290307302994462691564262875173702749474424497980519110054043672280825856 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G008082F02LogY * q11EdgeS003G008082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G008082F02LogY) * q11EdgeS003G008082F02LogP6) / ((1 : Rat) - (q11EdgeS003G008082F02LogY ^ 2))))) + ((q11EdgeS003G008082F02LogUp - q11EdgeS003G008082F02LogDown) / q11EdgeS003G008082F02LogDown)) + ((q11EdgeS003G008082F02LogK : Rat) * L2.hi))) = N3.frac (3488623663334) 1099511627776 := root129_rup_cert (3488623663334 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G008082F02LogPositive.lo = N3.frac (3488623663273) (1099511627776) := rfl
  have hBridge122 : q11EdgeS003G008082F02LogPositive.hi = N3.frac (1744311831667) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (3488623663273 : Int) * 1099511627776 = (3488623663273 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G008082F02LogY * q11EdgeS003G008082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G008082F02LogY) * q11EdgeS003G008082F02LogP6) / ((1 : Rat) - (q11EdgeS003G008082F02LogY ^ 2))))) + ((q11EdgeS003G008082F02LogK : Rat) * L2.lo))) = q11EdgeS003G008082F02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (3488623663334 : Int) * 549755813888 = (1744311831667 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G008082F02LogY * q11EdgeS003G008082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G008082F02LogY) * q11EdgeS003G008082F02LogP6) / ((1 : Rat) - (q11EdgeS003G008082F02LogY ^ 2))))) + ((q11EdgeS003G008082F02LogUp - q11EdgeS003G008082F02LogDown) / q11EdgeS003G008082F02LogDown)) + ((q11EdgeS003G008082F02LogK : Rat) * L2.hi))) = q11EdgeS003G008082F02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G008082F02LogValue : QI := ⟨((3488623663273 : Rat) / 1099511627776), ((1744311831667 : Rat) / 549755813888)⟩
theorem q11EdgeS003G008082F02LogValue_exact : logI q11EdgeS003G008082F02LogArgument = q11EdgeS003G008082F02LogValue := by
  refine q11LogI082_exact q11EdgeS003G008082F02LogArgument q11EdgeS003G008082F02LogK q11EdgeS003G008082F02LogPositive q11EdgeS003G008082F02LogValue q11EdgeS003G008082F02LogK_exact q11EdgeS003G008082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G008082F02LogArgument = N3.frac (9742626191929701480528550715965721) (408046546151576629896168025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (408046546151576629896168025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 408046546151576629896168024999999 rfl
  have hInt7 : (0 : Int) * 408046546151576629896168025000000 < (9742626191929701480528550715965721 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9742626191929701480528550715965720 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G008082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G008082F02LogPositive.lo = N3.frac (3488623663273) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G008082F02LogPositive.hi = N3.frac (1744311831667) (549755813888) := rfl
  have hBridge11 : q11EdgeS003G008082F02LogValue.lo = N3.frac (3488623663273) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G008082F02LogValue.hi = N3.frac (1744311831667) (549755813888) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3488623663273 : Int) * 1099511627776 = (3488623663273 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G008082F02LogPositive.lo = q11EdgeS003G008082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1744311831667 : Int) * 549755813888 = (1744311831667 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS003G008082F02LogPositive.hi = q11EdgeS003G008082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G008082F02AtanMagnitude : Rat := ((98598340744685189 : Rat) / 4581854900000000)
def q11EdgeS003G008082F02AtanReduced : Rat := ((4581854900000000 : Rat) / 98598340744685189)
def q11EdgeS003G008082F02AtanRatio : Rat := ((4581854900000000 : Rat) / 98598340744685189)
def q11EdgeS003G008082F02AtanDown : Rat := ((25547096945 : Rat) / 549755813888)
def q11EdgeS003G008082F02AtanUp : Rat := ((51094193891 : Rat) / 1099511627776)
def q11EdgeS003G008082F02AtanIndex : Nat := 0
theorem q11EdgeS003G008082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G008082F02AtanArgument = q11EdgeS003G008082F02AtanMagnitude := by
  have hBridge1 : q11EdgeS003G008082F02AtanArgument = N3.frac (98598340744685189) (4581854900000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (4581854900000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4581854899999999 rfl
  have hInt5 : (0 : Int) * 4581854900000000 ≤ (98598340744685189 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 98598340744685189 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G008082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G008082F02AtanMagnitude = N3.frac (98598340744685189) (4581854900000000) := rfl
  have hInt8 : (4581854900000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4581854900000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (98598340744685189 : Int) * 4581854900000000 = (98598340744685189 : Int) * 4581854900000000 := rfl
  have hBridge11 : q11EdgeS003G008082F02AtanArgument = q11EdgeS003G008082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G008082F02AtanReduced_exact : q11AtanPArg082 q11EdgeS003G008082F02AtanMagnitude = q11EdgeS003G008082F02AtanReduced := by
  have hBridge1 : q11EdgeS003G008082F02AtanMagnitude = N3.frac (98598340744685189) (4581854900000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (4581854900000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4581854899999999 rfl
  have hInt5 : (1 : Int) * 4581854900000000 < (98598340744685189 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 94016485844685188 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G008082F02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4581854900000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (98598340744685189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (98598340744685189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 4581854900000000 * (98598340744685189 : Int) = (4581854900000000 : Int) * 1 * (98598340744685189 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G008082F02AtanMagnitude) = N3.frac (4581854900000000) (98598340744685189) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G008082F02AtanReduced = N3.frac (4581854900000000) (98598340744685189) := rfl
  have hInt14 : (98598340744685189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (98598340744685189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (4581854900000000 : Int) * 98598340744685189 = (4581854900000000 : Int) * 98598340744685189 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G008082F02AtanMagnitude) = q11EdgeS003G008082F02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G008082F02AtanIndex_exact : atIdx q11EdgeS003G008082F02AtanReduced = q11EdgeS003G008082F02AtanIndex := by
  have hBridge1 : q11EdgeS003G008082F02AtanReduced = N3.frac (4581854900000000) (98598340744685189) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (98598340744685189 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 98598340744685188 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (4581854900000000 : Int) * 8 < (1 : Int) * 98598340744685189 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 61943501544685188 rfl
  have hBridge13 : q11EdgeS003G008082F02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS003G008082F02AtanIndex]
theorem q11EdgeS003G008082F02AtanRatio_exact : (q11EdgeS003G008082F02AtanReduced - (q11EdgeS003G008082F02AtanIndex : Rat) / 4) / (1 + q11EdgeS003G008082F02AtanReduced * ((q11EdgeS003G008082F02AtanIndex : Rat) / 4)) = q11EdgeS003G008082F02AtanRatio := by
  have hBridge1 : q11EdgeS003G008082F02AtanReduced = N3.frac (4581854900000000) (98598340744685189) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS003G008082F02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS003G008082F02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS003G008082F02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G008082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (98598340744685189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (98598340744685189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((4581854900000000 : Int) * 1 - (0 : Int) * 98598340744685189) * (98598340744685189 : Int) = (4581854900000000 : Int) * 98598340744685189 * 1 := rfl
  have hBridge16 : (q11EdgeS003G008082F02AtanReduced - ((q11EdgeS003G008082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (4581854900000000) (98598340744685189) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (98598340744685189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4581854900000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 98598340744685189 * 1 := rfl
  have hBridge22 : (q11EdgeS003G008082F02AtanReduced * ((q11EdgeS003G008082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G008082F02AtanReduced * ((q11EdgeS003G008082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (98598340744685189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (98598340744685189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (4581854900000000 : Int) * 1 * (98598340744685189 : Int) = (4581854900000000 : Int) * 98598340744685189 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G008082F02AtanReduced - ((q11EdgeS003G008082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G008082F02AtanReduced * ((q11EdgeS003G008082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (4581854900000000) (98598340744685189) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G008082F02AtanRatio = N3.frac (4581854900000000) (98598340744685189) := rfl
  have hInt35 : (98598340744685189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (98598340744685189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (4581854900000000 : Int) * 98598340744685189 = (4581854900000000 : Int) * 98598340744685189 := rfl
  have hBridge38 : ((q11EdgeS003G008082F02AtanReduced - ((q11EdgeS003G008082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G008082F02AtanReduced * ((q11EdgeS003G008082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G008082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G008082F02AtanDown_exact : rdn q11EdgeS003G008082F02AtanRatio = q11EdgeS003G008082F02AtanDown := by
  have hBridge1 : q11EdgeS003G008082F02AtanRatio = N3.frac (4581854900000000) (98598340744685189) := rfl
  have hInt2 : 0 < (98598340744685189 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (51094193890 : Int) * 98598340744685189 ≤ (4581854900000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 91209668622704790 rfl
  have hInt4 : (4581854900000000 : Int) * 1099511627776 < ((51094193890 : Int)+1) * 98598340744685189 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7388672121980398 rfl
  have hBridge5 : (rdn q11EdgeS003G008082F02AtanRatio) = N3.frac (51094193890) 1099511627776 := root129_rdn_cert (51094193890 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G008082F02AtanDown = N3.frac (25547096945) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (51094193890 : Int) * 549755813888 = (25547096945 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G008082F02AtanRatio) = q11EdgeS003G008082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G008082F02AtanUp_exact : rup q11EdgeS003G008082F02AtanRatio = q11EdgeS003G008082F02AtanUp := by
  have hBridge1 : q11EdgeS003G008082F02AtanRatio = N3.frac (4581854900000000) (98598340744685189) := rfl
  have hInt2 : 0 < (98598340744685189 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((51094193891 : Int)-1) * 98598340744685189 < (4581854900000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 91209668622704789 rfl
  have hInt4 : (4581854900000000 : Int) * 1099511627776 ≤ (51094193891 : Int) * 98598340744685189 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7388672121980399 rfl
  have hBridge5 : (rup q11EdgeS003G008082F02AtanRatio) = N3.frac (51094193891) 1099511627776 := root129_rup_cert (51094193891 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G008082F02AtanUp = N3.frac (51094193891) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (51094193891 : Int) * 1099511627776 = (51094193891 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G008082F02AtanRatio) = q11EdgeS003G008082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G008082F02AtanH0 : Rat := ((1746301484088970690143432480949358532810443482161753413392001829095979109014504717063150329299162919933722208376272455457 : Rat) / (693 * 2 ^ 390))
def q11EdgeS003G008082F02AtanH1 : Rat := ((1924901128427368710104923772044216629699255673939299325748945593919768069339273399231134182041791 : Rat) / (693 * 2 ^ 312))
def q11EdgeS003G008082F02AtanH2 : Rat := ((19102180456776482515711807484947121196988446527694974114960341444441233637 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS003G008082F02AtanH3 : Rat := ((9027879764793657077653834281564043123447282547839 : Rat) / (693 * 2 ^ 156))
def q11EdgeS003G008082F02AtanH4 : Rat := ((3318672116479375175444759 : Rat) / (99 * 2 ^ 78))
def q11EdgeS003G008082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G008082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G008082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G008082F02AtanP1 : Rat := ((652654162317228333025 : Rat) / (1 * 2 ^ 78))
def q11EdgeS003G008082F02AtanP2 : Rat := ((425957455590003027806810415373820305650625 : Rat) / (1 * 2 ^ 156))
def q11EdgeS003G008082F02AtanP3 : Rat := ((278002906360871415267103677904529798134237371938693756799390625 : Rat) / (1 * 2 ^ 234))
def q11EdgeS003G008082F02AtanP4 : Rat := ((181439753972709401681869965221454646266830368450294365898306823435476697304562890625 : Rat) / (1 * 2 ^ 312))
def q11EdgeS003G008082F02AtanP5 : Rat := ((118417410640102656121430957582862367012301384917945745162614251332632285218256428489316027769244150390625 : Rat) / (1 * 2 ^ 390))
def q11EdgeS003G008082F02AtanP6 : Rat := ((77285615945091440403403355678376938355390916060379437076990363078084083864625461061891313163560612858247263223900371337890625 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS003G008082F02AtanH6_exact : hsum (-q11EdgeS003G008082F02AtanDown ^ 2) 6 0 = q11EdgeS003G008082F02AtanH6 := by
  have hBridge1 : q11EdgeS003G008082F02AtanDown = N3.frac (25547096945) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25547096945 : Int) * (25547096945 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (652654162317228333025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G008082F02AtanDown * q11EdgeS003G008082F02AtanDown) = N3.frac (652654162317228333025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082F02AtanDown ^ 2) = (q11EdgeS003G008082F02AtanDown * q11EdgeS003G008082F02AtanDown) := pow_two q11EdgeS003G008082F02AtanDown
  have hBridge8 : (q11EdgeS003G008082F02AtanDown ^ 2) = N3.frac (652654162317228333025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G008082F02AtanDown ^ 2)) = N3.frac (-652654162317228333025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (652654162317228333025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G008082F02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G008082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G008082F02AtanH5_exact : hsum (-q11EdgeS003G008082F02AtanDown ^ 2) 5 1 = q11EdgeS003G008082F02AtanH5 := by
  have hBridge1 : q11EdgeS003G008082F02AtanDown = N3.frac (25547096945) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25547096945 : Int) * (25547096945 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (652654162317228333025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G008082F02AtanDown * q11EdgeS003G008082F02AtanDown) = N3.frac (652654162317228333025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082F02AtanDown ^ 2) = (q11EdgeS003G008082F02AtanDown * q11EdgeS003G008082F02AtanDown) := pow_two q11EdgeS003G008082F02AtanDown
  have hBridge8 : (q11EdgeS003G008082F02AtanDown ^ 2) = N3.frac (652654162317228333025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G008082F02AtanDown ^ 2)) = N3.frac (-652654162317228333025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (652654162317228333025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G008082F02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G008082F02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-652654162317228333025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G008082F02AtanDown ^ 2)) * q11EdgeS003G008082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G008082F02AtanDown ^ 2)) * q11EdgeS003G008082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G008082F02AtanDown ^ 2)) * q11EdgeS003G008082F02AtanH6)) = q11EdgeS003G008082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G008082F02AtanDown ^ 2) 5 0 q11EdgeS003G008082F02AtanH6 q11EdgeS003G008082F02AtanH5 q11EdgeS003G008082F02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_b0162b403e23da4d : q11EdgeS003G008082F02AtanH4 = N3.frac (3318672116479375175444759) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G008082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G008082F02AtanH4_exact : hsum (-q11EdgeS003G008082F02AtanDown ^ 2) 4 2 = q11EdgeS003G008082F02AtanH4 := by
  have hBridge1 : q11EdgeS003G008082F02AtanDown = N3.frac (25547096945) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25547096945 : Int) * (25547096945 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (652654162317228333025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G008082F02AtanDown * q11EdgeS003G008082F02AtanDown) = N3.frac (652654162317228333025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082F02AtanDown ^ 2) = (q11EdgeS003G008082F02AtanDown * q11EdgeS003G008082F02AtanDown) := pow_two q11EdgeS003G008082F02AtanDown
  have hBridge8 : (q11EdgeS003G008082F02AtanDown ^ 2) = N3.frac (652654162317228333025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G008082F02AtanDown ^ 2)) = N3.frac (-652654162317228333025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (652654162317228333025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G008082F02AtanH4 = N3.frac (3318672116479375175444759) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_b0162b403e23da4d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G008082F02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-652654162317228333025 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-652654162317228333025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G008082F02AtanDown ^ 2)) * q11EdgeS003G008082F02AtanH5) = N3.frac (-652654162317228333025) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-652654162317228333025 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3318672116479375175444759 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G008082F02AtanDown ^ 2)) * q11EdgeS003G008082F02AtanH5)) = N3.frac (3318672116479375175444759) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3318672116479375175444759 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3318672116479375175444759 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G008082F02AtanDown ^ 2)) * q11EdgeS003G008082F02AtanH5)) = q11EdgeS003G008082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G008082F02AtanDown ^ 2) 4 1 q11EdgeS003G008082F02AtanH5 q11EdgeS003G008082F02AtanH4 q11EdgeS003G008082F02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_b92f981ae3802286 : q11EdgeS003G008082F02AtanH3 = N3.frac (9027879764793657077653834281564043123447282547839) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G008082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G008082F02AtanH3_exact : hsum (-q11EdgeS003G008082F02AtanDown ^ 2) 3 3 = q11EdgeS003G008082F02AtanH3 := by
  have hBridge1 : q11EdgeS003G008082F02AtanDown = N3.frac (25547096945) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25547096945 : Int) * (25547096945 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (652654162317228333025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G008082F02AtanDown * q11EdgeS003G008082F02AtanDown) = N3.frac (652654162317228333025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082F02AtanDown ^ 2) = (q11EdgeS003G008082F02AtanDown * q11EdgeS003G008082F02AtanDown) := pow_two q11EdgeS003G008082F02AtanDown
  have hBridge8 : (q11EdgeS003G008082F02AtanDown ^ 2) = N3.frac (652654162317228333025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G008082F02AtanDown ^ 2)) = N3.frac (-652654162317228333025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (652654162317228333025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G008082F02AtanH3 = N3.frac (9027879764793657077653834281564043123447282547839) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_b92f981ae3802286
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G008082F02AtanH4 = N3.frac (3318672116479375175444759) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_b0162b403e23da4d
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-652654162317228333025 : Int) * (3318672116479375175444759 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-2165945170186389818780802981136865810542865975 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G008082F02AtanDown ^ 2)) * q11EdgeS003G008082F02AtanH4) = N3.frac (-2165945170186389818780802981136865810542865975) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-2165945170186389818780802981136865810542865975 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9027879764793657077653834281564043123447282547839 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G008082F02AtanDown ^ 2)) * q11EdgeS003G008082F02AtanH4)) = N3.frac (9027879764793657077653834281564043123447282547839) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9027879764793657077653834281564043123447282547839 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9027879764793657077653834281564043123447282547839 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G008082F02AtanDown ^ 2)) * q11EdgeS003G008082F02AtanH4)) = q11EdgeS003G008082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G008082F02AtanDown ^ 2) 3 2 q11EdgeS003G008082F02AtanH4 q11EdgeS003G008082F02AtanH3 q11EdgeS003G008082F02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_e939c4cd85408d6b : q11EdgeS003G008082F02AtanH2 = N3.frac (19102180456776482515711807484947121196988446527694974114960341444441233637) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G008082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G008082F02AtanH2_exact : hsum (-q11EdgeS003G008082F02AtanDown ^ 2) 2 4 = q11EdgeS003G008082F02AtanH2 := by
  have hBridge1 : q11EdgeS003G008082F02AtanDown = N3.frac (25547096945) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25547096945 : Int) * (25547096945 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (652654162317228333025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G008082F02AtanDown * q11EdgeS003G008082F02AtanDown) = N3.frac (652654162317228333025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082F02AtanDown ^ 2) = (q11EdgeS003G008082F02AtanDown * q11EdgeS003G008082F02AtanDown) := pow_two q11EdgeS003G008082F02AtanDown
  have hBridge8 : (q11EdgeS003G008082F02AtanDown ^ 2) = N3.frac (652654162317228333025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G008082F02AtanDown ^ 2)) = N3.frac (-652654162317228333025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (652654162317228333025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G008082F02AtanH2 = N3.frac (19102180456776482515711807484947121196988446527694974114960341444441233637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_e939c4cd85408d6b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G008082F02AtanH3 = N3.frac (9027879764793657077653834281564043123447282547839) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_b92f981ae3802286
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-652654162317228333025 : Int) * (9027879764793657077653834281564043123447282547839 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-5892083305392060611467153056958671441205508632267483190035140786082975 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G008082F02AtanDown ^ 2)) * q11EdgeS003G008082F02AtanH3) = N3.frac (-5892083305392060611467153056958671441205508632267483190035140786082975) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-5892083305392060611467153056958671441205508632267483190035140786082975 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19102180456776482515711807484947121196988446527694974114960341444441233637 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G008082F02AtanDown ^ 2)) * q11EdgeS003G008082F02AtanH3)) = N3.frac (19102180456776482515711807484947121196988446527694974114960341444441233637) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19102180456776482515711807484947121196988446527694974114960341444441233637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19102180456776482515711807484947121196988446527694974114960341444441233637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G008082F02AtanDown ^ 2)) * q11EdgeS003G008082F02AtanH3)) = q11EdgeS003G008082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G008082F02AtanDown ^ 2) 2 3 q11EdgeS003G008082F02AtanH3 q11EdgeS003G008082F02AtanH2 q11EdgeS003G008082F02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_8a8eddc97bdd1b0e : q11EdgeS003G008082F02AtanH1 = N3.frac (1924901128427368710104923772044216629699255673939299325748945593919768069339273399231134182041791) (((693 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G008082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G008082F02AtanH1_exact : hsum (-q11EdgeS003G008082F02AtanDown ^ 2) 1 5 = q11EdgeS003G008082F02AtanH1 := by
  have hBridge1 : q11EdgeS003G008082F02AtanDown = N3.frac (25547096945) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25547096945 : Int) * (25547096945 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (652654162317228333025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G008082F02AtanDown * q11EdgeS003G008082F02AtanDown) = N3.frac (652654162317228333025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082F02AtanDown ^ 2) = (q11EdgeS003G008082F02AtanDown * q11EdgeS003G008082F02AtanDown) := pow_two q11EdgeS003G008082F02AtanDown
  have hBridge8 : (q11EdgeS003G008082F02AtanDown ^ 2) = N3.frac (652654162317228333025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G008082F02AtanDown ^ 2)) = N3.frac (-652654162317228333025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (652654162317228333025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G008082F02AtanH1 = N3.frac (1924901128427368710104923772044216629699255673939299325748945593919768069339273399231134182041791) (((693 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_8a8eddc97bdd1b0e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G008082F02AtanH2 = N3.frac (19102180456776482515711807484947121196988446527694974114960341444441233637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_e939c4cd85408d6b
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-652654162317228333025 : Int) * (19102180456776482515711807484947121196988446527694974114960341444441233637 : Int) * (((693 * 2 ^ 312 : Nat) : Int) : Int) = (-2493423516889997056209095632215161211778484905961572132955231888563011345601472078648013592385 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G008082F02AtanDown ^ 2)) * q11EdgeS003G008082F02AtanH2) = N3.frac (-2493423516889997056209095632215161211778484905961572132955231888563011345601472078648013592385) (((693 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 312 : Nat) : Int) + (-2493423516889997056209095632215161211778484905961572132955231888563011345601472078648013592385 : Int) * 3) * (((693 * 2 ^ 312 : Nat) : Int) : Int) = (1924901128427368710104923772044216629699255673939299325748945593919768069339273399231134182041791 : Int) * 3 * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G008082F02AtanDown ^ 2)) * q11EdgeS003G008082F02AtanH2)) = N3.frac (1924901128427368710104923772044216629699255673939299325748945593919768069339273399231134182041791) (((693 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1924901128427368710104923772044216629699255673939299325748945593919768069339273399231134182041791 : Int) * ((693 * 2 ^ 312 : Nat) : Int) = (1924901128427368710104923772044216629699255673939299325748945593919768069339273399231134182041791 : Int) * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G008082F02AtanDown ^ 2)) * q11EdgeS003G008082F02AtanH2)) = q11EdgeS003G008082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G008082F02AtanDown ^ 2) 1 4 q11EdgeS003G008082F02AtanH2 q11EdgeS003G008082F02AtanH1 q11EdgeS003G008082F02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_9421c9eb89bd4085 : q11EdgeS003G008082F02AtanH0 = N3.frac (1746301484088970690143432480949358532810443482161753413392001829095979109014504717063150329299162919933722208376272455457) (((693 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G008082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G008082F02AtanH0_exact : hsum (-q11EdgeS003G008082F02AtanDown ^ 2) 0 6 = q11EdgeS003G008082F02AtanH0 := by
  have hBridge1 : q11EdgeS003G008082F02AtanDown = N3.frac (25547096945) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25547096945 : Int) * (25547096945 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (652654162317228333025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G008082F02AtanDown * q11EdgeS003G008082F02AtanDown) = N3.frac (652654162317228333025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082F02AtanDown ^ 2) = (q11EdgeS003G008082F02AtanDown * q11EdgeS003G008082F02AtanDown) := pow_two q11EdgeS003G008082F02AtanDown
  have hBridge8 : (q11EdgeS003G008082F02AtanDown ^ 2) = N3.frac (652654162317228333025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G008082F02AtanDown ^ 2)) = N3.frac (-652654162317228333025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (652654162317228333025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G008082F02AtanH0 = N3.frac (1746301484088970690143432480949358532810443482161753413392001829095979109014504717063150329299162919933722208376272455457) (((693 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_9421c9eb89bd4085
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G008082F02AtanH1 = N3.frac (1924901128427368710104923772044216629699255673939299325748945593919768069339273399231134182041791) (((693 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_8a8eddc97bdd1b0e
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-652654162317228333025 : Int) * (1924901128427368710104923772044216629699255673939299325748945593919768069339273399231134182041791 : Int) * (((693 * 2 ^ 390 : Nat) : Int) : Int) = (-1256294733517251879567505572211026672453113961930077224840879969127142994939567974295207637492858567333356249815447775 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G008082F02AtanDown ^ 2)) * q11EdgeS003G008082F02AtanH1) = N3.frac (-1256294733517251879567505572211026672453113961930077224840879969127142994939567974295207637492858567333356249815447775) (((693 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 390 : Nat) : Int) + (-1256294733517251879567505572211026672453113961930077224840879969127142994939567974295207637492858567333356249815447775 : Int) * 1) * (((693 * 2 ^ 390 : Nat) : Int) : Int) = (1746301484088970690143432480949358532810443482161753413392001829095979109014504717063150329299162919933722208376272455457 : Int) * 1 * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G008082F02AtanDown ^ 2)) * q11EdgeS003G008082F02AtanH1)) = N3.frac (1746301484088970690143432480949358532810443482161753413392001829095979109014504717063150329299162919933722208376272455457) (((693 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1746301484088970690143432480949358532810443482161753413392001829095979109014504717063150329299162919933722208376272455457 : Int) * ((693 * 2 ^ 390 : Nat) : Int) = (1746301484088970690143432480949358532810443482161753413392001829095979109014504717063150329299162919933722208376272455457 : Int) * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G008082F02AtanDown ^ 2)) * q11EdgeS003G008082F02AtanH1)) = q11EdgeS003G008082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G008082F02AtanDown ^ 2) 0 5 q11EdgeS003G008082F02AtanH1 q11EdgeS003G008082F02AtanH0 q11EdgeS003G008082F02AtanH1_exact hBridge33
theorem q11EdgeS003G008082F02AtanP0_exact : (q11EdgeS003G008082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G008082F02AtanP0 := by
  have hBridge1 : q11EdgeS003G008082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G008082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_753ac2cad74559dc : q11EdgeS003G008082F02AtanP1 = N3.frac (652654162317228333025) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G008082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G008082F02AtanP1_exact : (q11EdgeS003G008082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G008082F02AtanP1 := by
  have hBridge1 : q11EdgeS003G008082F02AtanP1 = N3.frac (652654162317228333025) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_753ac2cad74559dc
  have hBridge2 : q11EdgeS003G008082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G008082F02AtanDown = N3.frac (25547096945) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25547096945 : Int) * (25547096945 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (652654162317228333025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G008082F02AtanDown * q11EdgeS003G008082F02AtanDown) = N3.frac (652654162317228333025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G008082F02AtanDown ^ 2) = (q11EdgeS003G008082F02AtanDown * q11EdgeS003G008082F02AtanDown) := pow_two q11EdgeS003G008082F02AtanDown
  have hBridge10 : (q11EdgeS003G008082F02AtanDown ^ 2) = N3.frac (652654162317228333025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (652654162317228333025 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (652654162317228333025 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G008082F02AtanP0 * (q11EdgeS003G008082F02AtanDown ^ 2)) = N3.frac (652654162317228333025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (652654162317228333025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (652654162317228333025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G008082F02AtanP0 * (q11EdgeS003G008082F02AtanDown ^ 2)) = q11EdgeS003G008082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G008082F02AtanDown ^ 2) 0 q11EdgeS003G008082F02AtanP0 q11EdgeS003G008082F02AtanP1 q11EdgeS003G008082F02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_18a301fdac5870a7 : q11EdgeS003G008082F02AtanP2 = N3.frac (425957455590003027806810415373820305650625) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G008082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G008082F02AtanP2_exact : (q11EdgeS003G008082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G008082F02AtanP2 := by
  have hBridge1 : q11EdgeS003G008082F02AtanP2 = N3.frac (425957455590003027806810415373820305650625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_18a301fdac5870a7
  have hBridge2 : q11EdgeS003G008082F02AtanP1 = N3.frac (652654162317228333025) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_753ac2cad74559dc
  have hBridge3 : q11EdgeS003G008082F02AtanDown = N3.frac (25547096945) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25547096945 : Int) * (25547096945 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (652654162317228333025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G008082F02AtanDown * q11EdgeS003G008082F02AtanDown) = N3.frac (652654162317228333025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G008082F02AtanDown ^ 2) = (q11EdgeS003G008082F02AtanDown * q11EdgeS003G008082F02AtanDown) := pow_two q11EdgeS003G008082F02AtanDown
  have hBridge10 : (q11EdgeS003G008082F02AtanDown ^ 2) = N3.frac (652654162317228333025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (652654162317228333025 : Int) * (652654162317228333025 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (425957455590003027806810415373820305650625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G008082F02AtanP1 * (q11EdgeS003G008082F02AtanDown ^ 2)) = N3.frac (425957455590003027806810415373820305650625) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (425957455590003027806810415373820305650625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (425957455590003027806810415373820305650625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G008082F02AtanP1 * (q11EdgeS003G008082F02AtanDown ^ 2)) = q11EdgeS003G008082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G008082F02AtanDown ^ 2) 1 q11EdgeS003G008082F02AtanP1 q11EdgeS003G008082F02AtanP2 q11EdgeS003G008082F02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_d683f27b0058124d : q11EdgeS003G008082F02AtanP3 = N3.frac (278002906360871415267103677904529798134237371938693756799390625) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G008082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G008082F02AtanP3_exact : (q11EdgeS003G008082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G008082F02AtanP3 := by
  have hBridge1 : q11EdgeS003G008082F02AtanP3 = N3.frac (278002906360871415267103677904529798134237371938693756799390625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_d683f27b0058124d
  have hBridge2 : q11EdgeS003G008082F02AtanP2 = N3.frac (425957455590003027806810415373820305650625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_18a301fdac5870a7
  have hBridge3 : q11EdgeS003G008082F02AtanDown = N3.frac (25547096945) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25547096945 : Int) * (25547096945 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (652654162317228333025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G008082F02AtanDown * q11EdgeS003G008082F02AtanDown) = N3.frac (652654162317228333025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G008082F02AtanDown ^ 2) = (q11EdgeS003G008082F02AtanDown * q11EdgeS003G008082F02AtanDown) := pow_two q11EdgeS003G008082F02AtanDown
  have hBridge10 : (q11EdgeS003G008082F02AtanDown ^ 2) = N3.frac (652654162317228333025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (425957455590003027806810415373820305650625 : Int) * (652654162317228333025 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (278002906360871415267103677904529798134237371938693756799390625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G008082F02AtanP2 * (q11EdgeS003G008082F02AtanDown ^ 2)) = N3.frac (278002906360871415267103677904529798134237371938693756799390625) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (278002906360871415267103677904529798134237371938693756799390625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (278002906360871415267103677904529798134237371938693756799390625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G008082F02AtanP2 * (q11EdgeS003G008082F02AtanDown ^ 2)) = q11EdgeS003G008082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G008082F02AtanDown ^ 2) 2 q11EdgeS003G008082F02AtanP2 q11EdgeS003G008082F02AtanP3 q11EdgeS003G008082F02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_2e070427dc275067 : q11EdgeS003G008082F02AtanP4 = N3.frac (181439753972709401681869965221454646266830368450294365898306823435476697304562890625) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G008082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G008082F02AtanP4_exact : (q11EdgeS003G008082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G008082F02AtanP4 := by
  have hBridge1 : q11EdgeS003G008082F02AtanP4 = N3.frac (181439753972709401681869965221454646266830368450294365898306823435476697304562890625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_2e070427dc275067
  have hBridge2 : q11EdgeS003G008082F02AtanP3 = N3.frac (278002906360871415267103677904529798134237371938693756799390625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_d683f27b0058124d
  have hBridge3 : q11EdgeS003G008082F02AtanDown = N3.frac (25547096945) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25547096945 : Int) * (25547096945 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (652654162317228333025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G008082F02AtanDown * q11EdgeS003G008082F02AtanDown) = N3.frac (652654162317228333025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G008082F02AtanDown ^ 2) = (q11EdgeS003G008082F02AtanDown * q11EdgeS003G008082F02AtanDown) := pow_two q11EdgeS003G008082F02AtanDown
  have hBridge10 : (q11EdgeS003G008082F02AtanDown ^ 2) = N3.frac (652654162317228333025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (278002906360871415267103677904529798134237371938693756799390625 : Int) * (652654162317228333025 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (181439753972709401681869965221454646266830368450294365898306823435476697304562890625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G008082F02AtanP3 * (q11EdgeS003G008082F02AtanDown ^ 2)) = N3.frac (181439753972709401681869965221454646266830368450294365898306823435476697304562890625) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (181439753972709401681869965221454646266830368450294365898306823435476697304562890625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (181439753972709401681869965221454646266830368450294365898306823435476697304562890625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G008082F02AtanP3 * (q11EdgeS003G008082F02AtanDown ^ 2)) = q11EdgeS003G008082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G008082F02AtanDown ^ 2) 3 q11EdgeS003G008082F02AtanP3 q11EdgeS003G008082F02AtanP4 q11EdgeS003G008082F02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_397b37891746dc5d : q11EdgeS003G008082F02AtanP5 = N3.frac (118417410640102656121430957582862367012301384917945745162614251332632285218256428489316027769244150390625) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G008082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G008082F02AtanP5_exact : (q11EdgeS003G008082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G008082F02AtanP5 := by
  have hBridge1 : q11EdgeS003G008082F02AtanP5 = N3.frac (118417410640102656121430957582862367012301384917945745162614251332632285218256428489316027769244150390625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_397b37891746dc5d
  have hBridge2 : q11EdgeS003G008082F02AtanP4 = N3.frac (181439753972709401681869965221454646266830368450294365898306823435476697304562890625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_2e070427dc275067
  have hBridge3 : q11EdgeS003G008082F02AtanDown = N3.frac (25547096945) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25547096945 : Int) * (25547096945 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (652654162317228333025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G008082F02AtanDown * q11EdgeS003G008082F02AtanDown) = N3.frac (652654162317228333025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G008082F02AtanDown ^ 2) = (q11EdgeS003G008082F02AtanDown * q11EdgeS003G008082F02AtanDown) := pow_two q11EdgeS003G008082F02AtanDown
  have hBridge10 : (q11EdgeS003G008082F02AtanDown ^ 2) = N3.frac (652654162317228333025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (181439753972709401681869965221454646266830368450294365898306823435476697304562890625 : Int) * (652654162317228333025 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (118417410640102656121430957582862367012301384917945745162614251332632285218256428489316027769244150390625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G008082F02AtanP4 * (q11EdgeS003G008082F02AtanDown ^ 2)) = N3.frac (118417410640102656121430957582862367012301384917945745162614251332632285218256428489316027769244150390625) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (118417410640102656121430957582862367012301384917945745162614251332632285218256428489316027769244150390625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (118417410640102656121430957582862367012301384917945745162614251332632285218256428489316027769244150390625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G008082F02AtanP4 * (q11EdgeS003G008082F02AtanDown ^ 2)) = q11EdgeS003G008082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G008082F02AtanDown ^ 2) 4 q11EdgeS003G008082F02AtanP4 q11EdgeS003G008082F02AtanP5 q11EdgeS003G008082F02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_8e402f51d3ddeaf7 : q11EdgeS003G008082F02AtanP6 = N3.frac (77285615945091440403403355678376938355390916060379437076990363078084083864625461061891313163560612858247263223900371337890625) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G008082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G008082F02AtanP6_exact : (q11EdgeS003G008082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G008082F02AtanP6 := by
  have hBridge1 : q11EdgeS003G008082F02AtanP6 = N3.frac (77285615945091440403403355678376938355390916060379437076990363078084083864625461061891313163560612858247263223900371337890625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_8e402f51d3ddeaf7
  have hBridge2 : q11EdgeS003G008082F02AtanP5 = N3.frac (118417410640102656121430957582862367012301384917945745162614251332632285218256428489316027769244150390625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_397b37891746dc5d
  have hBridge3 : q11EdgeS003G008082F02AtanDown = N3.frac (25547096945) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25547096945 : Int) * (25547096945 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (652654162317228333025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G008082F02AtanDown * q11EdgeS003G008082F02AtanDown) = N3.frac (652654162317228333025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G008082F02AtanDown ^ 2) = (q11EdgeS003G008082F02AtanDown * q11EdgeS003G008082F02AtanDown) := pow_two q11EdgeS003G008082F02AtanDown
  have hBridge10 : (q11EdgeS003G008082F02AtanDown ^ 2) = N3.frac (652654162317228333025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (118417410640102656121430957582862367012301384917945745162614251332632285218256428489316027769244150390625 : Int) * (652654162317228333025 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (77285615945091440403403355678376938355390916060379437076990363078084083864625461061891313163560612858247263223900371337890625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G008082F02AtanP5 * (q11EdgeS003G008082F02AtanDown ^ 2)) = N3.frac (77285615945091440403403355678376938355390916060379437076990363078084083864625461061891313163560612858247263223900371337890625) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (77285615945091440403403355678376938355390916060379437076990363078084083864625461061891313163560612858247263223900371337890625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (77285615945091440403403355678376938355390916060379437076990363078084083864625461061891313163560612858247263223900371337890625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G008082F02AtanP5 * (q11EdgeS003G008082F02AtanDown ^ 2)) = q11EdgeS003G008082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G008082F02AtanDown ^ 2) 5 q11EdgeS003G008082F02AtanP5 q11EdgeS003G008082F02AtanP6 q11EdgeS003G008082F02AtanP5_exact hBridge19
def q11EdgeS003G008082F02AtanSeries : QI := ⟨((175284612640343487746818106351457204773650862110627008506349275774680410875388193461612949480305853727937616947102771671439343157516613431000758221501800155 : Rat) / (9009 * 2 ^ 507)), ((175284612643776575528509762599215321891239560616466862421653363578964008186417021592266197345283572859545136662272546358872186686937048327431026349226942757 : Rat) / (9009 * 2 ^ 507))⟩
def q11EdgeS003G008082F02AtanShifted : QI := ⟨((175284612640343487746818106351457204773650862110627008506349275774680410875388193461612949480305853727937616947102771671439343157516613431000758221501800155 : Rat) / (9009 * 2 ^ 507)), ((175284612643776575528509762599215321891239560616466862421653363578964008186417021592266197345283572859545136662272546358872186686937048327431026349226942757 : Rat) / (9009 * 2 ^ 507))⟩
def q11EdgeS003G008082F02AtanPositive : QI := ⟨((548746764167986930708367367375786464985150836920748361243974581913874243095862064502290432478512534057716763572042259770407342192721783456496004035692070288060392327444971 : Rat) / (859165191650390625 * 2 ^ 507)), ((548746764168314335474504036618563466944573515594704331245499384488764080222750340618582166436083176099225560557925856175490725746922504782508841695225298853834466833368597 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS003G008082F02AtanValue : QI := ⟨((1676051363185 : Rat) / 1099511627776), ((1676051363187 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_b755df37df53eb7e : q11EdgeS003G008082F02AtanSeries.lo = N3.frac (175284612640343487746818106351457204773650862110627008506349275774680410875388193461612949480305853727937616947102771671439343157516613431000758221501800155) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G008082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ef14b6a9dd27d9f0 : q11EdgeS003G008082F02AtanSeries.hi = N3.frac (175284612643776575528509762599215321891239560616466862421653363578964008186417021592266197345283572859545136662272546358872186686937048327431026349226942757) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G008082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G008082F02AtanSeries_exact : atser q11EdgeS003G008082F02AtanRatio = q11EdgeS003G008082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G008082F02AtanRatio q11EdgeS003G008082F02AtanDown q11EdgeS003G008082F02AtanUp q11EdgeS003G008082F02AtanH0 q11EdgeS003G008082F02AtanP6 q11EdgeS003G008082F02AtanSeries
    q11EdgeS003G008082F02AtanDown_exact q11EdgeS003G008082F02AtanUp_exact q11EdgeS003G008082F02AtanH0_exact q11EdgeS003G008082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G008082F02AtanDown = N3.frac (25547096945) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G008082F02AtanUp = N3.frac (51094193891) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G008082F02AtanH0 = N3.frac (1746301484088970690143432480949358532810443482161753413392001829095979109014504717063150329299162919933722208376272455457) (((693 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_9421c9eb89bd4085
  have hBridge7 : q11EdgeS003G008082F02AtanP6 = N3.frac (77285615945091440403403355678376938355390916060379437076990363078084083864625461061891313163560612858247263223900371337890625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_8e402f51d3ddeaf7
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (25547096945 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25547096945 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G008082F02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (25547096945 : Int) * (1746301484088970690143432480949358532810443482161753413392001829095979109014504717063150329299162919933722208376272455457 : Int) * (((693 * 2 ^ 429 : Nat) : Int) : Int) = (44612933309218309226357825545875128073271362947229692623110132015532300007688275417972097149714389022896074232088123457293173278865 : Int) * 549755813888 * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G008082F02AtanDown * q11EdgeS003G008082F02AtanH0) = N3.frac (44612933309218309226357825545875128073271362947229692623110132015532300007688275417972097149714389022896074232088123457293173278865) (((693 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (25547096945 : Int) * (77285615945091440403403355678376938355390916060379437076990363078084083864625461061891313163560612858247263223900371337890625 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (1974423123003288824875435435453811884417460595966870952490400234386562695351096909863460022442837618073256376361916027590591148681640625 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G008082F02AtanDown * q11EdgeS003G008082F02AtanP6) = N3.frac (1974423123003288824875435435453811884417460595966870952490400234386562695351096909863460022442837618073256376361916027590591148681640625) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1974423123003288824875435435453811884417460595966870952490400234386562695351096909863460022442837618073256376361916027590591148681640625 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (1974423123003288824875435435453811884417460595966870952490400234386562695351096909863460022442837618073256376361916027590591148681640625 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G008082F02AtanDown * q11EdgeS003G008082F02AtanP6) / (13 : Rat)) = N3.frac (1974423123003288824875435435453811884417460595966870952490400234386562695351096909863460022442837618073256376361916027590591148681640625) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((44612933309218309226357825545875128073271362947229692623110132015532300007688275417972097149714389022896074232088123457293173278865 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (1974423123003288824875435435453811884417460595966870952490400234386562695351096909863460022442837618073256376361916027590591148681640625 : Int) * ((693 * 2 ^ 429 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (175284612640343487746818106351457204773650862110627008506349275774680410875388193461612949480305853727937616947102771671439343157516613431000758221501800155 : Int) * ((693 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G008082F02AtanDown * q11EdgeS003G008082F02AtanH0) - ((q11EdgeS003G008082F02AtanDown * q11EdgeS003G008082F02AtanP6) / (13 : Rat))) = N3.frac (175284612640343487746818106351457204773650862110627008506349275774680410875388193461612949480305853727937616947102771671439343157516613431000758221501800155) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((44612933309218309226357825545875128073271362947229692623110132015532300007688275417972097149714389022896074232088123457293173278865 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (1974423123003288824875435435453811884417460595966870952490400234386562695351096909863460022442837618073256376361916027590591148681640625 : Int) * ((693 * 2 ^ 429 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (175284612640343490483368554834015516051004375649610280308949661784763551027082918321388845236926170798693208052875710320972680795132227671560090294255706405 : Int) * ((693 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G008082F02AtanDown * q11EdgeS003G008082F02AtanH0) + ((q11EdgeS003G008082F02AtanDown * q11EdgeS003G008082F02AtanP6) / (13 : Rat))) = N3.frac (175284612640343490483368554834015516051004375649610280308949661784763551027082918321388845236926170798693208052875710320972680795132227671560090294255706405) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((51094193891 : Int) * 549755813888 - (25547096945 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS003G008082F02AtanUp - q11EdgeS003G008082F02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((175284612640343490483368554834015516051004375649610280308949661784763551027082918321388845236926170798693208052875710320972680795132227671560090294255706405 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 507 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (175284612643776575528509762599215321891239560616466862421653363578964008186417021592266197345283572859545136662272546358872186686937048327431026349226942757 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G008082F02AtanDown * q11EdgeS003G008082F02AtanH0) + ((q11EdgeS003G008082F02AtanDown * q11EdgeS003G008082F02AtanP6) / (13 : Rat))) + (q11EdgeS003G008082F02AtanUp - q11EdgeS003G008082F02AtanDown)) = N3.frac (175284612643776575528509762599215321891239560616466862421653363578964008186417021592266197345283572859545136662272546358872186686937048327431026349226942757) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G008082F02AtanSeries.lo = N3.frac (175284612640343487746818106351457204773650862110627008506349275774680410875388193461612949480305853727937616947102771671439343157516613431000758221501800155) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b755df37df53eb7e
  have hBridge52 : q11EdgeS003G008082F02AtanSeries.hi = N3.frac (175284612643776575528509762599215321891239560616466862421653363578964008186417021592266197345283572859545136662272546358872186686937048327431026349226942757) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ef14b6a9dd27d9f0
  have hInt53 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (175284612640343487746818106351457204773650862110627008506349275774680410875388193461612949480305853727937616947102771671439343157516613431000758221501800155 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (175284612640343487746818106351457204773650862110627008506349275774680410875388193461612949480305853727937616947102771671439343157516613431000758221501800155 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G008082F02AtanDown * q11EdgeS003G008082F02AtanH0) - ((q11EdgeS003G008082F02AtanDown * q11EdgeS003G008082F02AtanP6) / (13 : Rat))) = q11EdgeS003G008082F02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (175284612643776575528509762599215321891239560616466862421653363578964008186417021592266197345283572859545136662272546358872186686937048327431026349226942757 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (175284612643776575528509762599215321891239560616466862421653363578964008186417021592266197345283572859545136662272546358872186686937048327431026349226942757 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G008082F02AtanDown * q11EdgeS003G008082F02AtanH0) + ((q11EdgeS003G008082F02AtanDown * q11EdgeS003G008082F02AtanP6) / (13 : Rat))) + (q11EdgeS003G008082F02AtanUp - q11EdgeS003G008082F02AtanDown)) = q11EdgeS003G008082F02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_51da7ed1d8975823 : q11EdgeS003G008082F02AtanShifted.lo = N3.frac (175284612640343487746818106351457204773650862110627008506349275774680410875388193461612949480305853727937616947102771671439343157516613431000758221501800155) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G008082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7093dc01f5232833 : q11EdgeS003G008082F02AtanShifted.hi = N3.frac (175284612643776575528509762599215321891239560616466862421653363578964008186417021592266197345283572859545136662272546358872186686937048327431026349226942757) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G008082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G008082F02AtanShifted_exact : atanS q11EdgeS003G008082F02AtanReduced = q11EdgeS003G008082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G008082F02AtanReduced q11EdgeS003G008082F02AtanRatio q11EdgeS003G008082F02AtanIndex q11EdgeS003G008082F02AtanSeries q11EdgeS003G008082F02AtanShifted
    q11EdgeS003G008082F02AtanIndex_exact q11EdgeS003G008082F02AtanRatio_exact q11EdgeS003G008082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G008082F02AtanSeries.lo = N3.frac (175284612640343487746818106351457204773650862110627008506349275774680410875388193461612949480305853727937616947102771671439343157516613431000758221501800155) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b755df37df53eb7e
  have hBridge5 : q11EdgeS003G008082F02AtanSeries.hi = N3.frac (175284612643776575528509762599215321891239560616466862421653363578964008186417021592266197345283572859545136662272546358872186686937048327431026349226942757) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ef14b6a9dd27d9f0
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt8 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt9 : ((0 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) + (175284612640343487746818106351457204773650862110627008506349275774680410875388193461612949480305853727937616947102771671439343157516613431000758221501800155 : Int) * 1) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (175284612640343487746818106351457204773650862110627008506349275774680410875388193461612949480305853727937616947102771671439343157516613431000758221501800155 : Int) * 1 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS003G008082F02AtanSeries.lo) = N3.frac (175284612640343487746818106351457204773650862110627008506349275774680410875388193461612949480305853727937616947102771671439343157516613431000758221501800155) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt13 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt14 : ((0 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) + (175284612643776575528509762599215321891239560616466862421653363578964008186417021592266197345283572859545136662272546358872186686937048327431026349226942757 : Int) * 1) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (175284612643776575528509762599215321891239560616466862421653363578964008186417021592266197345283572859545136662272546358872186686937048327431026349226942757 : Int) * 1 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS003G008082F02AtanSeries.hi) = N3.frac (175284612643776575528509762599215321891239560616466862421653363578964008186417021592266197345283572859545136662272546358872186686937048327431026349226942757) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS003G008082F02AtanShifted.lo = N3.frac (175284612640343487746818106351457204773650862110627008506349275774680410875388193461612949480305853727937616947102771671439343157516613431000758221501800155) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_51da7ed1d8975823
  have hBridge17 : q11EdgeS003G008082F02AtanShifted.hi = N3.frac (175284612643776575528509762599215321891239560616466862421653363578964008186417021592266197345283572859545136662272546358872186686937048327431026349226942757) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7093dc01f5232833
  have hInt18 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt19 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt20 : (175284612640343487746818106351457204773650862110627008506349275774680410875388193461612949480305853727937616947102771671439343157516613431000758221501800155 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (175284612640343487746818106351457204773650862110627008506349275774680410875388193461612949480305853727937616947102771671439343157516613431000758221501800155 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS003G008082F02AtanSeries.lo) = q11EdgeS003G008082F02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt23 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt24 : (175284612643776575528509762599215321891239560616466862421653363578964008186417021592266197345283572859545136662272546358872186686937048327431026349226942757 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (175284612643776575528509762599215321891239560616466862421653363578964008186417021592266197345283572859545136662272546358872186686937048327431026349226942757 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS003G008082F02AtanSeries.hi) = q11EdgeS003G008082F02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS003G008082F02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_3e14160f4941b99c : q11EdgeS003G008082F02AtanPositive.lo = N3.frac (548746764167986930708367367375786464985150836920748361243974581913874243095862064502290432478512534057716763572042259770407342192721783456496004035692070288060392327444971) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G008082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ef9671b488240af1 : q11EdgeS003G008082F02AtanPositive.hi = N3.frac (548746764168314335474504036618563466944573515594704331245499384488764080222750340618582166436083176099225560557925856175490725746922504782508841695225298853834466833368597) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G008082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G008082F02AtanPositive_exact : atanP q11EdgeS003G008082F02AtanMagnitude = q11EdgeS003G008082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G008082F02AtanMagnitude q11EdgeS003G008082F02AtanReduced q11EdgeS003G008082F02AtanShifted q11EdgeS003G008082F02AtanPositive
    q11EdgeS003G008082F02AtanReduced_exact q11EdgeS003G008082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G008082F02AtanMagnitude = N3.frac (98598340744685189) (4581854900000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (4581854900000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4581854899999999 rfl
  have hInt7 : (1 : Int) * 4581854900000000 < (98598340744685189 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 94016485844685188 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G008082F02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G008082F02AtanShifted.lo = N3.frac (175284612640343487746818106351457204773650862110627008506349275774680410875388193461612949480305853727937616947102771671439343157516613431000758221501800155) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_51da7ed1d8975823
  have hBridge24 : q11EdgeS003G008082F02AtanShifted.hi = N3.frac (175284612643776575528509762599215321891239560616466862421653363578964008186417021592266197345283572859545136662272546358872186686937048327431026349226942757) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7093dc01f5232833
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) - (175284612643776575528509762599215321891239560616466862421653363578964008186417021592266197345283572859545136662272546358872186686937048327431026349226942757 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (548746764167986930708367367375786464985150836920748361243974581913874243095862064502290432478512534057716763572042259770407342192721783456496004035692070288060392327444971 : Int) * 100000000000000000000 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G008082F02AtanShifted.hi) = N3.frac (548746764167986930708367367375786464985150836920748361243974581913874243095862064502290432478512534057716763572042259770407342192721783456496004035692070288060392327444971) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt42 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) - (175284612640343487746818106351457204773650862110627008506349275774680410875388193461612949480305853727937616947102771671439343157516613431000758221501800155 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (548746764168314335474504036618563466944573515594704331245499384488764080222750340618582166436083176099225560557925856175490725746922504782508841695225298853834466833368597 : Int) * 200000000000000000000 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G008082F02AtanShifted.lo) = N3.frac (548746764168314335474504036618563466944573515594704331245499384488764080222750340618582166436083176099225560557925856175490725746922504782508841695225298853834466833368597) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G008082F02AtanPositive.lo = N3.frac (548746764167986930708367367375786464985150836920748361243974581913874243095862064502290432478512534057716763572042259770407342192721783456496004035692070288060392327444971) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3e14160f4941b99c
  have hBridge46 : q11EdgeS003G008082F02AtanPositive.hi = N3.frac (548746764168314335474504036618563466944573515594704331245499384488764080222750340618582166436083176099225560557925856175490725746922504782508841695225298853834466833368597) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ef9671b488240af1
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (548746764167986930708367367375786464985150836920748361243974581913874243095862064502290432478512534057716763572042259770407342192721783456496004035692070288060392327444971 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (548746764167986930708367367375786464985150836920748361243974581913874243095862064502290432478512534057716763572042259770407342192721783456496004035692070288060392327444971 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G008082F02AtanShifted.hi) = q11EdgeS003G008082F02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (548746764168314335474504036618563466944573515594704331245499384488764080222750340618582166436083176099225560557925856175490725746922504782508841695225298853834466833368597 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (548746764168314335474504036618563466944573515594704331245499384488764080222750340618582166436083176099225560557925856175490725746922504782508841695225298853834466833368597 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G008082F02AtanShifted.lo) = q11EdgeS003G008082F02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G008082F02AtanValue_exact : atanI q11EdgeS003G008082F02AtanArgument = q11EdgeS003G008082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G008082F02AtanArgument q11EdgeS003G008082F02AtanMagnitude q11EdgeS003G008082F02AtanPositive q11EdgeS003G008082F02AtanValue
    q11EdgeS003G008082F02AtanMagnitude_exact q11EdgeS003G008082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G008082F02AtanArgument = N3.frac (98598340744685189) (4581854900000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (4581854900000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4581854899999999 rfl
  have hInt7 : (0 : Int) * 4581854900000000 ≤ (98598340744685189 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 98598340744685189 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G008082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G008082F02AtanPositive.lo = N3.frac (548746764167986930708367367375786464985150836920748361243974581913874243095862064502290432478512534057716763572042259770407342192721783456496004035692070288060392327444971) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3e14160f4941b99c
  have hBridge10 : q11EdgeS003G008082F02AtanPositive.hi = N3.frac (548746764168314335474504036618563466944573515594704331245499384488764080222750340618582166436083176099225560557925856175490725746922504782508841695225298853834466833368597) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ef9671b488240af1
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1676051363185 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (548746764167986930708367367375786464985150836920748361243974581913874243095862064502290432478512534057716763572042259770407342192721783456496004035692070288060392327444971 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 330521941285611630579741976911071974594145233898031074205703787911660366188183026651294167746550310714911942271325935378232219038463352412253121280175185742201263275114496 rfl
  have hInt13 : (548746764167986930708367367375786464985150836920748361243974581913874243095862064502290432478512534057716763572042259770407342192721783456496004035692070288060392327444971 : Int) * 1099511627776 < ((1676051363185 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 29463117143787076780473183961972956586515510643008607049850068718931300948166009786002954589436878637777732256325293622280943366588912065498791623300014257798736724885503 rfl
  have hBridge14 : (rdn q11EdgeS003G008082F02AtanPositive.lo) = N3.frac (1676051363185) 1099511627776 := root129_rdn_cert (1676051363185 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1676051363187 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (548746764168314335474504036618563466944573515594704331245499384488764080222750340618582166436083176099225560557925856175490725746922504782508841695225298853834466833368597 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 330522230212762725228181571019997973425014243086552274104310894545516229366301866796028194979320254334617844753927639066702484431143394840715433091614527210190240871350271 rfl
  have hInt17 : (548746764168314335474504036618563466944573515594704331245499384488764080222750340618582166436083176099225560557925856175490725746922504782508841695225298853834466833368597 : Int) * 1099511627776 ≤ (1676051363187 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 29462828216635982132033589853046957755646501454487407151242962085075437770047169641268927356666935018071829773723589933810677973908869637036479811860672789809759128649728 rfl
  have hBridge18 : (rup q11EdgeS003G008082F02AtanPositive.hi) = N3.frac (1676051363187) 1099511627776 := root129_rup_cert (1676051363187 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G008082F02AtanValue.lo = N3.frac (1676051363185) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G008082F02AtanValue.hi = N3.frac (1676051363187) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1676051363185 : Int) * 1099511627776 = (1676051363185 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G008082F02AtanPositive.lo) = q11EdgeS003G008082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1676051363187 : Int) * 1099511627776 = (1676051363187 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G008082F02AtanPositive.hi) = q11EdgeS003G008082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G008082F02 : EV := ⟨⟨((440934918293 : Rat) / 137438953472), ((3527479346495 : Rat) / 1099511627776)⟩, ⟨((3488623663273 : Rat) / 2199023255552), ((1744311831667 : Rat) / 1099511627776)⟩, ⟨((1676051363185 : Rat) / 1099511627776), ((1676051363187 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G008082F02AtU_exact : edge q11EdgeS003G008082F02U q11EdgeS003G008082Y = q11EdgeS003G008082F02 := by
  refine q11Edge082_exact q11EdgeS003G008082F02U q11EdgeS003G008082Y q11EdgeS003G008082F02LogArgument q11EdgeS003G008082F02AtanArgument q11EdgeS003G008082F02LogValue q11EdgeS003G008082F02AtanValue q11EdgeS003G008082F02
    q11EdgeS003G008082F02LogArgument_exact q11EdgeS003G008082F02AtanArgument_exact q11EdgeS003G008082F02LogValue_exact q11EdgeS003G008082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G008082F02U = N3.frac (98598340744685189) (20200162032805000) := rfl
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
  have hInt18 : (0 : Int) * 20200162032805000 ≤ (98598340744685189 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 98598340744685189 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G008082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (4040032406561 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4040032406560 rfl
  have hInt22 : (0 : Int) * 4040032406561 ≤ (916370980000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 916370980000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G008082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G008082F02LogValue.lo = N3.frac (3488623663273) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G008082F02LogValue.hi = N3.frac (1744311831667) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (3488623663273 : Int) * (2199023255552 : Int) = (3488623663273 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G008082F02LogValue.lo) = N3.frac (3488623663273) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1744311831667 : Int) * (1099511627776 : Int) = (1744311831667 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G008082F02LogValue.hi) = N3.frac (1744311831667) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G008082F02AtanValue.lo = N3.frac (1676051363185) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G008082F02AtanValue.hi = N3.frac (1676051363187) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((3488623663273 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1289600407721 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G008082F02LogValue.lo) - (1 : Rat)) = N3.frac (1289600407721) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (20200162032805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (44420626076056757322383360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (98598340744685189 : Int) * (1289600407721 : Int) * (44420626076056757322383360000 : Int) = (127152460424960106498189944269 : Int) * 20200162032805000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G008082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G008082F02LogValue.lo) - (1 : Rat))) = N3.frac (127152460424960106498189944269) (44420626076056757322383360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (4040032406561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (138814456487677366632448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (916370980000 : Int) * (1676051363185 : Int) * (138814456487677366632448 : Int) = (47996400944130449103125 : Int) * 4040032406561 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G008082Y * q11EdgeS003G008082F02AtanValue.lo) = N3.frac (47996400944130449103125) (138814456487677366632448) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (44420626076056757322383360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (138814456487677366632448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (44420626076056757322383360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((127152460424960106498189944269 : Int) * 138814456487677366632448 + (47996400944130449103125 : Int) * 44420626076056757322383360000) * (44420626076056757322383360000 : Int) = (142511308727081850211189944269 : Int) * 44420626076056757322383360000 * 138814456487677366632448 := rfl
  have hBridge57 : ((q11EdgeS003G008082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G008082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G008082Y * q11EdgeS003G008082F02AtanValue.lo)) = N3.frac (142511308727081850211189944269) (44420626076056757322383360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1744311831667 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (644800203891 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G008082F02LogValue.hi) - (1 : Rat)) = N3.frac (644800203891) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (20200162032805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (22210313038028378661191680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (98598340744685189 : Int) * (644800203891 : Int) * (22210313038028378661191680000 : Int) = (63576230215487302641807870399 : Int) * 20200162032805000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS003G008082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G008082F02LogValue.hi) - (1 : Rat))) = N3.frac (63576230215487302641807870399) (22210313038028378661191680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (4040032406561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (138814456487677366632448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (916370980000 : Int) * (1676051363187 : Int) * (138814456487677366632448 : Int) = (47996400944187722289375 : Int) * 4040032406561 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G008082Y * q11EdgeS003G008082F02AtanValue.hi) = N3.frac (47996400944187722289375) (138814456487677366632448) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (22210313038028378661191680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (138814456487677366632448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (22210313038028378661191680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((63576230215487302641807870399 : Int) * 138814456487677366632448 + (47996400944187722289375 : Int) * 22210313038028378661191680000) * (22210313038028378661191680000 : Int) = (71255654366557338208107870399 : Int) * 22210313038028378661191680000 * 138814456487677366632448 := rfl
  have hBridge77 : ((q11EdgeS003G008082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G008082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G008082Y * q11EdgeS003G008082F02AtanValue.hi)) = N3.frac (71255654366557338208107870399) (22210313038028378661191680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (44420626076056757322383360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (3527479346344 : Int) * 44420626076056757322383360000 ≤ (142511308727081850211189944269 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 41907711486174580148476575744 rfl
  have hInt80 : (142511308727081850211189944269 : Int) * 1099511627776 < ((3527479346344 : Int)+1) * 44420626076056757322383360000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2512914589882177173906784255 rfl
  have hBridge81 : (rdn ((q11EdgeS003G008082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G008082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G008082Y * q11EdgeS003G008082F02AtanValue.lo))) = N3.frac (3527479346344) 1099511627776 := root129_rdn_cert (3527479346344 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (22210313038028378661191680000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((3527479346495 : Int)-1) * 22210313038028378661191680000 < (71255654366557338208107870399 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5988180427641617731366682623 rfl
  have hInt84 : (71255654366557338208107870399 : Int) * 1099511627776 ≤ (3527479346495 : Int) * 22210313038028378661191680000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16222132610386760929824997376 rfl
  have hBridge85 : (rup ((q11EdgeS003G008082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G008082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G008082Y * q11EdgeS003G008082F02AtanValue.hi))) = N3.frac (3527479346495) 1099511627776 := root129_rup_cert (3527479346495 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G008082F02.g.lo = N3.frac (440934918293) (137438953472) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3527479346344 : Int) * 137438953472 = (440934918293 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G008082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G008082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G008082Y * q11EdgeS003G008082F02AtanValue.lo))) = q11EdgeS003G008082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G008082F02.g.hi = N3.frac (3527479346495) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3527479346495 : Int) * 1099511627776 = (3527479346495 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G008082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G008082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G008082Y * q11EdgeS003G008082F02AtanValue.hi))) = q11EdgeS003G008082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G008082F02.l.lo = N3.frac (3488623663273) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3488623663273 : Int) * 2199023255552 = (3488623663273 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G008082F02LogValue.lo) = q11EdgeS003G008082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G008082F02.l.hi = N3.frac (1744311831667) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1744311831667 : Int) * 1099511627776 = (1744311831667 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G008082F02LogValue.hi) = q11EdgeS003G008082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G008082F02.a.lo = N3.frac (1676051363185) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1676051363185 : Int) * 1099511627776 = (1676051363185 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G008082F02AtanValue.lo = q11EdgeS003G008082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G008082F02.a.hi = N3.frac (1676051363187) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1676051363187 : Int) * 1099511627776 = (1676051363187 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G008082F02AtanValue.hi = q11EdgeS003G008082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G008082F02_exact : edge (q11EdgeS003G008082X + frequencyEdge 2) q11EdgeS003G008082Y = q11EdgeS003G008082F02 := by
  rw [q11EdgeS003G008082F02U_exact]
  exact q11EdgeS003G008082F02AtU_exact

end Li2Lean.P0.Q11Data
end
