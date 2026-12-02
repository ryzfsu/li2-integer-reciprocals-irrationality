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
def q11EdgeS003G008082F04U : Rat := ((138998664810295189 : Rat) / 20200162032805000)
def q11EdgeS003G008082F04LogArgument : Rat := ((19341622213369448099833285316545721 : Rat) / 408046546151576629896168025000000)
def q11EdgeS003G008082F04AtanArgument : Rat := ((138998664810295189 : Rat) / 4581854900000000)
theorem q11EdgeS003G008082F04U_exact : q11EdgeS003G008082X + frequencyEdge 4 = q11EdgeS003G008082F04U := by
  have hBridge1 : q11EdgeS003G008082X = N3.frac (48097935662672689) (20200162032805000) := rfl
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (20200162032805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (20200162032805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((48097935662672689 : Int) * 2 + (9 : Int) * 20200162032805000) * (20200162032805000 : Int) = (138998664810295189 : Int) * 20200162032805000 * 2 := rfl
  have hBridge7 : (q11EdgeS003G008082X + frequencyEdge 4) = N3.frac (138998664810295189) (20200162032805000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G008082F04U = N3.frac (138998664810295189) (20200162032805000) := rfl
  have hInt9 : (20200162032805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (20200162032805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (138998664810295189 : Int) * 20200162032805000 = (138998664810295189 : Int) * 20200162032805000 := rfl
  have hBridge12 : (q11EdgeS003G008082X + frequencyEdge 4) = q11EdgeS003G008082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G008082F04LogArgument_exact : q11EdgeS003G008082F04U ^ 2 + q11EdgeS003G008082Y ^ 2 = q11EdgeS003G008082F04LogArgument := by
  have hBridge1 : q11EdgeS003G008082F04U = N3.frac (138998664810295189) (20200162032805000) := rfl
  have hInt2 : (20200162032805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (20200162032805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (408046546151576629896168025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (138998664810295189 : Int) * (138998664810295189 : Int) * (408046546151576629896168025000000 : Int) = (19320628819044794089833285316545721 : Int) * 20200162032805000 * 20200162032805000 := rfl
  have hBridge6 : (q11EdgeS003G008082F04U * q11EdgeS003G008082F04U) = N3.frac (19320628819044794089833285316545721) (408046546151576629896168025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082F04U ^ 2) = (q11EdgeS003G008082F04U * q11EdgeS003G008082F04U) := pow_two q11EdgeS003G008082F04U
  have hBridge8 : (q11EdgeS003G008082F04U ^ 2) = N3.frac (19320628819044794089833285316545721) (408046546151576629896168025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((19320628819044794089833285316545721 : Int) * 16321861846063065195846721 + (839735772986160400000000 : Int) * 408046546151576629896168025000000) * (408046546151576629896168025000000 : Int) = (19341622213369448099833285316545721 : Int) * 408046546151576629896168025000000 * 16321861846063065195846721 := rfl
  have hBridge21 : ((q11EdgeS003G008082F04U ^ 2) + (q11EdgeS003G008082Y ^ 2)) = N3.frac (19341622213369448099833285316545721) (408046546151576629896168025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G008082F04LogArgument = N3.frac (19341622213369448099833285316545721) (408046546151576629896168025000000) := rfl
  have hInt23 : (408046546151576629896168025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (408046546151576629896168025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (19341622213369448099833285316545721 : Int) * 408046546151576629896168025000000 = (19341622213369448099833285316545721 : Int) * 408046546151576629896168025000000 := rfl
  have hBridge26 : ((q11EdgeS003G008082F04U ^ 2) + (q11EdgeS003G008082Y ^ 2)) = q11EdgeS003G008082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G008082F04AtanArgument_exact : q11EdgeS003G008082F04U / q11EdgeS003G008082Y = q11EdgeS003G008082F04AtanArgument := by
  have hBridge1 : q11EdgeS003G008082F04U = N3.frac (138998664810295189) (20200162032805000) := rfl
  have hBridge2 : q11EdgeS003G008082Y = N3.frac (916370980000) (4040032406561) := rfl
  have hInt3 : (20200162032805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4040032406561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4581854900000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (916370980000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (138998664810295189 : Int) * 4040032406561 * (4581854900000000 : Int) = (138998664810295189 : Int) * 20200162032805000 * (916370980000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G008082F04U / q11EdgeS003G008082Y) = N3.frac (138998664810295189) (4581854900000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G008082F04AtanArgument = N3.frac (138998664810295189) (4581854900000000) := rfl
  have hInt10 : (4581854900000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (4581854900000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (138998664810295189 : Int) * 4581854900000000 = (138998664810295189 : Int) * 4581854900000000 := rfl
  have hBridge13 : (q11EdgeS003G008082F04U / q11EdgeS003G008082Y) = q11EdgeS003G008082F04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G008082F04LogK : Int := 6
def q11EdgeS003G008082F04LogDown : Rat := ((50895930649 : Rat) / 68719476736)
def q11EdgeS003G008082F04LogUp : Rat := ((814334890385 : Rat) / 1099511627776)
def q11EdgeS003G008082F04LogY : Rat := ((-17823546087 : Rat) / 119615407385)
theorem q11EdgeS003G008082F04LogK_exact : logRed q11EdgeS003G008082F04LogArgument = q11EdgeS003G008082F04LogK := by
  have hBridge1 : q11EdgeS003G008082F04LogArgument = N3.frac (19341622213369448099833285316545721) (408046546151576629896168025000000) := rfl
  have hInt2 : (408046546151576629896168025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (1375407886930208390978140884681 : Int) * 19341622213369448099833285316545721 + (-65195061664388662888039703310797 : Int) * 408046546151576629896168025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G008082F04LogArgument.num = (19341622213369448099833285316545721 : Int) ∧ q11EdgeS003G008082F04LogArgument.den = (408046546151576629896168025000000 : Nat) := N3.canonical hInt2 (1375407886930208390978140884681) (-65195061664388662888039703310797) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 113 ≤ 19341622213369448099833285316545721 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (19341622213369448099833285316545721 : Nat) < 2 ^ (113 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 19341622213369448099833285316545721 = 113 := N3.log2 hInt5 hInt6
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
  have hInt21 : (19341622213369448099833285316545721 : Int) * 1 * (13057489476850452156677376800000000 : Int) = (19341622213369448099833285316545721 : Int) * 408046546151576629896168025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS003G008082F04LogArgument / pow2z (5 : Int)) = N3.frac (19341622213369448099833285316545721) (13057489476850452156677376800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (13057489476850452156677376800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13057489476850452156677376799999999 rfl
  have hInt41 : (4 : Int) * 13057489476850452156677376800000000 < (19341622213369448099833285316545721 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5794908732706535672790348749637162 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS003G008082F04LogArgument / pow2z (5 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (113 : Int) - 108 = 5 := rfl
  have he : (Nat.log2 q11EdgeS003G008082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G008082F04LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 19341622213369448099833285316545721 : Int) - (Nat.log2 408046546151576629896168025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS003G008082F04LogArgument (5) he hBridge42
theorem q11EdgeS003G008082F04LogDown_exact : rdn (q11EdgeS003G008082F04LogArgument / pow2z q11EdgeS003G008082F04LogK) = q11EdgeS003G008082F04LogDown := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G008082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS003G008082F04LogK]
  have hBridge8 : pow2z q11EdgeS003G008082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G008082F04LogArgument = N3.frac (19341622213369448099833285316545721) (408046546151576629896168025000000) := rfl
  have hInt10 : (408046546151576629896168025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (26114978953700904313354753600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19341622213369448099833285316545721 : Int) * 1 * (26114978953700904313354753600000000 : Int) = (19341622213369448099833285316545721 : Int) * 408046546151576629896168025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS003G008082F04LogArgument / pow2z q11EdgeS003G008082F04LogK) = N3.frac (19341622213369448099833285316545721) (26114978953700904313354753600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (26114978953700904313354753600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (814334890384 : Int) * 26114978953700904313354753600000000 ≤ (19341622213369448099833285316545721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7788944777029632459695739837546496 rfl
  have hInt18 : (19341622213369448099833285316545721 : Int) * 1099511627776 < ((814334890384 : Int)+1) * 26114978953700904313354753600000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18326034176671271853659013762453503 rfl
  have hBridge19 : (rdn (q11EdgeS003G008082F04LogArgument / pow2z q11EdgeS003G008082F04LogK)) = N3.frac (814334890384) 1099511627776 := root129_rdn_cert (814334890384 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G008082F04LogDown = N3.frac (50895930649) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (814334890384 : Int) * 68719476736 = (50895930649 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G008082F04LogArgument / pow2z q11EdgeS003G008082F04LogK)) = q11EdgeS003G008082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G008082F04LogUp_exact : rup (q11EdgeS003G008082F04LogArgument / pow2z q11EdgeS003G008082F04LogK) = q11EdgeS003G008082F04LogUp := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G008082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS003G008082F04LogK]
  have hBridge8 : pow2z q11EdgeS003G008082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G008082F04LogArgument = N3.frac (19341622213369448099833285316545721) (408046546151576629896168025000000) := rfl
  have hInt10 : (408046546151576629896168025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (26114978953700904313354753600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19341622213369448099833285316545721 : Int) * 1 * (26114978953700904313354753600000000 : Int) = (19341622213369448099833285316545721 : Int) * 408046546151576629896168025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS003G008082F04LogArgument / pow2z q11EdgeS003G008082F04LogK) = N3.frac (19341622213369448099833285316545721) (26114978953700904313354753600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (26114978953700904313354753600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((814334890385 : Int)-1) * 26114978953700904313354753600000000 < (19341622213369448099833285316545721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7788944777029632459695739837546495 rfl
  have hInt18 : (19341622213369448099833285316545721 : Int) * 1099511627776 ≤ (814334890385 : Int) * 26114978953700904313354753600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18326034176671271853659013762453504 rfl
  have hBridge19 : (rup (q11EdgeS003G008082F04LogArgument / pow2z q11EdgeS003G008082F04LogK)) = N3.frac (814334890385) 1099511627776 := root129_rup_cert (814334890385 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G008082F04LogUp = N3.frac (814334890385) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (814334890385 : Int) * 1099511627776 = (814334890385 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G008082F04LogArgument / pow2z q11EdgeS003G008082F04LogK)) = q11EdgeS003G008082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G008082F04LogY_exact : logCoordinate q11EdgeS003G008082F04LogDown = q11EdgeS003G008082F04LogY := by
  have hBridge1 : q11EdgeS003G008082F04LogDown = N3.frac (50895930649) (68719476736) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((50895930649 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (-17823546087 : Int) * 68719476736 * 1 := rfl
  have hBridge7 : (q11EdgeS003G008082F04LogDown - (1 : Rat)) = N3.frac (-17823546087) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((50895930649 : Int) * 1 + (1 : Int) * 68719476736) * (68719476736 : Int) = (119615407385 : Int) * 68719476736 * 1 := rfl
  have hBridge13 : (q11EdgeS003G008082F04LogDown + (1 : Rat)) = N3.frac (119615407385) (68719476736) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (119615407385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (119615407385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-17823546087 : Int) * 68719476736 * (119615407385 : Int) = (-17823546087 : Int) * 68719476736 * (119615407385 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G008082F04LogDown - (1 : Rat)) / (q11EdgeS003G008082F04LogDown + (1 : Rat))) = N3.frac (-17823546087) (119615407385) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G008082F04LogDown = ((q11EdgeS003G008082F04LogDown - (1 : Rat)) / (q11EdgeS003G008082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G008082F04LogDown = N3.frac (-17823546087) (119615407385) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G008082F04LogY = N3.frac (-17823546087) (119615407385) := rfl
  have hInt23 : (119615407385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (119615407385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-17823546087 : Int) * 119615407385 = (-17823546087 : Int) * 119615407385 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G008082F04LogDown = q11EdgeS003G008082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G008082F04LogH0 : Rat := ((46516555252834830125344342937408225059875987596581162023470436066211716311834133623539428586182011367867850363868 : Rat) / 46170221964967246052250231161340763318456261014244472566201000542447293588117233407797873651786329288437236328125)
def q11EdgeS003G008082F04LogH1 : Rat := ((3270598729214150319066734999260593066989125644737638915354759096167198530973865534874804141 : Rat) / 9680749216561661307468608552804993367748382038683380686460789342486565106029618373402734375)
def q11EdgeS003G008082F04LogH2 : Rat := ((45834896091324697673506177506761077323949823592294691051832471627488 : Rat) / 225534750431106751848422087753157161891408955367936963744633350828125)
def q11EdgeS003G008082F04LogH3 : Rat := ((2291452927599035436340513567869823638169085527 : Rat) / 15763012504755638879383351322308863620633598125)
def q11EdgeS003G008082F04LogH4 : Rat := ((160245411678713355024596 : Rat) / 1416476722704071741284275)
def q11EdgeS003G008082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G008082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G008082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G008082F04LogP1 : Rat := ((317678795115413011569 : Rat) / 14307845683879512538225)
def q11EdgeS003G008082F04LogP2 : Rat := ((100919816865980557898442121949426127841761 : Rat) / 204714448113709595836147419770244982086150625)
def q11EdgeS003G008082F04LogP3 : Rat := ((32060085825252840118099601129398718181912611683507035294333009 : Rat) / 2929022732871516257771715425365677427161155264518661866813420140625)
def q11EdgeS003G008082F04LogP4 : Rat := ((10184809436263053875298577925668360458016169002462287245101782658761901887855581121 : Rat) / 41908005266500698300729907154999971288954034799495154486843243906868247212249430187890625)
def q11EdgeS003G008082F04LogP5 : Rat := ((3235497990192135787420420705677029377392635166816853696838043114692510364220397106343548319519190988849 : Rat) / 599613272272301896782470534562867056083847545639538604755857149901912903741782252049323034438783497252431640625)
def q11EdgeS003G008082F04LogP6 : Rat := ((1027849103122578082397616624338900291360842717179571137666034627450912976745874359708126381069333638201587655068550186994081 : Rat) / 8579174169678125685401392882622652321031856787238356083457301120375467391589599469462739489852565598847059972618742137674394775390625)
theorem q11EdgeS003G008082F04LogH6_exact : hsum (q11EdgeS003G008082F04LogY ^ 2) 6 0 = q11EdgeS003G008082F04LogH6 := by
  have hBridge1 : q11EdgeS003G008082F04LogY = N3.frac (-17823546087) (119615407385) := rfl
  have hInt2 : (119615407385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (119615407385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (14307845683879512538225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-17823546087 : Int) * (-17823546087 : Int) * (14307845683879512538225 : Int) = (317678795115413011569 : Int) * 119615407385 * 119615407385 := rfl
  have hBridge6 : (q11EdgeS003G008082F04LogY * q11EdgeS003G008082F04LogY) = N3.frac (317678795115413011569) (14307845683879512538225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082F04LogY ^ 2) = (q11EdgeS003G008082F04LogY * q11EdgeS003G008082F04LogY) := pow_two q11EdgeS003G008082F04LogY
  have hBridge8 : (q11EdgeS003G008082F04LogY ^ 2) = N3.frac (317678795115413011569) (14307845683879512538225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G008082F04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G008082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G008082F04LogH5_exact : hsum (q11EdgeS003G008082F04LogY ^ 2) 5 1 = q11EdgeS003G008082F04LogH5 := by
  have hBridge1 : q11EdgeS003G008082F04LogY = N3.frac (-17823546087) (119615407385) := rfl
  have hInt2 : (119615407385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (119615407385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (14307845683879512538225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-17823546087 : Int) * (-17823546087 : Int) * (14307845683879512538225 : Int) = (317678795115413011569 : Int) * 119615407385 * 119615407385 := rfl
  have hBridge6 : (q11EdgeS003G008082F04LogY * q11EdgeS003G008082F04LogY) = N3.frac (317678795115413011569) (14307845683879512538225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082F04LogY ^ 2) = (q11EdgeS003G008082F04LogY * q11EdgeS003G008082F04LogY) := pow_two q11EdgeS003G008082F04LogY
  have hBridge8 : (q11EdgeS003G008082F04LogY ^ 2) = N3.frac (317678795115413011569) (14307845683879512538225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G008082F04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G008082F04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (14307845683879512538225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (317678795115413011569 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 14307845683879512538225 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G008082F04LogY ^ 2) * q11EdgeS003G008082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G008082F04LogY ^ 2) * q11EdgeS003G008082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G008082F04LogY ^ 2) * q11EdgeS003G008082F04LogH6)) = q11EdgeS003G008082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G008082F04LogY ^ 2) 5 0 q11EdgeS003G008082F04LogH6 q11EdgeS003G008082F04LogH5 q11EdgeS003G008082F04LogH6_exact hBridge32
theorem q11EdgeS003G008082F04LogH4_exact : hsum (q11EdgeS003G008082F04LogY ^ 2) 4 2 = q11EdgeS003G008082F04LogH4 := by
  have hBridge1 : q11EdgeS003G008082F04LogY = N3.frac (-17823546087) (119615407385) := rfl
  have hInt2 : (119615407385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (119615407385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (14307845683879512538225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-17823546087 : Int) * (-17823546087 : Int) * (14307845683879512538225 : Int) = (317678795115413011569 : Int) * 119615407385 * 119615407385 := rfl
  have hBridge6 : (q11EdgeS003G008082F04LogY * q11EdgeS003G008082F04LogY) = N3.frac (317678795115413011569) (14307845683879512538225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082F04LogY ^ 2) = (q11EdgeS003G008082F04LogY * q11EdgeS003G008082F04LogY) := pow_two q11EdgeS003G008082F04LogY
  have hBridge8 : (q11EdgeS003G008082F04LogY ^ 2) = N3.frac (317678795115413011569) (14307845683879512538225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G008082F04LogH4 = N3.frac (160245411678713355024596) (1416476722704071741284275) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G008082F04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (14307845683879512538225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (157386302522674637920475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (317678795115413011569 : Int) * (1 : Int) * (157386302522674637920475 : Int) = (317678795115413011569 : Int) * 14307845683879512538225 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G008082F04LogY ^ 2) * q11EdgeS003G008082F04LogH5) = N3.frac (317678795115413011569) (157386302522674637920475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (157386302522674637920475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1416476722704071741284275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 157386302522674637920475 + (317678795115413011569 : Int) * 9) * (1416476722704071741284275 : Int) = (160245411678713355024596 : Int) * 9 * 157386302522674637920475 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G008082F04LogY ^ 2) * q11EdgeS003G008082F04LogH5)) = N3.frac (160245411678713355024596) (1416476722704071741284275) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1416476722704071741284275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1416476722704071741284275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (160245411678713355024596 : Int) * 1416476722704071741284275 = (160245411678713355024596 : Int) * 1416476722704071741284275 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G008082F04LogY ^ 2) * q11EdgeS003G008082F04LogH5)) = q11EdgeS003G008082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G008082F04LogY ^ 2) 4 1 q11EdgeS003G008082F04LogH5 q11EdgeS003G008082F04LogH4 q11EdgeS003G008082F04LogH5_exact hBridge32
theorem q11EdgeS003G008082F04LogH3_exact : hsum (q11EdgeS003G008082F04LogY ^ 2) 3 3 = q11EdgeS003G008082F04LogH3 := by
  have hBridge1 : q11EdgeS003G008082F04LogY = N3.frac (-17823546087) (119615407385) := rfl
  have hInt2 : (119615407385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (119615407385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (14307845683879512538225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-17823546087 : Int) * (-17823546087 : Int) * (14307845683879512538225 : Int) = (317678795115413011569 : Int) * 119615407385 * 119615407385 := rfl
  have hBridge6 : (q11EdgeS003G008082F04LogY * q11EdgeS003G008082F04LogY) = N3.frac (317678795115413011569) (14307845683879512538225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082F04LogY ^ 2) = (q11EdgeS003G008082F04LogY * q11EdgeS003G008082F04LogY) := pow_two q11EdgeS003G008082F04LogY
  have hBridge8 : (q11EdgeS003G008082F04LogY ^ 2) = N3.frac (317678795115413011569) (14307845683879512538225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G008082F04LogH3 = N3.frac (2291452927599035436340513567869823638169085527) (15763012504755638879383351322308863620633598125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G008082F04LogH4 = N3.frac (160245411678713355024596) (1416476722704071741284275) := rfl
  have hInt19 : (14307845683879512538225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1416476722704071741284275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2251858929250805554197621617472694802947656875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (317678795115413011569 : Int) * (160245411678713355024596 : Int) * (2251858929250805554197621617472694802947656875 : Int) = (5656285478318554591841707199589833603061236 : Int) * 14307845683879512538225 * 1416476722704071741284275 := rfl
  have hBridge23 : ((q11EdgeS003G008082F04LogY ^ 2) * q11EdgeS003G008082F04LogH4) = N3.frac (5656285478318554591841707199589833603061236) (2251858929250805554197621617472694802947656875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2251858929250805554197621617472694802947656875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (15763012504755638879383351322308863620633598125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2251858929250805554197621617472694802947656875 + (5656285478318554591841707199589833603061236 : Int) * 7) * (15763012504755638879383351322308863620633598125 : Int) = (2291452927599035436340513567869823638169085527 : Int) * 7 * 2251858929250805554197621617472694802947656875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G008082F04LogY ^ 2) * q11EdgeS003G008082F04LogH4)) = N3.frac (2291452927599035436340513567869823638169085527) (15763012504755638879383351322308863620633598125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (15763012504755638879383351322308863620633598125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (15763012504755638879383351322308863620633598125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2291452927599035436340513567869823638169085527 : Int) * 15763012504755638879383351322308863620633598125 = (2291452927599035436340513567869823638169085527 : Int) * 15763012504755638879383351322308863620633598125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G008082F04LogY ^ 2) * q11EdgeS003G008082F04LogH4)) = q11EdgeS003G008082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G008082F04LogY ^ 2) 3 2 q11EdgeS003G008082F04LogH4 q11EdgeS003G008082F04LogH3 q11EdgeS003G008082F04LogH4_exact hBridge32
theorem q11EdgeS003G008082F04LogH2_exact : hsum (q11EdgeS003G008082F04LogY ^ 2) 2 4 = q11EdgeS003G008082F04LogH2 := by
  have hBridge1 : q11EdgeS003G008082F04LogY = N3.frac (-17823546087) (119615407385) := rfl
  have hInt2 : (119615407385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (119615407385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (14307845683879512538225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-17823546087 : Int) * (-17823546087 : Int) * (14307845683879512538225 : Int) = (317678795115413011569 : Int) * 119615407385 * 119615407385 := rfl
  have hBridge6 : (q11EdgeS003G008082F04LogY * q11EdgeS003G008082F04LogY) = N3.frac (317678795115413011569) (14307845683879512538225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082F04LogY ^ 2) = (q11EdgeS003G008082F04LogY * q11EdgeS003G008082F04LogY) := pow_two q11EdgeS003G008082F04LogY
  have hBridge8 : (q11EdgeS003G008082F04LogY ^ 2) = N3.frac (317678795115413011569) (14307845683879512538225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G008082F04LogH2 = N3.frac (45834896091324697673506177506761077323949823592294691051832471627488) (225534750431106751848422087753157161891408955367936963744633350828125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G008082F04LogH3 = N3.frac (2291452927599035436340513567869823638169085527) (15763012504755638879383351322308863620633598125) := rfl
  have hInt19 : (14307845683879512538225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (15763012504755638879383351322308863620633598125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (225534750431106751848422087753157161891408955367936963744633350828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (317678795115413011569 : Int) * (2291452927599035436340513567869823638169085527 : Int) * (225534750431106751848422087753157161891408955367936963744633350828125 : Int) = (727946005103347303821759956129644945668032518707298302905801461863 : Int) * 14307845683879512538225 * 15763012504755638879383351322308863620633598125 := rfl
  have hBridge23 : ((q11EdgeS003G008082F04LogY ^ 2) * q11EdgeS003G008082F04LogH3) = N3.frac (727946005103347303821759956129644945668032518707298302905801461863) (225534750431106751848422087753157161891408955367936963744633350828125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (225534750431106751848422087753157161891408955367936963744633350828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (225534750431106751848422087753157161891408955367936963744633350828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 225534750431106751848422087753157161891408955367936963744633350828125 + (727946005103347303821759956129644945668032518707298302905801461863 : Int) * 5) * (225534750431106751848422087753157161891408955367936963744633350828125 : Int) = (45834896091324697673506177506761077323949823592294691051832471627488 : Int) * 5 * 225534750431106751848422087753157161891408955367936963744633350828125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G008082F04LogY ^ 2) * q11EdgeS003G008082F04LogH3)) = N3.frac (45834896091324697673506177506761077323949823592294691051832471627488) (225534750431106751848422087753157161891408955367936963744633350828125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (225534750431106751848422087753157161891408955367936963744633350828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (225534750431106751848422087753157161891408955367936963744633350828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (45834896091324697673506177506761077323949823592294691051832471627488 : Int) * 225534750431106751848422087753157161891408955367936963744633350828125 = (45834896091324697673506177506761077323949823592294691051832471627488 : Int) * 225534750431106751848422087753157161891408955367936963744633350828125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G008082F04LogY ^ 2) * q11EdgeS003G008082F04LogH3)) = q11EdgeS003G008082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G008082F04LogY ^ 2) 2 3 q11EdgeS003G008082F04LogH3 q11EdgeS003G008082F04LogH2 q11EdgeS003G008082F04LogH3_exact hBridge32
theorem q11EdgeS003G008082F04LogH1_exact : hsum (q11EdgeS003G008082F04LogY ^ 2) 1 5 = q11EdgeS003G008082F04LogH1 := by
  have hBridge1 : q11EdgeS003G008082F04LogY = N3.frac (-17823546087) (119615407385) := rfl
  have hInt2 : (119615407385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (119615407385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (14307845683879512538225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-17823546087 : Int) * (-17823546087 : Int) * (14307845683879512538225 : Int) = (317678795115413011569 : Int) * 119615407385 * 119615407385 := rfl
  have hBridge6 : (q11EdgeS003G008082F04LogY * q11EdgeS003G008082F04LogY) = N3.frac (317678795115413011569) (14307845683879512538225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082F04LogY ^ 2) = (q11EdgeS003G008082F04LogY * q11EdgeS003G008082F04LogY) := pow_two q11EdgeS003G008082F04LogY
  have hBridge8 : (q11EdgeS003G008082F04LogY ^ 2) = N3.frac (317678795115413011569) (14307845683879512538225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G008082F04LogH1 = N3.frac (3270598729214150319066734999260593066989125644737638915354759096167198530973865534874804141) (9680749216561661307468608552804993367748382038683380686460789342486565106029618373402734375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G008082F04LogH2 = N3.frac (45834896091324697673506177506761077323949823592294691051832471627488) (225534750431106751848422087753157161891408955367936963744633350828125) := rfl
  have hInt19 : (14307845683879512538225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (225534750431106751848422087753157161891408955367936963744633350828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3226916405520553769156202850934997789249460679561126895486929780828855035343206124467578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (317678795115413011569 : Int) * (45834896091324697673506177506761077323949823592294691051832471627488 : Int) * (3226916405520553769156202850934997789249460679561126895486929780828855035343206124467578125 : Int) = (14560774564532183303510716108531759246554988392170673289276438446114498543553136802408672 : Int) * 14307845683879512538225 * 225534750431106751848422087753157161891408955367936963744633350828125 := rfl
  have hBridge23 : ((q11EdgeS003G008082F04LogY ^ 2) * q11EdgeS003G008082F04LogH2) = N3.frac (14560774564532183303510716108531759246554988392170673289276438446114498543553136802408672) (3226916405520553769156202850934997789249460679561126895486929780828855035343206124467578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3226916405520553769156202850934997789249460679561126895486929780828855035343206124467578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (9680749216561661307468608552804993367748382038683380686460789342486565106029618373402734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3226916405520553769156202850934997789249460679561126895486929780828855035343206124467578125 + (14560774564532183303510716108531759246554988392170673289276438446114498543553136802408672 : Int) * 3) * (9680749216561661307468608552804993367748382038683380686460789342486565106029618373402734375 : Int) = (3270598729214150319066734999260593066989125644737638915354759096167198530973865534874804141 : Int) * 3 * 3226916405520553769156202850934997789249460679561126895486929780828855035343206124467578125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G008082F04LogY ^ 2) * q11EdgeS003G008082F04LogH2)) = N3.frac (3270598729214150319066734999260593066989125644737638915354759096167198530973865534874804141) (9680749216561661307468608552804993367748382038683380686460789342486565106029618373402734375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9680749216561661307468608552804993367748382038683380686460789342486565106029618373402734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9680749216561661307468608552804993367748382038683380686460789342486565106029618373402734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3270598729214150319066734999260593066989125644737638915354759096167198530973865534874804141 : Int) * 9680749216561661307468608552804993367748382038683380686460789342486565106029618373402734375 = (3270598729214150319066734999260593066989125644737638915354759096167198530973865534874804141 : Int) * 9680749216561661307468608552804993367748382038683380686460789342486565106029618373402734375 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G008082F04LogY ^ 2) * q11EdgeS003G008082F04LogH2)) = q11EdgeS003G008082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G008082F04LogY ^ 2) 1 4 q11EdgeS003G008082F04LogH2 q11EdgeS003G008082F04LogH1 q11EdgeS003G008082F04LogH2_exact hBridge32
theorem q11EdgeS003G008082F04LogH0_exact : hsum (q11EdgeS003G008082F04LogY ^ 2) 0 6 = q11EdgeS003G008082F04LogH0 := by
  have hBridge1 : q11EdgeS003G008082F04LogY = N3.frac (-17823546087) (119615407385) := rfl
  have hInt2 : (119615407385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (119615407385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (14307845683879512538225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-17823546087 : Int) * (-17823546087 : Int) * (14307845683879512538225 : Int) = (317678795115413011569 : Int) * 119615407385 * 119615407385 := rfl
  have hBridge6 : (q11EdgeS003G008082F04LogY * q11EdgeS003G008082F04LogY) = N3.frac (317678795115413011569) (14307845683879512538225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082F04LogY ^ 2) = (q11EdgeS003G008082F04LogY * q11EdgeS003G008082F04LogY) := pow_two q11EdgeS003G008082F04LogY
  have hBridge8 : (q11EdgeS003G008082F04LogY ^ 2) = N3.frac (317678795115413011569) (14307845683879512538225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G008082F04LogH0 = N3.frac (46516555252834830125344342937408225059875987596581162023470436066211716311834133623539428586182011367867850363868) (46170221964967246052250231161340763318456261014244472566201000542447293588117233407797873651786329288437236328125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G008082F04LogH1 = N3.frac (3270598729214150319066734999260593066989125644737638915354759096167198530973865534874804141) (9680749216561661307468608552804993367748382038683380686460789342486565106029618373402734375) := rfl
  have hInt19 : (14307845683879512538225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9680749216561661307468608552804993367748382038683380686460789342486565106029618373402734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (46170221964967246052250231161340763318456261014244472566201000542447293588117233407797873651786329288437236328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (317678795115413011569 : Int) * (3270598729214150319066734999260593066989125644737638915354759096167198530973865534874804141 : Int) * (46170221964967246052250231161340763318456261014244472566201000542447293588117233407797873651786329288437236328125 : Int) = (346333287867584073094111776067461741419726582336689457269435523764422723716900215741554934395682079430614035743 : Int) * 14307845683879512538225 * 9680749216561661307468608552804993367748382038683380686460789342486565106029618373402734375 := rfl
  have hBridge23 : ((q11EdgeS003G008082F04LogY ^ 2) * q11EdgeS003G008082F04LogH1) = N3.frac (346333287867584073094111776067461741419726582336689457269435523764422723716900215741554934395682079430614035743) (46170221964967246052250231161340763318456261014244472566201000542447293588117233407797873651786329288437236328125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (46170221964967246052250231161340763318456261014244472566201000542447293588117233407797873651786329288437236328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (46170221964967246052250231161340763318456261014244472566201000542447293588117233407797873651786329288437236328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 46170221964967246052250231161340763318456261014244472566201000542447293588117233407797873651786329288437236328125 + (346333287867584073094111776067461741419726582336689457269435523764422723716900215741554934395682079430614035743 : Int) * 1) * (46170221964967246052250231161340763318456261014244472566201000542447293588117233407797873651786329288437236328125 : Int) = (46516555252834830125344342937408225059875987596581162023470436066211716311834133623539428586182011367867850363868 : Int) * 1 * 46170221964967246052250231161340763318456261014244472566201000542447293588117233407797873651786329288437236328125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G008082F04LogY ^ 2) * q11EdgeS003G008082F04LogH1)) = N3.frac (46516555252834830125344342937408225059875987596581162023470436066211716311834133623539428586182011367867850363868) (46170221964967246052250231161340763318456261014244472566201000542447293588117233407797873651786329288437236328125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (46170221964967246052250231161340763318456261014244472566201000542447293588117233407797873651786329288437236328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (46170221964967246052250231161340763318456261014244472566201000542447293588117233407797873651786329288437236328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (46516555252834830125344342937408225059875987596581162023470436066211716311834133623539428586182011367867850363868 : Int) * 46170221964967246052250231161340763318456261014244472566201000542447293588117233407797873651786329288437236328125 = (46516555252834830125344342937408225059875987596581162023470436066211716311834133623539428586182011367867850363868 : Int) * 46170221964967246052250231161340763318456261014244472566201000542447293588117233407797873651786329288437236328125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G008082F04LogY ^ 2) * q11EdgeS003G008082F04LogH1)) = q11EdgeS003G008082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G008082F04LogY ^ 2) 0 5 q11EdgeS003G008082F04LogH1 q11EdgeS003G008082F04LogH0 q11EdgeS003G008082F04LogH1_exact hBridge32
theorem q11EdgeS003G008082F04LogP0_exact : (q11EdgeS003G008082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G008082F04LogP0 := by
  have hBridge1 : q11EdgeS003G008082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G008082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G008082F04LogP1_exact : (q11EdgeS003G008082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G008082F04LogP1 := by
  have hBridge1 : q11EdgeS003G008082F04LogP1 = N3.frac (317678795115413011569) (14307845683879512538225) := rfl
  have hBridge2 : q11EdgeS003G008082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G008082F04LogY = N3.frac (-17823546087) (119615407385) := rfl
  have hInt4 : (119615407385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (119615407385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (14307845683879512538225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-17823546087 : Int) * (-17823546087 : Int) * (14307845683879512538225 : Int) = (317678795115413011569 : Int) * 119615407385 * 119615407385 := rfl
  have hBridge8 : (q11EdgeS003G008082F04LogY * q11EdgeS003G008082F04LogY) = N3.frac (317678795115413011569) (14307845683879512538225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G008082F04LogY ^ 2) = (q11EdgeS003G008082F04LogY * q11EdgeS003G008082F04LogY) := pow_two q11EdgeS003G008082F04LogY
  have hBridge10 : (q11EdgeS003G008082F04LogY ^ 2) = N3.frac (317678795115413011569) (14307845683879512538225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (14307845683879512538225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (14307845683879512538225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (317678795115413011569 : Int) * (14307845683879512538225 : Int) = (317678795115413011569 : Int) * 1 * 14307845683879512538225 := rfl
  have hBridge15 : (q11EdgeS003G008082F04LogP0 * (q11EdgeS003G008082F04LogY ^ 2)) = N3.frac (317678795115413011569) (14307845683879512538225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (14307845683879512538225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (14307845683879512538225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (317678795115413011569 : Int) * 14307845683879512538225 = (317678795115413011569 : Int) * 14307845683879512538225 := rfl
  have hBridge19 : (q11EdgeS003G008082F04LogP0 * (q11EdgeS003G008082F04LogY ^ 2)) = q11EdgeS003G008082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G008082F04LogY ^ 2) 0 q11EdgeS003G008082F04LogP0 q11EdgeS003G008082F04LogP1 q11EdgeS003G008082F04LogP0_exact hBridge19
theorem q11EdgeS003G008082F04LogP2_exact : (q11EdgeS003G008082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G008082F04LogP2 := by
  have hBridge1 : q11EdgeS003G008082F04LogP2 = N3.frac (100919816865980557898442121949426127841761) (204714448113709595836147419770244982086150625) := rfl
  have hBridge2 : q11EdgeS003G008082F04LogP1 = N3.frac (317678795115413011569) (14307845683879512538225) := rfl
  have hBridge3 : q11EdgeS003G008082F04LogY = N3.frac (-17823546087) (119615407385) := rfl
  have hInt4 : (119615407385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (119615407385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (14307845683879512538225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-17823546087 : Int) * (-17823546087 : Int) * (14307845683879512538225 : Int) = (317678795115413011569 : Int) * 119615407385 * 119615407385 := rfl
  have hBridge8 : (q11EdgeS003G008082F04LogY * q11EdgeS003G008082F04LogY) = N3.frac (317678795115413011569) (14307845683879512538225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G008082F04LogY ^ 2) = (q11EdgeS003G008082F04LogY * q11EdgeS003G008082F04LogY) := pow_two q11EdgeS003G008082F04LogY
  have hBridge10 : (q11EdgeS003G008082F04LogY ^ 2) = N3.frac (317678795115413011569) (14307845683879512538225) := hBridge9.trans hBridge8
  have hInt11 : (14307845683879512538225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (14307845683879512538225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (204714448113709595836147419770244982086150625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (317678795115413011569 : Int) * (317678795115413011569 : Int) * (204714448113709595836147419770244982086150625 : Int) = (100919816865980557898442121949426127841761 : Int) * 14307845683879512538225 * 14307845683879512538225 := rfl
  have hBridge15 : (q11EdgeS003G008082F04LogP1 * (q11EdgeS003G008082F04LogY ^ 2)) = N3.frac (100919816865980557898442121949426127841761) (204714448113709595836147419770244982086150625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (204714448113709595836147419770244982086150625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (204714448113709595836147419770244982086150625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (100919816865980557898442121949426127841761 : Int) * 204714448113709595836147419770244982086150625 = (100919816865980557898442121949426127841761 : Int) * 204714448113709595836147419770244982086150625 := rfl
  have hBridge19 : (q11EdgeS003G008082F04LogP1 * (q11EdgeS003G008082F04LogY ^ 2)) = q11EdgeS003G008082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G008082F04LogY ^ 2) 1 q11EdgeS003G008082F04LogP1 q11EdgeS003G008082F04LogP2 q11EdgeS003G008082F04LogP1_exact hBridge19
theorem q11EdgeS003G008082F04LogP3_exact : (q11EdgeS003G008082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G008082F04LogP3 := by
  have hBridge1 : q11EdgeS003G008082F04LogP3 = N3.frac (32060085825252840118099601129398718181912611683507035294333009) (2929022732871516257771715425365677427161155264518661866813420140625) := rfl
  have hBridge2 : q11EdgeS003G008082F04LogP2 = N3.frac (100919816865980557898442121949426127841761) (204714448113709595836147419770244982086150625) := rfl
  have hBridge3 : q11EdgeS003G008082F04LogY = N3.frac (-17823546087) (119615407385) := rfl
  have hInt4 : (119615407385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (119615407385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (14307845683879512538225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-17823546087 : Int) * (-17823546087 : Int) * (14307845683879512538225 : Int) = (317678795115413011569 : Int) * 119615407385 * 119615407385 := rfl
  have hBridge8 : (q11EdgeS003G008082F04LogY * q11EdgeS003G008082F04LogY) = N3.frac (317678795115413011569) (14307845683879512538225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G008082F04LogY ^ 2) = (q11EdgeS003G008082F04LogY * q11EdgeS003G008082F04LogY) := pow_two q11EdgeS003G008082F04LogY
  have hBridge10 : (q11EdgeS003G008082F04LogY ^ 2) = N3.frac (317678795115413011569) (14307845683879512538225) := hBridge9.trans hBridge8
  have hInt11 : (204714448113709595836147419770244982086150625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (14307845683879512538225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2929022732871516257771715425365677427161155264518661866813420140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (100919816865980557898442121949426127841761 : Int) * (317678795115413011569 : Int) * (2929022732871516257771715425365677427161155264518661866813420140625 : Int) = (32060085825252840118099601129398718181912611683507035294333009 : Int) * 204714448113709595836147419770244982086150625 * 14307845683879512538225 := rfl
  have hBridge15 : (q11EdgeS003G008082F04LogP2 * (q11EdgeS003G008082F04LogY ^ 2)) = N3.frac (32060085825252840118099601129398718181912611683507035294333009) (2929022732871516257771715425365677427161155264518661866813420140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2929022732871516257771715425365677427161155264518661866813420140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2929022732871516257771715425365677427161155264518661866813420140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (32060085825252840118099601129398718181912611683507035294333009 : Int) * 2929022732871516257771715425365677427161155264518661866813420140625 = (32060085825252840118099601129398718181912611683507035294333009 : Int) * 2929022732871516257771715425365677427161155264518661866813420140625 := rfl
  have hBridge19 : (q11EdgeS003G008082F04LogP2 * (q11EdgeS003G008082F04LogY ^ 2)) = q11EdgeS003G008082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G008082F04LogY ^ 2) 2 q11EdgeS003G008082F04LogP2 q11EdgeS003G008082F04LogP3 q11EdgeS003G008082F04LogP2_exact hBridge19
theorem q11EdgeS003G008082F04LogP4_exact : (q11EdgeS003G008082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G008082F04LogP4 := by
  have hBridge1 : q11EdgeS003G008082F04LogP4 = N3.frac (10184809436263053875298577925668360458016169002462287245101782658761901887855581121) (41908005266500698300729907154999971288954034799495154486843243906868247212249430187890625) := rfl
  have hBridge2 : q11EdgeS003G008082F04LogP3 = N3.frac (32060085825252840118099601129398718181912611683507035294333009) (2929022732871516257771715425365677427161155264518661866813420140625) := rfl
  have hBridge3 : q11EdgeS003G008082F04LogY = N3.frac (-17823546087) (119615407385) := rfl
  have hInt4 : (119615407385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (119615407385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (14307845683879512538225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-17823546087 : Int) * (-17823546087 : Int) * (14307845683879512538225 : Int) = (317678795115413011569 : Int) * 119615407385 * 119615407385 := rfl
  have hBridge8 : (q11EdgeS003G008082F04LogY * q11EdgeS003G008082F04LogY) = N3.frac (317678795115413011569) (14307845683879512538225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G008082F04LogY ^ 2) = (q11EdgeS003G008082F04LogY * q11EdgeS003G008082F04LogY) := pow_two q11EdgeS003G008082F04LogY
  have hBridge10 : (q11EdgeS003G008082F04LogY ^ 2) = N3.frac (317678795115413011569) (14307845683879512538225) := hBridge9.trans hBridge8
  have hInt11 : (2929022732871516257771715425365677427161155264518661866813420140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (14307845683879512538225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (41908005266500698300729907154999971288954034799495154486843243906868247212249430187890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (32060085825252840118099601129398718181912611683507035294333009 : Int) * (317678795115413011569 : Int) * (41908005266500698300729907154999971288954034799495154486843243906868247212249430187890625 : Int) = (10184809436263053875298577925668360458016169002462287245101782658761901887855581121 : Int) * 2929022732871516257771715425365677427161155264518661866813420140625 * 14307845683879512538225 := rfl
  have hBridge15 : (q11EdgeS003G008082F04LogP3 * (q11EdgeS003G008082F04LogY ^ 2)) = N3.frac (10184809436263053875298577925668360458016169002462287245101782658761901887855581121) (41908005266500698300729907154999971288954034799495154486843243906868247212249430187890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (41908005266500698300729907154999971288954034799495154486843243906868247212249430187890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (41908005266500698300729907154999971288954034799495154486843243906868247212249430187890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10184809436263053875298577925668360458016169002462287245101782658761901887855581121 : Int) * 41908005266500698300729907154999971288954034799495154486843243906868247212249430187890625 = (10184809436263053875298577925668360458016169002462287245101782658761901887855581121 : Int) * 41908005266500698300729907154999971288954034799495154486843243906868247212249430187890625 := rfl
  have hBridge19 : (q11EdgeS003G008082F04LogP3 * (q11EdgeS003G008082F04LogY ^ 2)) = q11EdgeS003G008082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G008082F04LogY ^ 2) 3 q11EdgeS003G008082F04LogP3 q11EdgeS003G008082F04LogP4 q11EdgeS003G008082F04LogP3_exact hBridge19
theorem q11EdgeS003G008082F04LogP5_exact : (q11EdgeS003G008082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G008082F04LogP5 := by
  have hBridge1 : q11EdgeS003G008082F04LogP5 = N3.frac (3235497990192135787420420705677029377392635166816853696838043114692510364220397106343548319519190988849) (599613272272301896782470534562867056083847545639538604755857149901912903741782252049323034438783497252431640625) := rfl
  have hBridge2 : q11EdgeS003G008082F04LogP4 = N3.frac (10184809436263053875298577925668360458016169002462287245101782658761901887855581121) (41908005266500698300729907154999971288954034799495154486843243906868247212249430187890625) := rfl
  have hBridge3 : q11EdgeS003G008082F04LogY = N3.frac (-17823546087) (119615407385) := rfl
  have hInt4 : (119615407385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (119615407385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (14307845683879512538225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-17823546087 : Int) * (-17823546087 : Int) * (14307845683879512538225 : Int) = (317678795115413011569 : Int) * 119615407385 * 119615407385 := rfl
  have hBridge8 : (q11EdgeS003G008082F04LogY * q11EdgeS003G008082F04LogY) = N3.frac (317678795115413011569) (14307845683879512538225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G008082F04LogY ^ 2) = (q11EdgeS003G008082F04LogY * q11EdgeS003G008082F04LogY) := pow_two q11EdgeS003G008082F04LogY
  have hBridge10 : (q11EdgeS003G008082F04LogY ^ 2) = N3.frac (317678795115413011569) (14307845683879512538225) := hBridge9.trans hBridge8
  have hInt11 : (41908005266500698300729907154999971288954034799495154486843243906868247212249430187890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (14307845683879512538225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (599613272272301896782470534562867056083847545639538604755857149901912903741782252049323034438783497252431640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10184809436263053875298577925668360458016169002462287245101782658761901887855581121 : Int) * (317678795115413011569 : Int) * (599613272272301896782470534562867056083847545639538604755857149901912903741782252049323034438783497252431640625 : Int) = (3235497990192135787420420705677029377392635166816853696838043114692510364220397106343548319519190988849 : Int) * 41908005266500698300729907154999971288954034799495154486843243906868247212249430187890625 * 14307845683879512538225 := rfl
  have hBridge15 : (q11EdgeS003G008082F04LogP4 * (q11EdgeS003G008082F04LogY ^ 2)) = N3.frac (3235497990192135787420420705677029377392635166816853696838043114692510364220397106343548319519190988849) (599613272272301896782470534562867056083847545639538604755857149901912903741782252049323034438783497252431640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (599613272272301896782470534562867056083847545639538604755857149901912903741782252049323034438783497252431640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (599613272272301896782470534562867056083847545639538604755857149901912903741782252049323034438783497252431640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3235497990192135787420420705677029377392635166816853696838043114692510364220397106343548319519190988849 : Int) * 599613272272301896782470534562867056083847545639538604755857149901912903741782252049323034438783497252431640625 = (3235497990192135787420420705677029377392635166816853696838043114692510364220397106343548319519190988849 : Int) * 599613272272301896782470534562867056083847545639538604755857149901912903741782252049323034438783497252431640625 := rfl
  have hBridge19 : (q11EdgeS003G008082F04LogP4 * (q11EdgeS003G008082F04LogY ^ 2)) = q11EdgeS003G008082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G008082F04LogY ^ 2) 4 q11EdgeS003G008082F04LogP4 q11EdgeS003G008082F04LogP5 q11EdgeS003G008082F04LogP4_exact hBridge19
theorem q11EdgeS003G008082F04LogP6_exact : (q11EdgeS003G008082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G008082F04LogP6 := by
  have hBridge1 : q11EdgeS003G008082F04LogP6 = N3.frac (1027849103122578082397616624338900291360842717179571137666034627450912976745874359708126381069333638201587655068550186994081) (8579174169678125685401392882622652321031856787238356083457301120375467391589599469462739489852565598847059972618742137674394775390625) := rfl
  have hBridge2 : q11EdgeS003G008082F04LogP5 = N3.frac (3235497990192135787420420705677029377392635166816853696838043114692510364220397106343548319519190988849) (599613272272301896782470534562867056083847545639538604755857149901912903741782252049323034438783497252431640625) := rfl
  have hBridge3 : q11EdgeS003G008082F04LogY = N3.frac (-17823546087) (119615407385) := rfl
  have hInt4 : (119615407385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (119615407385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (14307845683879512538225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-17823546087 : Int) * (-17823546087 : Int) * (14307845683879512538225 : Int) = (317678795115413011569 : Int) * 119615407385 * 119615407385 := rfl
  have hBridge8 : (q11EdgeS003G008082F04LogY * q11EdgeS003G008082F04LogY) = N3.frac (317678795115413011569) (14307845683879512538225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G008082F04LogY ^ 2) = (q11EdgeS003G008082F04LogY * q11EdgeS003G008082F04LogY) := pow_two q11EdgeS003G008082F04LogY
  have hBridge10 : (q11EdgeS003G008082F04LogY ^ 2) = N3.frac (317678795115413011569) (14307845683879512538225) := hBridge9.trans hBridge8
  have hInt11 : (599613272272301896782470534562867056083847545639538604755857149901912903741782252049323034438783497252431640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (14307845683879512538225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8579174169678125685401392882622652321031856787238356083457301120375467391589599469462739489852565598847059972618742137674394775390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3235497990192135787420420705677029377392635166816853696838043114692510364220397106343548319519190988849 : Int) * (317678795115413011569 : Int) * (8579174169678125685401392882622652321031856787238356083457301120375467391589599469462739489852565598847059972618742137674394775390625 : Int) = (1027849103122578082397616624338900291360842717179571137666034627450912976745874359708126381069333638201587655068550186994081 : Int) * 599613272272301896782470534562867056083847545639538604755857149901912903741782252049323034438783497252431640625 * 14307845683879512538225 := rfl
  have hBridge15 : (q11EdgeS003G008082F04LogP5 * (q11EdgeS003G008082F04LogY ^ 2)) = N3.frac (1027849103122578082397616624338900291360842717179571137666034627450912976745874359708126381069333638201587655068550186994081) (8579174169678125685401392882622652321031856787238356083457301120375467391589599469462739489852565598847059972618742137674394775390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (8579174169678125685401392882622652321031856787238356083457301120375467391589599469462739489852565598847059972618742137674394775390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (8579174169678125685401392882622652321031856787238356083457301120375467391589599469462739489852565598847059972618742137674394775390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1027849103122578082397616624338900291360842717179571137666034627450912976745874359708126381069333638201587655068550186994081 : Int) * 8579174169678125685401392882622652321031856787238356083457301120375467391589599469462739489852565598847059972618742137674394775390625 = (1027849103122578082397616624338900291360842717179571137666034627450912976745874359708126381069333638201587655068550186994081 : Int) * 8579174169678125685401392882622652321031856787238356083457301120375467391589599469462739489852565598847059972618742137674394775390625 := rfl
  have hBridge19 : (q11EdgeS003G008082F04LogP5 * (q11EdgeS003G008082F04LogY ^ 2)) = q11EdgeS003G008082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G008082F04LogY ^ 2) 5 q11EdgeS003G008082F04LogP5 q11EdgeS003G008082F04LogP6 q11EdgeS003G008082F04LogP5_exact hBridge19
def q11EdgeS003G008082F04LogPositive : QI := ⟨((2121306141199 : Rat) / 549755813888), ((265163267655 : Rat) / 68719476736)⟩
theorem q11EdgeS003G008082F04LogPositive_exact : logPos q11EdgeS003G008082F04LogArgument q11EdgeS003G008082F04LogK = q11EdgeS003G008082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G008082F04LogArgument q11EdgeS003G008082F04LogK q11EdgeS003G008082F04LogDown q11EdgeS003G008082F04LogUp q11EdgeS003G008082F04LogY q11EdgeS003G008082F04LogH0 q11EdgeS003G008082F04LogP6 q11EdgeS003G008082F04LogPositive
    q11EdgeS003G008082F04LogDown_exact q11EdgeS003G008082F04LogUp_exact q11EdgeS003G008082F04LogY_exact q11EdgeS003G008082F04LogH0_exact q11EdgeS003G008082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G008082F04LogDown = N3.frac (50895930649) (68719476736) := rfl
  have hBridge5 : q11EdgeS003G008082F04LogUp = N3.frac (814334890385) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G008082F04LogY = N3.frac (-17823546087) (119615407385) := rfl
  have hBridge7 : q11EdgeS003G008082F04LogH0 = N3.frac (46516555252834830125344342937408225059875987596581162023470436066211716311834133623539428586182011367867850363868) (46170221964967246052250231161340763318456261014244472566201000542447293588117233407797873651786329288437236328125) := rfl
  have hBridge8 : q11EdgeS003G008082F04LogP6 = N3.frac (1027849103122578082397616624338900291360842717179571137666034627450912976745874359708126381069333638201587655068550186994081) (8579174169678125685401392882622652321031856787238356083457301120375467391589599469462739489852565598847059972618742137674394775390625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (68719476736 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68719476735 rfl
  have hInt11 : (0 : Int) * 68719476736 < (50895930649 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50895930648 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G008082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (119615407385 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 119615407384 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-17823546087 : Int) * 1 < (0 : Int) * 119615407385 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17823546086 rfl
  have hBridge16 : q11EdgeS003G008082F04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G008082F04LogY) = N3.frac (17823546087) (119615407385) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-17823546087) (119615407385))
  have hInt18 : (119615407385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (46170221964967246052250231161340763318456261014244472566201000542447293588117233407797873651786329288437236328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5522669909395432334721444396324197067144010150522745873990589061679439007433341269212874492595179410810177193392193408203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-17823546087 : Int) * (46516555252834830125344342937408225059875987596581162023470436066211716311834133623539428586182011367867850363868 : Int) * (5522669909395432334721444396324197067144010150522745873990589061679439007433341269212874492595179410810177193392193408203125 : Int) = (-829089966357383532137890883089628455687567999432304704961339492908111509183345344138871313467460330985550541886021017584516 : Int) * 119615407385 * 46170221964967246052250231161340763318456261014244472566201000542447293588117233407797873651786329288437236328125 := rfl
  have hBridge22 : (q11EdgeS003G008082F04LogY * q11EdgeS003G008082F04LogH0) = N3.frac (-829089966357383532137890883089628455687567999432304704961339492908111509183345344138871313467460330985550541886021017584516) (5522669909395432334721444396324197067144010150522745873990589061679439007433341269212874492595179410810177193392193408203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (5522669909395432334721444396324197067144010150522745873990589061679439007433341269212874492595179410810177193392193408203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5522669909395432334721444396324197067144010150522745873990589061679439007433341269212874492595179410810177193392193408203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-829089966357383532137890883089628455687567999432304704961339492908111509183345344138871313467460330985550541886021017584516 : Int) * (5522669909395432334721444396324197067144010150522745873990589061679439007433341269212874492595179410810177193392193408203125 : Int) = (-1658179932714767064275781766179256911375135998864609409922678985816223018366690688277742626934920661971101083772042035169032 : Int) * 1 * 5522669909395432334721444396324197067144010150522745873990589061679439007433341269212874492595179410810177193392193408203125 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G008082F04LogY * q11EdgeS003G008082F04LogH0)) = N3.frac (-1658179932714767064275781766179256911375135998864609409922678985816223018366690688277742626934920661971101083772042035169032) (5522669909395432334721444396324197067144010150522745873990589061679439007433341269212874492595179410810177193392193408203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (119615407385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (8579174169678125685401392882622652321031856787238356083457301120375467391589599469462739489852565598847059972618742137674394775390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1026201413332918118182519956901348044609441353168493232020438132766328456204773263268765451156841707693527564934317786084188487541665181884765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (17823546087 : Int) * (1027849103122578082397616624338900291360842717179571137666034627450912976745874359708126381069333638201587655068550186994081 : Int) * (1026201413332918118182519956901348044609441353168493232020438132766328456204773263268765451156841707693527564934317786084188487541665181884765625 : Int) = (18319915859986886061870003362861755249967708116808392827085589796909222771256450937369406421409792442865381366684563402161470699711047 : Int) * 119615407385 * 8579174169678125685401392882622652321031856787238356083457301120375467391589599469462739489852565598847059972618742137674394775390625 := rfl
  have hBridge32 : ((-q11EdgeS003G008082F04LogY) * q11EdgeS003G008082F04LogP6) = N3.frac (18319915859986886061870003362861755249967708116808392827085589796909222771256450937369406421409792442865381366684563402161470699711047) (1026201413332918118182519956901348044609441353168493232020438132766328456204773263268765451156841707693527564934317786084188487541665181884765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (119615407385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (119615407385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (14307845683879512538225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-17823546087 : Int) * (-17823546087 : Int) * (14307845683879512538225 : Int) = (317678795115413011569 : Int) * 119615407385 * 119615407385 := rfl
  have hBridge37 : (q11EdgeS003G008082F04LogY * q11EdgeS003G008082F04LogY) = N3.frac (317678795115413011569) (14307845683879512538225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G008082F04LogY ^ 2) = (q11EdgeS003G008082F04LogY * q11EdgeS003G008082F04LogY) := pow_two q11EdgeS003G008082F04LogY
  have hBridge39 : (q11EdgeS003G008082F04LogY ^ 2) = N3.frac (317678795115413011569) (14307845683879512538225) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (14307845683879512538225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (14307845683879512538225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 14307845683879512538225 - (317678795115413011569 : Int) * 1) * (14307845683879512538225 : Int) = (13990166888764099526656 : Int) * 1 * 14307845683879512538225 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G008082F04LogY ^ 2)) = N3.frac (13990166888764099526656) (14307845683879512538225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (1026201413332918118182519956901348044609441353168493232020438132766328456204773263268765451156841707693527564934317786084188487541665181884765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (14307845683879512538225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1003416541610361130017024264299702121282971249100041776921322713605198225922563473061471286738739582428948090769294675065892058536345600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (13990166888764099526656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (18319915859986886061870003362861755249967708116808392827085589796909222771256450937369406421409792442865381366684563402161470699711047 : Int) * 14307845683879512538225 * (1003416541610361130017024264299702121282971249100041776921322713605198225922563473061471286738739582428948090769294675065892058536345600000000000 : Int) = (18319915859986886061870003362861755249967708116808392827085589796909222771256450937369406421409792442865381366684563402161470699711047 : Int) * 1026201413332918118182519956901348044609441353168493232020438132766328456204773263268765451156841707693527564934317786084188487541665181884765625 * (13990166888764099526656 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G008082F04LogY) * q11EdgeS003G008082F04LogP6) / ((1 : Rat) - (q11EdgeS003G008082F04LogY ^ 2))) = N3.frac (18319915859986886061870003362861755249967708116808392827085589796909222771256450937369406421409792442865381366684563402161470699711047) (1003416541610361130017024264299702121282971249100041776921322713605198225922563473061471286738739582428948090769294675065892058536345600000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (1003416541610361130017024264299702121282971249100041776921322713605198225922563473061471286738739582428948090769294675065892058536345600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (501708270805180565008512132149851060641485624550020888460661356802599112961281736530735643369369791214474045384647337532946029268172800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (18319915859986886061870003362861755249967708116808392827085589796909222771256450937369406421409792442865381366684563402161470699711047 : Int) * (501708270805180565008512132149851060641485624550020888460661356802599112961281736530735643369369791214474045384647337532946029268172800000000000 : Int) = (18319915859986886061870003362861755249967708116808392827085589796909222771256450937369406421409792442865381366684563402161470699711047 : Int) * 1 * 1003416541610361130017024264299702121282971249100041776921322713605198225922563473061471286738739582428948090769294675065892058536345600000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G008082F04LogY) * q11EdgeS003G008082F04LogP6) / ((1 : Rat) - (q11EdgeS003G008082F04LogY ^ 2)))) = N3.frac (18319915859986886061870003362861755249967708116808392827085589796909222771256450937369406421409792442865381366684563402161470699711047) (501708270805180565008512132149851060641485624550020888460661356802599112961281736530735643369369791214474045384647337532946029268172800000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (6 : Rat) = N3.frac (6) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (6 : Int)
  have hBridge61 : (q11EdgeS003G008082F04LogK : Rat) = (6 : Rat) := by simp only [q11EdgeS003G008082F04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G008082F04LogK : Rat) = N3.frac (6) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (6 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G008082F04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((814334890385 : Int) * 68719476736 - (50895930649 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 68719476736 := rfl
  have hBridge71 : (q11EdgeS003G008082F04LogUp - q11EdgeS003G008082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (814334890384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (50895930649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 68719476736 * (814334890384 : Int) = (1 : Int) * 1099511627776 * (50895930649 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G008082F04LogUp - q11EdgeS003G008082F04LogDown) / q11EdgeS003G008082F04LogDown) = N3.frac (1) (814334890384) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (5522669909395432334721444396324197067144010150522745873990589061679439007433341269212874492595179410810177193392193408203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (501708270805180565008512132149851060641485624550020888460661356802599112961281736530735643369369791214474045384647337532946029268172800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (7726307370399780701131086835107706333878878618070321682294184894760026339603738742573328907888294784702900298923568998007368850729861120000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-1658179932714767064275781766179256911375135998864609409922678985816223018366690688277742626934920661971101083772042035169032 : Int) * 501708270805180565008512132149851060641485624550020888460661356802599112961281736530735643369369791214474045384647337532946029268172800000000000 - (18319915859986886061870003362861755249967708116808392827085589796909222771256450937369406421409792442865381366684563402161470699711047 : Int) * 5522669909395432334721444396324197067144010150522745873990589061679439007433341269212874492595179410810177193392193408203125) * (7726307370399780701131086835107706333878878618070321682294184894760026339603738742573328907888294784702900298923568998007368850729861120000000000 : Int) = (-2319821399310048367539982166191760240682821438193504917052204848654296823612272636219441804023613855401341410521883786909669165542447474390521823 : Int) * 5522669909395432334721444396324197067144010150522745873990589061679439007433341269212874492595179410810177193392193408203125 * 501708270805180565008512132149851060641485624550020888460661356802599112961281736530735643369369791214474045384647337532946029268172800000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G008082F04LogY * q11EdgeS003G008082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G008082F04LogY) * q11EdgeS003G008082F04LogP6) / ((1 : Rat) - (q11EdgeS003G008082F04LogY ^ 2))))) = N3.frac (-2319821399310048367539982166191760240682821438193504917052204848654296823612272636219441804023613855401341410521883786909669165542447474390521823) (7726307370399780701131086835107706333878878618070321682294184894760026339603738742573328907888294784702900298923568998007368850729861120000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (6 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G008082F04LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (7726307370399780701131086835107706333878878618070321682294184894760026339603738742573328907888294784702900298923568998007368850729861120000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (377261102070301792047416349370493473333929620022964925893270746814454411113463805789713325580483143784321303658377392480828557164544000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-2319821399310048367539982166191760240682821438193504917052204848654296823612272636219441804023613855401341410521883786909669165542447474390521823 : Int) * 500000000000000000000 + (2079441541679835928251 : Int) * 7726307370399780701131086835107706333878878618070321682294184894760026339603738742573328907888294784702900298923568998007368850729861120000000000) * (377261102070301792047416349370493473333929620022964925893270746814454411113463805789713325580483143784321303658377392480828557164544000000000000000000000 : Int) = (1455712286146618645171911558811092740598933442663223367342599909360176043379751636189656441335420549393902586003717137202348079629693673522226875181593213 : Int) * 7726307370399780701131086835107706333878878618070321682294184894760026339603738742573328907888294784702900298923568998007368850729861120000000000 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G008082F04LogY * q11EdgeS003G008082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G008082F04LogY) * q11EdgeS003G008082F04LogP6) / ((1 : Rat) - (q11EdgeS003G008082F04LogY ^ 2))))) + ((q11EdgeS003G008082F04LogK : Rat) * L2.lo)) = N3.frac (1455712286146618645171911558811092740598933442663223367342599909360176043379751636189656441335420549393902586003717137202348079629693673522226875181593213) (377261102070301792047416349370493473333929620022964925893270746814454411113463805789713325580483143784321303658377392480828557164544000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (5522669909395432334721444396324197067144010150522745873990589061679439007433341269212874492595179410810177193392193408203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (501708270805180565008512132149851060641485624550020888460661356802599112961281736530735643369369791214474045384647337532946029268172800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (38631536851998903505655434175538531669394393090351608411470924473800131698018693712866644539441473923514501494617844990036844253649305600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-1658179932714767064275781766179256911375135998864609409922678985816223018366690688277742626934920661971101083772042035169032 : Int) * 501708270805180565008512132149851060641485624550020888460661356802599112961281736530735643369369791214474045384647337532946029268172800000000000 + (18319915859986886061870003362861755249967708116808392827085589796909222771256450937369406421409792442865381366684563402161470699711047 : Int) * 5522669909395432334721444396324197067144010150522745873990589061679439007433341269212874492595179410810177193392193408203125) * (38631536851998903505655434175538531669394393090351608411470924473800131698018693712866644539441473923514501494617844990036844253649305600000000000 : Int) = (-11599106993728974795261930377430820685533396882472497535272531747900303289337342874323715575763180688109599016408150204078923063779370884197107877 : Int) * 5522669909395432334721444396324197067144010150522745873990589061679439007433341269212874492595179410810177193392193408203125 * 501708270805180565008512132149851060641485624550020888460661356802599112961281736530735643369369791214474045384647337532946029268172800000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G008082F04LogY * q11EdgeS003G008082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G008082F04LogY) * q11EdgeS003G008082F04LogP6) / ((1 : Rat) - (q11EdgeS003G008082F04LogY ^ 2))))) = N3.frac (-11599106993728974795261930377430820685533396882472497535272531747900303289337342874323715575763180688109599016408150204078923063779370884197107877) (38631536851998903505655434175538531669394393090351608411470924473800131698018693712866644539441473923514501494617844990036844253649305600000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (38631536851998903505655434175538531669394393090351608411470924473800131698018693712866644539441473923514501494617844990036844253649305600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (814334890384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (38631536851998903505655434175538531669394393090351608411470924473800131698018693712866644539441473923514501494617844990036844253649305600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-11599106993728974795261930377430820685533396882472497535272531747900303289337342874323715575763180688109599016408150204078923063779370884197107877 : Int) * 814334890384 + (1 : Int) * 38631536851998903505655434175538531669394393090351608411470924473800131698018693712866644539441473923514501494617844990036844253649305600000000000) * (38631536851998903505655434175538531669394393090351608411470924473800131698018693712866644539441473923514501494617844990036844253649305600000000000 : Int) = (-11599106993681535421967017047412001627629207104438812255834957286234486255273965839578609772460627832893901236934785684259753987799492484197107877 : Int) * 38631536851998903505655434175538531669394393090351608411470924473800131698018693712866644539441473923514501494617844990036844253649305600000000000 * 814334890384 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G008082F04LogY * q11EdgeS003G008082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G008082F04LogY) * q11EdgeS003G008082F04LogP6) / ((1 : Rat) - (q11EdgeS003G008082F04LogY ^ 2))))) + ((q11EdgeS003G008082F04LogUp - q11EdgeS003G008082F04LogDown) / q11EdgeS003G008082F04LogDown)) = N3.frac (-11599106993681535421967017047412001627629207104438812255834957286234486255273965839578609772460627832893901236934785684259753987799492484197107877) (38631536851998903505655434175538531669394393090351608411470924473800131698018693712866644539441473923514501494617844990036844253649305600000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (6 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G008082F04LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (38631536851998903505655434175538531669394393090351608411470924473800131698018693712866644539441473923514501494617844990036844253649305600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (377261102070301792047416349370493473333929620022964925893270746814454411113463805789713325580483143784321303658377392480828557164544000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-11599106993681535421967017047412001627629207104438812255834957286234486255273965839578609772460627832893901236934785684259753987799492484197107877 : Int) * 250000000000000000000 + (1039720770839917964127 : Int) * 38631536851998903505655434175538531669394393090351608411470924473800131698018693712866644539441473923514501494617844990036844253649305600000000000) * (377261102070301792047416349370493473333929620022964925893270746814454411113463805789713325580483143784321303658377392480828557164544000000000000000000000 : Int) = (1455712286174633356265316666278463765958492355666953284524654922207628265188894437833810738580006033831304985250897626399903537138291837171599163301924227 : Int) * 38631536851998903505655434175538531669394393090351608411470924473800131698018693712866644539441473923514501494617844990036844253649305600000000000 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G008082F04LogY * q11EdgeS003G008082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G008082F04LogY) * q11EdgeS003G008082F04LogP6) / ((1 : Rat) - (q11EdgeS003G008082F04LogY ^ 2))))) + ((q11EdgeS003G008082F04LogUp - q11EdgeS003G008082F04LogDown) / q11EdgeS003G008082F04LogDown)) + ((q11EdgeS003G008082F04LogK : Rat) * L2.hi)) = N3.frac (1455712286174633356265316666278463765958492355666953284524654922207628265188894437833810738580006033831304985250897626399903537138291837171599163301924227) (377261102070301792047416349370493473333929620022964925893270746814454411113463805789713325580483143784321303658377392480828557164544000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (377261102070301792047416349370493473333929620022964925893270746814454411113463805789713325580483143784321303658377392480828557164544000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (4242612282398 : Int) * 377261102070301792047416349370493473333929620022964925893270746814454411113463805789713325580483143784321303658377392480828557164544000000000000000000000 ≤ (1455712286146618645171911558811092740598933442663223367342599909360176043379751636189656441335420549393902586003717137202348079629693673522226875181593213 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 123032140321597940163849084404535092196183778791693716678803175178216396429444995783230575244229384679527925688575352988923197776270847287529218703884288 rfl
  have hInt115 : (1455712286146618645171911558811092740598933442663223367342599909360176043379751636189656441335420549393902586003717137202348079629693673522226875181593213 : Int) * 1099511627776 < ((4242612282398 : Int)+1) * 377261102070301792047416349370493473333929620022964925893270746814454411113463805789713325580483143784321303658377392480828557164544000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 254228961748703851883567264965958381137745841231271209214467571636238014684018810006482750336253759104793377969802039491905359388273152712470781296115711 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G008082F04LogY * q11EdgeS003G008082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G008082F04LogY) * q11EdgeS003G008082F04LogP6) / ((1 : Rat) - (q11EdgeS003G008082F04LogY ^ 2))))) + ((q11EdgeS003G008082F04LogK : Rat) * L2.lo))) = N3.frac (4242612282398) 1099511627776 := root129_rdn_cert (4242612282398 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (377261102070301792047416349370493473333929620022964925893270746814454411113463805789713325580483143784321303658377392480828557164544000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((4242612282480 : Int)-1) * 377261102070301792047416349370493473333929620022964925893270746814454411113463805789713325580483143784321303658377392480828557164544000000000000000000000 < (1455712286174633356265316666278463765958492355666953284524654922207628265188894437833810738580006033831304985250897626399903537138291837171599163301924227 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 367383468611367274364453685821359870248139357242512832006657858965818531236057205115988799374922311544758985432191687352978497453963879098349781780529151 rfl
  have hInt119 : (1455712286174633356265316666278463765958492355666953284524654922207628265188894437833810738580006033831304985250897626399903537138291837171599163301924227 : Int) * 1099511627776 ≤ (4242612282480 : Int) * 377261102070301792047416349370493473333929620022964925893270746814454411113463805789713325580483143784321303658377392480828557164544000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9877633458934517682962663549133603085790262780452093886612887848635879877406600673724526205560832239562318226185705127850059710580120901650218219470848 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G008082F04LogY * q11EdgeS003G008082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G008082F04LogY) * q11EdgeS003G008082F04LogP6) / ((1 : Rat) - (q11EdgeS003G008082F04LogY ^ 2))))) + ((q11EdgeS003G008082F04LogUp - q11EdgeS003G008082F04LogDown) / q11EdgeS003G008082F04LogDown)) + ((q11EdgeS003G008082F04LogK : Rat) * L2.hi))) = N3.frac (4242612282480) 1099511627776 := root129_rup_cert (4242612282480 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G008082F04LogPositive.lo = N3.frac (2121306141199) (549755813888) := rfl
  have hBridge122 : q11EdgeS003G008082F04LogPositive.hi = N3.frac (265163267655) (68719476736) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (4242612282398 : Int) * 549755813888 = (2121306141199 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G008082F04LogY * q11EdgeS003G008082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G008082F04LogY) * q11EdgeS003G008082F04LogP6) / ((1 : Rat) - (q11EdgeS003G008082F04LogY ^ 2))))) + ((q11EdgeS003G008082F04LogK : Rat) * L2.lo))) = q11EdgeS003G008082F04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (4242612282480 : Int) * 68719476736 = (265163267655 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G008082F04LogY * q11EdgeS003G008082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G008082F04LogY) * q11EdgeS003G008082F04LogP6) / ((1 : Rat) - (q11EdgeS003G008082F04LogY ^ 2))))) + ((q11EdgeS003G008082F04LogUp - q11EdgeS003G008082F04LogDown) / q11EdgeS003G008082F04LogDown)) + ((q11EdgeS003G008082F04LogK : Rat) * L2.hi))) = q11EdgeS003G008082F04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G008082F04LogValue : QI := ⟨((2121306141199 : Rat) / 549755813888), ((265163267655 : Rat) / 68719476736)⟩
theorem q11EdgeS003G008082F04LogValue_exact : logI q11EdgeS003G008082F04LogArgument = q11EdgeS003G008082F04LogValue := by
  refine q11LogI082_exact q11EdgeS003G008082F04LogArgument q11EdgeS003G008082F04LogK q11EdgeS003G008082F04LogPositive q11EdgeS003G008082F04LogValue q11EdgeS003G008082F04LogK_exact q11EdgeS003G008082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G008082F04LogArgument = N3.frac (19341622213369448099833285316545721) (408046546151576629896168025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (408046546151576629896168025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 408046546151576629896168024999999 rfl
  have hInt7 : (0 : Int) * 408046546151576629896168025000000 < (19341622213369448099833285316545721 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19341622213369448099833285316545720 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G008082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G008082F04LogPositive.lo = N3.frac (2121306141199) (549755813888) := rfl
  have hBridge10 : q11EdgeS003G008082F04LogPositive.hi = N3.frac (265163267655) (68719476736) := rfl
  have hBridge11 : q11EdgeS003G008082F04LogValue.lo = N3.frac (2121306141199) (549755813888) := rfl
  have hBridge12 : q11EdgeS003G008082F04LogValue.hi = N3.frac (265163267655) (68719476736) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2121306141199 : Int) * 549755813888 = (2121306141199 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS003G008082F04LogPositive.lo = q11EdgeS003G008082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (265163267655 : Int) * 68719476736 = (265163267655 : Int) * 68719476736 := rfl
  have hBridge20 : q11EdgeS003G008082F04LogPositive.hi = q11EdgeS003G008082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G008082F04AtanMagnitude : Rat := ((138998664810295189 : Rat) / 4581854900000000)
def q11EdgeS003G008082F04AtanReduced : Rat := ((4581854900000000 : Rat) / 138998664810295189)
def q11EdgeS003G008082F04AtanRatio : Rat := ((4581854900000000 : Rat) / 138998664810295189)
def q11EdgeS003G008082F04AtanDown : Rat := ((18121766659 : Rat) / 549755813888)
def q11EdgeS003G008082F04AtanUp : Rat := ((36243533319 : Rat) / 1099511627776)
def q11EdgeS003G008082F04AtanIndex : Nat := 0
theorem q11EdgeS003G008082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G008082F04AtanArgument = q11EdgeS003G008082F04AtanMagnitude := by
  have hBridge1 : q11EdgeS003G008082F04AtanArgument = N3.frac (138998664810295189) (4581854900000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (4581854900000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4581854899999999 rfl
  have hInt5 : (0 : Int) * 4581854900000000 ≤ (138998664810295189 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 138998664810295189 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G008082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G008082F04AtanMagnitude = N3.frac (138998664810295189) (4581854900000000) := rfl
  have hInt8 : (4581854900000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4581854900000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (138998664810295189 : Int) * 4581854900000000 = (138998664810295189 : Int) * 4581854900000000 := rfl
  have hBridge11 : q11EdgeS003G008082F04AtanArgument = q11EdgeS003G008082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G008082F04AtanReduced_exact : q11AtanPArg082 q11EdgeS003G008082F04AtanMagnitude = q11EdgeS003G008082F04AtanReduced := by
  have hBridge1 : q11EdgeS003G008082F04AtanMagnitude = N3.frac (138998664810295189) (4581854900000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (4581854900000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4581854899999999 rfl
  have hInt5 : (1 : Int) * 4581854900000000 < (138998664810295189 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 134416809910295188 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G008082F04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4581854900000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (138998664810295189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (138998664810295189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 4581854900000000 * (138998664810295189 : Int) = (4581854900000000 : Int) * 1 * (138998664810295189 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G008082F04AtanMagnitude) = N3.frac (4581854900000000) (138998664810295189) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G008082F04AtanReduced = N3.frac (4581854900000000) (138998664810295189) := rfl
  have hInt14 : (138998664810295189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (138998664810295189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (4581854900000000 : Int) * 138998664810295189 = (4581854900000000 : Int) * 138998664810295189 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G008082F04AtanMagnitude) = q11EdgeS003G008082F04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G008082F04AtanIndex_exact : atIdx q11EdgeS003G008082F04AtanReduced = q11EdgeS003G008082F04AtanIndex := by
  have hBridge1 : q11EdgeS003G008082F04AtanReduced = N3.frac (4581854900000000) (138998664810295189) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (138998664810295189 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 138998664810295188 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (4581854900000000 : Int) * 8 < (1 : Int) * 138998664810295189 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 102343825610295188 rfl
  have hBridge13 : q11EdgeS003G008082F04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS003G008082F04AtanIndex]
theorem q11EdgeS003G008082F04AtanRatio_exact : (q11EdgeS003G008082F04AtanReduced - (q11EdgeS003G008082F04AtanIndex : Rat) / 4) / (1 + q11EdgeS003G008082F04AtanReduced * ((q11EdgeS003G008082F04AtanIndex : Rat) / 4)) = q11EdgeS003G008082F04AtanRatio := by
  have hBridge1 : q11EdgeS003G008082F04AtanReduced = N3.frac (4581854900000000) (138998664810295189) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS003G008082F04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS003G008082F04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS003G008082F04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G008082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (138998664810295189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (138998664810295189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((4581854900000000 : Int) * 1 - (0 : Int) * 138998664810295189) * (138998664810295189 : Int) = (4581854900000000 : Int) * 138998664810295189 * 1 := rfl
  have hBridge16 : (q11EdgeS003G008082F04AtanReduced - ((q11EdgeS003G008082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (4581854900000000) (138998664810295189) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (138998664810295189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4581854900000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 138998664810295189 * 1 := rfl
  have hBridge22 : (q11EdgeS003G008082F04AtanReduced * ((q11EdgeS003G008082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G008082F04AtanReduced * ((q11EdgeS003G008082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (138998664810295189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (138998664810295189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (4581854900000000 : Int) * 1 * (138998664810295189 : Int) = (4581854900000000 : Int) * 138998664810295189 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G008082F04AtanReduced - ((q11EdgeS003G008082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G008082F04AtanReduced * ((q11EdgeS003G008082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (4581854900000000) (138998664810295189) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G008082F04AtanRatio = N3.frac (4581854900000000) (138998664810295189) := rfl
  have hInt35 : (138998664810295189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (138998664810295189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (4581854900000000 : Int) * 138998664810295189 = (4581854900000000 : Int) * 138998664810295189 := rfl
  have hBridge38 : ((q11EdgeS003G008082F04AtanReduced - ((q11EdgeS003G008082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G008082F04AtanReduced * ((q11EdgeS003G008082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G008082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G008082F04AtanDown_exact : rdn q11EdgeS003G008082F04AtanRatio = q11EdgeS003G008082F04AtanDown := by
  have hBridge1 : q11EdgeS003G008082F04AtanRatio = N3.frac (4581854900000000) (138998664810295189) := rfl
  have hInt2 : 0 < (138998664810295189 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (36243533318 : Int) * 138998664810295189 ≤ (4581854900000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 122993870463392898 rfl
  have hInt4 : (4581854900000000 : Int) * 1099511627776 < ((36243533318 : Int)+1) * 138998664810295189 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16004794346902290 rfl
  have hBridge5 : (rdn q11EdgeS003G008082F04AtanRatio) = N3.frac (36243533318) 1099511627776 := root129_rdn_cert (36243533318 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G008082F04AtanDown = N3.frac (18121766659) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (36243533318 : Int) * 549755813888 = (18121766659 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G008082F04AtanRatio) = q11EdgeS003G008082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G008082F04AtanUp_exact : rup q11EdgeS003G008082F04AtanRatio = q11EdgeS003G008082F04AtanUp := by
  have hBridge1 : q11EdgeS003G008082F04AtanRatio = N3.frac (4581854900000000) (138998664810295189) := rfl
  have hInt2 : 0 < (138998664810295189 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((36243533319 : Int)-1) * 138998664810295189 < (4581854900000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 122993870463392897 rfl
  have hInt4 : (4581854900000000 : Int) * 1099511627776 ≤ (36243533319 : Int) * 138998664810295189 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16004794346902291 rfl
  have hBridge5 : (rup q11EdgeS003G008082F04AtanRatio) = N3.frac (36243533319) 1099511627776 := root129_rup_cert (36243533319 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G008082F04AtanUp = N3.frac (36243533319) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (36243533319 : Int) * 1099511627776 = (36243533319 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G008082F04AtanRatio) = q11EdgeS003G008082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G008082F04AtanH0 : Rat := ((8734626189080500411819537843465042382223991210636949857028478215550596954437463050061419548711830822304972883725041608717 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS003G008082F04AtanH1 : Rat := ((9630694831096031041049618221909210054952018727186368249407683234119100813334159951671937597112603 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS003G008082F04AtanH2 : Rat := ((19116804808139864155346155444039408570827956862360016240635935744382219517 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS003G008082F04AtanH3 : Rat := ((9035405745509513498134919874988816317573405597679 : Rat) / (693 * 2 ^ 156))
def q11EdgeS003G008082F04AtanH4 : Rat := ((3321590418098641034241455 : Rat) / (99 * 2 ^ 78))
def q11EdgeS003G008082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G008082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G008082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G008082F04AtanP1 : Rat := ((328398426843244022281 : Rat) / (1 * 2 ^ 78))
def q11EdgeS003G008082F04AtanP2 : Rat := ((107845526753117496013039140524639624442961 : Rat) / (1 * 2 ^ 156))
def q11EdgeS003G008082F04AtanP3 : Rat := ((35416301327804772048055320618914572563383824682661677697614041 : Rat) / (1 * 2 ^ 234))
def q11EdgeS003G008082F04AtanP4 : Rat := ((11630657640657381561844180737885378240974631796319665591877116522731161169542447521 : Rat) / (1 * 2 ^ 312))
def q11EdgeS003G008082F04AtanP5 : Rat := ((3819489672344240240872226560803929704338326698097455774830354597638802846938007418306655581973397215401 : Rat) / (1 * 2 ^ 390))
def q11EdgeS003G008082F04AtanP6 : Rat := ((1254314399741866059636595976859480430431980760006407371631647024586905822785226013601788638512498386266639742278864200349681 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS003G008082F04AtanH6_exact : hsum (-q11EdgeS003G008082F04AtanDown ^ 2) 6 0 = q11EdgeS003G008082F04AtanH6 := by
  have hBridge1 : q11EdgeS003G008082F04AtanDown = N3.frac (18121766659) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18121766659 : Int) * (18121766659 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (328398426843244022281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G008082F04AtanDown * q11EdgeS003G008082F04AtanDown) = N3.frac (328398426843244022281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082F04AtanDown ^ 2) = (q11EdgeS003G008082F04AtanDown * q11EdgeS003G008082F04AtanDown) := pow_two q11EdgeS003G008082F04AtanDown
  have hBridge8 : (q11EdgeS003G008082F04AtanDown ^ 2) = N3.frac (328398426843244022281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G008082F04AtanDown ^ 2)) = N3.frac (-328398426843244022281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (328398426843244022281) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G008082F04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G008082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G008082F04AtanH5_exact : hsum (-q11EdgeS003G008082F04AtanDown ^ 2) 5 1 = q11EdgeS003G008082F04AtanH5 := by
  have hBridge1 : q11EdgeS003G008082F04AtanDown = N3.frac (18121766659) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18121766659 : Int) * (18121766659 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (328398426843244022281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G008082F04AtanDown * q11EdgeS003G008082F04AtanDown) = N3.frac (328398426843244022281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082F04AtanDown ^ 2) = (q11EdgeS003G008082F04AtanDown * q11EdgeS003G008082F04AtanDown) := pow_two q11EdgeS003G008082F04AtanDown
  have hBridge8 : (q11EdgeS003G008082F04AtanDown ^ 2) = N3.frac (328398426843244022281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G008082F04AtanDown ^ 2)) = N3.frac (-328398426843244022281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (328398426843244022281) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G008082F04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G008082F04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-328398426843244022281 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G008082F04AtanDown ^ 2)) * q11EdgeS003G008082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G008082F04AtanDown ^ 2)) * q11EdgeS003G008082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G008082F04AtanDown ^ 2)) * q11EdgeS003G008082F04AtanH6)) = q11EdgeS003G008082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G008082F04AtanDown ^ 2) 5 0 q11EdgeS003G008082F04AtanH6 q11EdgeS003G008082F04AtanH5 q11EdgeS003G008082F04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_939538e39cf8713a : q11EdgeS003G008082F04AtanH4 = N3.frac (3321590418098641034241455) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G008082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G008082F04AtanH4_exact : hsum (-q11EdgeS003G008082F04AtanDown ^ 2) 4 2 = q11EdgeS003G008082F04AtanH4 := by
  have hBridge1 : q11EdgeS003G008082F04AtanDown = N3.frac (18121766659) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18121766659 : Int) * (18121766659 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (328398426843244022281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G008082F04AtanDown * q11EdgeS003G008082F04AtanDown) = N3.frac (328398426843244022281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082F04AtanDown ^ 2) = (q11EdgeS003G008082F04AtanDown * q11EdgeS003G008082F04AtanDown) := pow_two q11EdgeS003G008082F04AtanDown
  have hBridge8 : (q11EdgeS003G008082F04AtanDown ^ 2) = N3.frac (328398426843244022281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G008082F04AtanDown ^ 2)) = N3.frac (-328398426843244022281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (328398426843244022281) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G008082F04AtanH4 = N3.frac (3321590418098641034241455) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_939538e39cf8713a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G008082F04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-328398426843244022281 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-328398426843244022281 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G008082F04AtanDown ^ 2)) * q11EdgeS003G008082F04AtanH5) = N3.frac (-328398426843244022281) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-328398426843244022281 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3321590418098641034241455 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G008082F04AtanDown ^ 2)) * q11EdgeS003G008082F04AtanH5)) = N3.frac (3321590418098641034241455) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3321590418098641034241455 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3321590418098641034241455 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G008082F04AtanDown ^ 2)) * q11EdgeS003G008082F04AtanH5)) = q11EdgeS003G008082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G008082F04AtanDown ^ 2) 4 1 q11EdgeS003G008082F04AtanH5 q11EdgeS003G008082F04AtanH4 q11EdgeS003G008082F04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_23f3687d57495e42 : q11EdgeS003G008082F04AtanH3 = N3.frac (9035405745509513498134919874988816317573405597679) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G008082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G008082F04AtanH3_exact : hsum (-q11EdgeS003G008082F04AtanDown ^ 2) 3 3 = q11EdgeS003G008082F04AtanH3 := by
  have hBridge1 : q11EdgeS003G008082F04AtanDown = N3.frac (18121766659) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18121766659 : Int) * (18121766659 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (328398426843244022281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G008082F04AtanDown * q11EdgeS003G008082F04AtanDown) = N3.frac (328398426843244022281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082F04AtanDown ^ 2) = (q11EdgeS003G008082F04AtanDown * q11EdgeS003G008082F04AtanDown) := pow_two q11EdgeS003G008082F04AtanDown
  have hBridge8 : (q11EdgeS003G008082F04AtanDown ^ 2) = N3.frac (328398426843244022281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G008082F04AtanDown ^ 2)) = N3.frac (-328398426843244022281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (328398426843244022281) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G008082F04AtanH3 = N3.frac (9035405745509513498134919874988816317573405597679) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_23f3687d57495e42
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G008082F04AtanH4 = N3.frac (3321590418098641034241455) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_939538e39cf8713a
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-328398426843244022281 : Int) * (3321590418098641034241455 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-1090805067921186892911432491883552363953858855 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G008082F04AtanDown ^ 2)) * q11EdgeS003G008082F04AtanH4) = N3.frac (-1090805067921186892911432491883552363953858855) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-1090805067921186892911432491883552363953858855 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9035405745509513498134919874988816317573405597679 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G008082F04AtanDown ^ 2)) * q11EdgeS003G008082F04AtanH4)) = N3.frac (9035405745509513498134919874988816317573405597679) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9035405745509513498134919874988816317573405597679 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9035405745509513498134919874988816317573405597679 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G008082F04AtanDown ^ 2)) * q11EdgeS003G008082F04AtanH4)) = q11EdgeS003G008082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G008082F04AtanDown ^ 2) 3 2 q11EdgeS003G008082F04AtanH4 q11EdgeS003G008082F04AtanH3 q11EdgeS003G008082F04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_de65657ca5d5b13a : q11EdgeS003G008082F04AtanH2 = N3.frac (19116804808139864155346155444039408570827956862360016240635935744382219517) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G008082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G008082F04AtanH2_exact : hsum (-q11EdgeS003G008082F04AtanDown ^ 2) 2 4 = q11EdgeS003G008082F04AtanH2 := by
  have hBridge1 : q11EdgeS003G008082F04AtanDown = N3.frac (18121766659) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18121766659 : Int) * (18121766659 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (328398426843244022281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G008082F04AtanDown * q11EdgeS003G008082F04AtanDown) = N3.frac (328398426843244022281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082F04AtanDown ^ 2) = (q11EdgeS003G008082F04AtanDown * q11EdgeS003G008082F04AtanDown) := pow_two q11EdgeS003G008082F04AtanDown
  have hBridge8 : (q11EdgeS003G008082F04AtanDown ^ 2) = N3.frac (328398426843244022281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G008082F04AtanDown ^ 2)) = N3.frac (-328398426843244022281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (328398426843244022281) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G008082F04AtanH2 = N3.frac (19116804808139864155346155444039408570827956862360016240635935744382219517) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_de65657ca5d5b13a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G008082F04AtanH3 = N3.frac (9035405745509513498134919874988816317573405597679) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_23f3687d57495e42
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-328398426843244022281 : Int) * (9035405745509513498134919874988816317573405597679 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-2967213032715732684597561238501196673303441699259058054916280797885799 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G008082F04AtanDown ^ 2)) * q11EdgeS003G008082F04AtanH3) = N3.frac (-2967213032715732684597561238501196673303441699259058054916280797885799) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-2967213032715732684597561238501196673303441699259058054916280797885799 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19116804808139864155346155444039408570827956862360016240635935744382219517 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G008082F04AtanDown ^ 2)) * q11EdgeS003G008082F04AtanH3)) = N3.frac (19116804808139864155346155444039408570827956862360016240635935744382219517) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19116804808139864155346155444039408570827956862360016240635935744382219517 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19116804808139864155346155444039408570827956862360016240635935744382219517 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G008082F04AtanDown ^ 2)) * q11EdgeS003G008082F04AtanH3)) = q11EdgeS003G008082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G008082F04AtanDown ^ 2) 2 3 q11EdgeS003G008082F04AtanH3 q11EdgeS003G008082F04AtanH2 q11EdgeS003G008082F04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_28e7a7a9c8cf1fe0 : q11EdgeS003G008082F04AtanH1 = N3.frac (9630694831096031041049618221909210054952018727186368249407683234119100813334159951671937597112603) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G008082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G008082F04AtanH1_exact : hsum (-q11EdgeS003G008082F04AtanDown ^ 2) 1 5 = q11EdgeS003G008082F04AtanH1 := by
  have hBridge1 : q11EdgeS003G008082F04AtanDown = N3.frac (18121766659) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18121766659 : Int) * (18121766659 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (328398426843244022281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G008082F04AtanDown * q11EdgeS003G008082F04AtanDown) = N3.frac (328398426843244022281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082F04AtanDown ^ 2) = (q11EdgeS003G008082F04AtanDown * q11EdgeS003G008082F04AtanDown) := pow_two q11EdgeS003G008082F04AtanDown
  have hBridge8 : (q11EdgeS003G008082F04AtanDown ^ 2) = N3.frac (328398426843244022281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G008082F04AtanDown ^ 2)) = N3.frac (-328398426843244022281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (328398426843244022281) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G008082F04AtanH1 = N3.frac (9630694831096031041049618221909210054952018727186368249407683234119100813334159951671937597112603) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_28e7a7a9c8cf1fe0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G008082F04AtanH2 = N3.frac (19116804808139864155346155444039408570827956862360016240635935744382219517) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_de65657ca5d5b13a
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-328398426843244022281 : Int) * (19116804808139864155346155444039408570827956862360016240635935744382219517 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-6277928625262494756046116472948899603152067039936240001820894922554590090214404876973381058277 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G008082F04AtanDown ^ 2)) * q11EdgeS003G008082F04AtanH2) = N3.frac (-6277928625262494756046116472948899603152067039936240001820894922554590090214404876973381058277) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-6277928625262494756046116472948899603152067039936240001820894922554590090214404876973381058277 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9630694831096031041049618221909210054952018727186368249407683234119100813334159951671937597112603 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G008082F04AtanDown ^ 2)) * q11EdgeS003G008082F04AtanH2)) = N3.frac (9630694831096031041049618221909210054952018727186368249407683234119100813334159951671937597112603) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9630694831096031041049618221909210054952018727186368249407683234119100813334159951671937597112603 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9630694831096031041049618221909210054952018727186368249407683234119100813334159951671937597112603 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G008082F04AtanDown ^ 2)) * q11EdgeS003G008082F04AtanH2)) = q11EdgeS003G008082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G008082F04AtanDown ^ 2) 1 4 q11EdgeS003G008082F04AtanH2 q11EdgeS003G008082F04AtanH1 q11EdgeS003G008082F04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_ae1781cf7945f4ad : q11EdgeS003G008082F04AtanH0 = N3.frac (8734626189080500411819537843465042382223991210636949857028478215550596954437463050061419548711830822304972883725041608717) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G008082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G008082F04AtanH0_exact : hsum (-q11EdgeS003G008082F04AtanDown ^ 2) 0 6 = q11EdgeS003G008082F04AtanH0 := by
  have hBridge1 : q11EdgeS003G008082F04AtanDown = N3.frac (18121766659) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18121766659 : Int) * (18121766659 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (328398426843244022281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G008082F04AtanDown * q11EdgeS003G008082F04AtanDown) = N3.frac (328398426843244022281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082F04AtanDown ^ 2) = (q11EdgeS003G008082F04AtanDown * q11EdgeS003G008082F04AtanDown) := pow_two q11EdgeS003G008082F04AtanDown
  have hBridge8 : (q11EdgeS003G008082F04AtanDown ^ 2) = N3.frac (328398426843244022281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G008082F04AtanDown ^ 2)) = N3.frac (-328398426843244022281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (328398426843244022281) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G008082F04AtanH0 = N3.frac (8734626189080500411819537843465042382223991210636949857028478215550596954437463050061419548711830822304972883725041608717) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_ae1781cf7945f4ad
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G008082F04AtanH1 = N3.frac (9630694831096031041049618221909210054952018727186368249407683234119100813334159951671937597112603) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_28e7a7a9c8cf1fe0
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-328398426843244022281 : Int) * (9630694831096031041049618221909210054952018727186368249407683234119100813334159951671937597112603 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-3162705031939298295462089142805415190491769981467596055735329774934305609758375125808135971448070200304939405397907443 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G008082F04AtanDown ^ 2)) * q11EdgeS003G008082F04AtanH1) = N3.frac (-3162705031939298295462089142805415190491769981467596055735329774934305609758375125808135971448070200304939405397907443) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-3162705031939298295462089142805415190491769981467596055735329774934305609758375125808135971448070200304939405397907443 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8734626189080500411819537843465042382223991210636949857028478215550596954437463050061419548711830822304972883725041608717 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G008082F04AtanDown ^ 2)) * q11EdgeS003G008082F04AtanH1)) = N3.frac (8734626189080500411819537843465042382223991210636949857028478215550596954437463050061419548711830822304972883725041608717) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8734626189080500411819537843465042382223991210636949857028478215550596954437463050061419548711830822304972883725041608717 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8734626189080500411819537843465042382223991210636949857028478215550596954437463050061419548711830822304972883725041608717 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G008082F04AtanDown ^ 2)) * q11EdgeS003G008082F04AtanH1)) = q11EdgeS003G008082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G008082F04AtanDown ^ 2) 0 5 q11EdgeS003G008082F04AtanH1 q11EdgeS003G008082F04AtanH0 q11EdgeS003G008082F04AtanH1_exact hBridge33
theorem q11EdgeS003G008082F04AtanP0_exact : (q11EdgeS003G008082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G008082F04AtanP0 := by
  have hBridge1 : q11EdgeS003G008082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G008082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_af4c169be2e3dd18 : q11EdgeS003G008082F04AtanP1 = N3.frac (328398426843244022281) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G008082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G008082F04AtanP1_exact : (q11EdgeS003G008082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G008082F04AtanP1 := by
  have hBridge1 : q11EdgeS003G008082F04AtanP1 = N3.frac (328398426843244022281) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_af4c169be2e3dd18
  have hBridge2 : q11EdgeS003G008082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G008082F04AtanDown = N3.frac (18121766659) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (18121766659 : Int) * (18121766659 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (328398426843244022281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G008082F04AtanDown * q11EdgeS003G008082F04AtanDown) = N3.frac (328398426843244022281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G008082F04AtanDown ^ 2) = (q11EdgeS003G008082F04AtanDown * q11EdgeS003G008082F04AtanDown) := pow_two q11EdgeS003G008082F04AtanDown
  have hBridge10 : (q11EdgeS003G008082F04AtanDown ^ 2) = N3.frac (328398426843244022281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (328398426843244022281 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (328398426843244022281 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G008082F04AtanP0 * (q11EdgeS003G008082F04AtanDown ^ 2)) = N3.frac (328398426843244022281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (328398426843244022281 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (328398426843244022281 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G008082F04AtanP0 * (q11EdgeS003G008082F04AtanDown ^ 2)) = q11EdgeS003G008082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G008082F04AtanDown ^ 2) 0 q11EdgeS003G008082F04AtanP0 q11EdgeS003G008082F04AtanP1 q11EdgeS003G008082F04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_4d90445e7d4c3c0b : q11EdgeS003G008082F04AtanP2 = N3.frac (107845526753117496013039140524639624442961) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G008082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G008082F04AtanP2_exact : (q11EdgeS003G008082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G008082F04AtanP2 := by
  have hBridge1 : q11EdgeS003G008082F04AtanP2 = N3.frac (107845526753117496013039140524639624442961) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_4d90445e7d4c3c0b
  have hBridge2 : q11EdgeS003G008082F04AtanP1 = N3.frac (328398426843244022281) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_af4c169be2e3dd18
  have hBridge3 : q11EdgeS003G008082F04AtanDown = N3.frac (18121766659) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (18121766659 : Int) * (18121766659 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (328398426843244022281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G008082F04AtanDown * q11EdgeS003G008082F04AtanDown) = N3.frac (328398426843244022281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G008082F04AtanDown ^ 2) = (q11EdgeS003G008082F04AtanDown * q11EdgeS003G008082F04AtanDown) := pow_two q11EdgeS003G008082F04AtanDown
  have hBridge10 : (q11EdgeS003G008082F04AtanDown ^ 2) = N3.frac (328398426843244022281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (328398426843244022281 : Int) * (328398426843244022281 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (107845526753117496013039140524639624442961 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G008082F04AtanP1 * (q11EdgeS003G008082F04AtanDown ^ 2)) = N3.frac (107845526753117496013039140524639624442961) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (107845526753117496013039140524639624442961 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (107845526753117496013039140524639624442961 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G008082F04AtanP1 * (q11EdgeS003G008082F04AtanDown ^ 2)) = q11EdgeS003G008082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G008082F04AtanDown ^ 2) 1 q11EdgeS003G008082F04AtanP1 q11EdgeS003G008082F04AtanP2 q11EdgeS003G008082F04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_2b3edd4c3e28169a : q11EdgeS003G008082F04AtanP3 = N3.frac (35416301327804772048055320618914572563383824682661677697614041) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G008082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G008082F04AtanP3_exact : (q11EdgeS003G008082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G008082F04AtanP3 := by
  have hBridge1 : q11EdgeS003G008082F04AtanP3 = N3.frac (35416301327804772048055320618914572563383824682661677697614041) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_2b3edd4c3e28169a
  have hBridge2 : q11EdgeS003G008082F04AtanP2 = N3.frac (107845526753117496013039140524639624442961) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_4d90445e7d4c3c0b
  have hBridge3 : q11EdgeS003G008082F04AtanDown = N3.frac (18121766659) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (18121766659 : Int) * (18121766659 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (328398426843244022281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G008082F04AtanDown * q11EdgeS003G008082F04AtanDown) = N3.frac (328398426843244022281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G008082F04AtanDown ^ 2) = (q11EdgeS003G008082F04AtanDown * q11EdgeS003G008082F04AtanDown) := pow_two q11EdgeS003G008082F04AtanDown
  have hBridge10 : (q11EdgeS003G008082F04AtanDown ^ 2) = N3.frac (328398426843244022281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (107845526753117496013039140524639624442961 : Int) * (328398426843244022281 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (35416301327804772048055320618914572563383824682661677697614041 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G008082F04AtanP2 * (q11EdgeS003G008082F04AtanDown ^ 2)) = N3.frac (35416301327804772048055320618914572563383824682661677697614041) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (35416301327804772048055320618914572563383824682661677697614041 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (35416301327804772048055320618914572563383824682661677697614041 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G008082F04AtanP2 * (q11EdgeS003G008082F04AtanDown ^ 2)) = q11EdgeS003G008082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G008082F04AtanDown ^ 2) 2 q11EdgeS003G008082F04AtanP2 q11EdgeS003G008082F04AtanP3 q11EdgeS003G008082F04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_92e8aee2200890f9 : q11EdgeS003G008082F04AtanP4 = N3.frac (11630657640657381561844180737885378240974631796319665591877116522731161169542447521) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G008082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G008082F04AtanP4_exact : (q11EdgeS003G008082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G008082F04AtanP4 := by
  have hBridge1 : q11EdgeS003G008082F04AtanP4 = N3.frac (11630657640657381561844180737885378240974631796319665591877116522731161169542447521) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_92e8aee2200890f9
  have hBridge2 : q11EdgeS003G008082F04AtanP3 = N3.frac (35416301327804772048055320618914572563383824682661677697614041) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_2b3edd4c3e28169a
  have hBridge3 : q11EdgeS003G008082F04AtanDown = N3.frac (18121766659) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (18121766659 : Int) * (18121766659 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (328398426843244022281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G008082F04AtanDown * q11EdgeS003G008082F04AtanDown) = N3.frac (328398426843244022281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G008082F04AtanDown ^ 2) = (q11EdgeS003G008082F04AtanDown * q11EdgeS003G008082F04AtanDown) := pow_two q11EdgeS003G008082F04AtanDown
  have hBridge10 : (q11EdgeS003G008082F04AtanDown ^ 2) = N3.frac (328398426843244022281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (35416301327804772048055320618914572563383824682661677697614041 : Int) * (328398426843244022281 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (11630657640657381561844180737885378240974631796319665591877116522731161169542447521 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G008082F04AtanP3 * (q11EdgeS003G008082F04AtanDown ^ 2)) = N3.frac (11630657640657381561844180737885378240974631796319665591877116522731161169542447521) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11630657640657381561844180737885378240974631796319665591877116522731161169542447521 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (11630657640657381561844180737885378240974631796319665591877116522731161169542447521 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G008082F04AtanP3 * (q11EdgeS003G008082F04AtanDown ^ 2)) = q11EdgeS003G008082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G008082F04AtanDown ^ 2) 3 q11EdgeS003G008082F04AtanP3 q11EdgeS003G008082F04AtanP4 q11EdgeS003G008082F04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_5157791272665390 : q11EdgeS003G008082F04AtanP5 = N3.frac (3819489672344240240872226560803929704338326698097455774830354597638802846938007418306655581973397215401) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G008082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G008082F04AtanP5_exact : (q11EdgeS003G008082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G008082F04AtanP5 := by
  have hBridge1 : q11EdgeS003G008082F04AtanP5 = N3.frac (3819489672344240240872226560803929704338326698097455774830354597638802846938007418306655581973397215401) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_5157791272665390
  have hBridge2 : q11EdgeS003G008082F04AtanP4 = N3.frac (11630657640657381561844180737885378240974631796319665591877116522731161169542447521) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_92e8aee2200890f9
  have hBridge3 : q11EdgeS003G008082F04AtanDown = N3.frac (18121766659) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (18121766659 : Int) * (18121766659 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (328398426843244022281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G008082F04AtanDown * q11EdgeS003G008082F04AtanDown) = N3.frac (328398426843244022281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G008082F04AtanDown ^ 2) = (q11EdgeS003G008082F04AtanDown * q11EdgeS003G008082F04AtanDown) := pow_two q11EdgeS003G008082F04AtanDown
  have hBridge10 : (q11EdgeS003G008082F04AtanDown ^ 2) = N3.frac (328398426843244022281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11630657640657381561844180737885378240974631796319665591877116522731161169542447521 : Int) * (328398426843244022281 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (3819489672344240240872226560803929704338326698097455774830354597638802846938007418306655581973397215401 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G008082F04AtanP4 * (q11EdgeS003G008082F04AtanDown ^ 2)) = N3.frac (3819489672344240240872226560803929704338326698097455774830354597638802846938007418306655581973397215401) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3819489672344240240872226560803929704338326698097455774830354597638802846938007418306655581973397215401 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (3819489672344240240872226560803929704338326698097455774830354597638802846938007418306655581973397215401 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G008082F04AtanP4 * (q11EdgeS003G008082F04AtanDown ^ 2)) = q11EdgeS003G008082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G008082F04AtanDown ^ 2) 4 q11EdgeS003G008082F04AtanP4 q11EdgeS003G008082F04AtanP5 q11EdgeS003G008082F04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_b66ee3d144dd176f : q11EdgeS003G008082F04AtanP6 = N3.frac (1254314399741866059636595976859480430431980760006407371631647024586905822785226013601788638512498386266639742278864200349681) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G008082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G008082F04AtanP6_exact : (q11EdgeS003G008082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G008082F04AtanP6 := by
  have hBridge1 : q11EdgeS003G008082F04AtanP6 = N3.frac (1254314399741866059636595976859480430431980760006407371631647024586905822785226013601788638512498386266639742278864200349681) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_b66ee3d144dd176f
  have hBridge2 : q11EdgeS003G008082F04AtanP5 = N3.frac (3819489672344240240872226560803929704338326698097455774830354597638802846938007418306655581973397215401) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_5157791272665390
  have hBridge3 : q11EdgeS003G008082F04AtanDown = N3.frac (18121766659) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (18121766659 : Int) * (18121766659 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (328398426843244022281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G008082F04AtanDown * q11EdgeS003G008082F04AtanDown) = N3.frac (328398426843244022281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G008082F04AtanDown ^ 2) = (q11EdgeS003G008082F04AtanDown * q11EdgeS003G008082F04AtanDown) := pow_two q11EdgeS003G008082F04AtanDown
  have hBridge10 : (q11EdgeS003G008082F04AtanDown ^ 2) = N3.frac (328398426843244022281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3819489672344240240872226560803929704338326698097455774830354597638802846938007418306655581973397215401 : Int) * (328398426843244022281 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (1254314399741866059636595976859480430431980760006407371631647024586905822785226013601788638512498386266639742278864200349681 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G008082F04AtanP5 * (q11EdgeS003G008082F04AtanDown ^ 2)) = N3.frac (1254314399741866059636595976859480430431980760006407371631647024586905822785226013601788638512498386266639742278864200349681) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1254314399741866059636595976859480430431980760006407371631647024586905822785226013601788638512498386266639742278864200349681 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (1254314399741866059636595976859480430431980760006407371631647024586905822785226013601788638512498386266639742278864200349681 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G008082F04AtanP5 * (q11EdgeS003G008082F04AtanDown ^ 2)) = q11EdgeS003G008082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G008082F04AtanDown ^ 2) 5 q11EdgeS003G008082F04AtanP5 q11EdgeS003G008082F04AtanP6 q11EdgeS003G008082F04AtanP5_exact hBridge19
def q11EdgeS003G008082F04AtanSeries : QI := ⟨((621910474644218128037450230437388495430079730024414393526026868110101240677291337347076038577059469868225684389665701651035781659303776212603980819283048981 : Rat) / (45045 * 2 ^ 507)), ((621910474661383553420677891846567548333401217322557583275943475755917731047852843813812513406989820219589158232124202355027313387890653939717489933643679211 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS003G008082F04AtanShifted : QI := ⟨((621910474644218128037450230437388495430079730024414393526026868110101240677291337347076038577059469868225684389665701651035781659303776212603980819283048981 : Rat) / (45045 * 2 ^ 507)), ((621910474661383553420677891846567548333401217322557583275943475755917731047852843813812513406989820219589158232124202355027313387890653939717489933643679211 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS003G008082F04AtanPositive : QI := ⟨((553601206546174097384352149044440125971532302561002891746910436675739902998133950644020139687516517442385810452368312043954202316294983447673327220897358880856718011038721 : Rat) / (859165191650390625 * 2 ^ 507)), ((553601206546501501892515516975159412845265016840750791378207352452236462075847295535745799950954197346545018572334886264032918856974218553230273623635370261038141149774847 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS003G008082F04AtanValue : QI := ⟨((1690878411465 : Rat) / 1099511627776), ((1690878411467 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_4457b21bd5dcd0b4 : q11EdgeS003G008082F04AtanSeries.lo = N3.frac (621910474644218128037450230437388495430079730024414393526026868110101240677291337347076038577059469868225684389665701651035781659303776212603980819283048981) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G008082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b0be9c65ceace31f : q11EdgeS003G008082F04AtanSeries.hi = N3.frac (621910474661383553420677891846567548333401217322557583275943475755917731047852843813812513406989820219589158232124202355027313387890653939717489933643679211) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G008082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G008082F04AtanSeries_exact : atser q11EdgeS003G008082F04AtanRatio = q11EdgeS003G008082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G008082F04AtanRatio q11EdgeS003G008082F04AtanDown q11EdgeS003G008082F04AtanUp q11EdgeS003G008082F04AtanH0 q11EdgeS003G008082F04AtanP6 q11EdgeS003G008082F04AtanSeries
    q11EdgeS003G008082F04AtanDown_exact q11EdgeS003G008082F04AtanUp_exact q11EdgeS003G008082F04AtanH0_exact q11EdgeS003G008082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G008082F04AtanDown = N3.frac (18121766659) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G008082F04AtanUp = N3.frac (36243533319) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G008082F04AtanH0 = N3.frac (8734626189080500411819537843465042382223991210636949857028478215550596954437463050061419548711830822304972883725041608717) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_ae1781cf7945f4ad
  have hBridge7 : q11EdgeS003G008082F04AtanP6 = N3.frac (1254314399741866059636595976859480430431980760006407371631647024586905822785226013601788638512498386266639742278864200349681) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_b66ee3d144dd176f
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (18121766659 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18121766659 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G008082F04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (18121766659 : Int) * (8734626189080500411819537843465042382223991210636949857028478215550596954437463050061419548711830822304972883725041608717 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (158286857652107242229947070416493566074208658190829724072553493340072623216471760001147480680056882194494811134187542748235454366503 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G008082F04AtanDown * q11EdgeS003G008082F04AtanH0) = N3.frac (158286857652107242229947070416493566074208658190829724072553493340072623216471760001147480680056882194494811134187542748235454366503) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (18121766659 : Int) * (1254314399741866059636595976859480430431980760006407371631647024586905822785226013601788638512498386266639742278864200349681 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (22730392869145746565966170629705667992265237904013593733606203479415543187322271291068373852160796611038095565593473946285545287085779 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G008082F04AtanDown * q11EdgeS003G008082F04AtanP6) = N3.frac (22730392869145746565966170629705667992265237904013593733606203479415543187322271291068373852160796611038095565593473946285545287085779) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (22730392869145746565966170629705667992265237904013593733606203479415543187322271291068373852160796611038095565593473946285545287085779 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (22730392869145746565966170629705667992265237904013593733606203479415543187322271291068373852160796611038095565593473946285545287085779 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G008082F04AtanDown * q11EdgeS003G008082F04AtanP6) / (13 : Rat)) = N3.frac (22730392869145746565966170629705667992265237904013593733606203479415543187322271291068373852160796611038095565593473946285545287085779) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((158286857652107242229947070416493566074208658190829724072553493340072623216471760001147480680056882194494811134187542748235454366503 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (22730392869145746565966170629705667992265237904013593733606203479415543187322271291068373852160796611038095565593473946285545287085779 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (621910474644218128037450230437388495430079730024414393526026868110101240677291337347076038577059469868225684389665701651035781659303776212603980819283048981 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G008082F04AtanDown * q11EdgeS003G008082F04AtanH0) - ((q11EdgeS003G008082F04AtanDown * q11EdgeS003G008082F04AtanP6) / (13 : Rat))) = N3.frac (621910474644218128037450230437388495430079730024414393526026868110101240677291337347076038577059469868225684389665701651035781659303776212603980819283048981) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((158286857652107242229947070416493566074208658190829724072553493340072623216471760001147480680056882194494811134187542748235454366503 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (22730392869145746565966170629705667992265237904013593733606203479415543187322271291068373852160796611038095565593473946285545287085779 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (621910474644218128194971853020568519132225292488274672712424966784915445251182327459425752865202809915329515185140022165529783928866550660362809658787497451 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G008082F04AtanDown * q11EdgeS003G008082F04AtanH0) + ((q11EdgeS003G008082F04AtanDown * q11EdgeS003G008082F04AtanP6) / (13 : Rat))) = N3.frac (621910474644218128194971853020568519132225292488274672712424966784915445251182327459425752865202809915329515185140022165529783928866550660362809658787497451) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((36243533319 : Int) * 549755813888 - (18121766659 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS003G008082F04AtanUp - q11EdgeS003G008082F04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((621910474644218128194971853020568519132225292488274672712424966784915445251182327459425752865202809915329515185140022165529783928866550660362809658787497451 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (621910474661383553420677891846567548333401217322557583275943475755917731047852843813812513406989820219589158232124202355027313387890653939717489933643679211 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G008082F04AtanDown * q11EdgeS003G008082F04AtanH0) + ((q11EdgeS003G008082F04AtanDown * q11EdgeS003G008082F04AtanP6) / (13 : Rat))) + (q11EdgeS003G008082F04AtanUp - q11EdgeS003G008082F04AtanDown)) = N3.frac (621910474661383553420677891846567548333401217322557583275943475755917731047852843813812513406989820219589158232124202355027313387890653939717489933643679211) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G008082F04AtanSeries.lo = N3.frac (621910474644218128037450230437388495430079730024414393526026868110101240677291337347076038577059469868225684389665701651035781659303776212603980819283048981) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4457b21bd5dcd0b4
  have hBridge52 : q11EdgeS003G008082F04AtanSeries.hi = N3.frac (621910474661383553420677891846567548333401217322557583275943475755917731047852843813812513406989820219589158232124202355027313387890653939717489933643679211) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b0be9c65ceace31f
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (621910474644218128037450230437388495430079730024414393526026868110101240677291337347076038577059469868225684389665701651035781659303776212603980819283048981 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (621910474644218128037450230437388495430079730024414393526026868110101240677291337347076038577059469868225684389665701651035781659303776212603980819283048981 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G008082F04AtanDown * q11EdgeS003G008082F04AtanH0) - ((q11EdgeS003G008082F04AtanDown * q11EdgeS003G008082F04AtanP6) / (13 : Rat))) = q11EdgeS003G008082F04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (621910474661383553420677891846567548333401217322557583275943475755917731047852843813812513406989820219589158232124202355027313387890653939717489933643679211 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (621910474661383553420677891846567548333401217322557583275943475755917731047852843813812513406989820219589158232124202355027313387890653939717489933643679211 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G008082F04AtanDown * q11EdgeS003G008082F04AtanH0) + ((q11EdgeS003G008082F04AtanDown * q11EdgeS003G008082F04AtanP6) / (13 : Rat))) + (q11EdgeS003G008082F04AtanUp - q11EdgeS003G008082F04AtanDown)) = q11EdgeS003G008082F04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_2fde661deabab6e3 : q11EdgeS003G008082F04AtanShifted.lo = N3.frac (621910474644218128037450230437388495430079730024414393526026868110101240677291337347076038577059469868225684389665701651035781659303776212603980819283048981) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G008082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a344b1cac5b286de : q11EdgeS003G008082F04AtanShifted.hi = N3.frac (621910474661383553420677891846567548333401217322557583275943475755917731047852843813812513406989820219589158232124202355027313387890653939717489933643679211) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G008082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G008082F04AtanShifted_exact : atanS q11EdgeS003G008082F04AtanReduced = q11EdgeS003G008082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G008082F04AtanReduced q11EdgeS003G008082F04AtanRatio q11EdgeS003G008082F04AtanIndex q11EdgeS003G008082F04AtanSeries q11EdgeS003G008082F04AtanShifted
    q11EdgeS003G008082F04AtanIndex_exact q11EdgeS003G008082F04AtanRatio_exact q11EdgeS003G008082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G008082F04AtanSeries.lo = N3.frac (621910474644218128037450230437388495430079730024414393526026868110101240677291337347076038577059469868225684389665701651035781659303776212603980819283048981) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4457b21bd5dcd0b4
  have hBridge5 : q11EdgeS003G008082F04AtanSeries.hi = N3.frac (621910474661383553420677891846567548333401217322557583275943475755917731047852843813812513406989820219589158232124202355027313387890653939717489933643679211) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b0be9c65ceace31f
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (621910474644218128037450230437388495430079730024414393526026868110101240677291337347076038577059469868225684389665701651035781659303776212603980819283048981 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (621910474644218128037450230437388495430079730024414393526026868110101240677291337347076038577059469868225684389665701651035781659303776212603980819283048981 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS003G008082F04AtanSeries.lo) = N3.frac (621910474644218128037450230437388495430079730024414393526026868110101240677291337347076038577059469868225684389665701651035781659303776212603980819283048981) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (621910474661383553420677891846567548333401217322557583275943475755917731047852843813812513406989820219589158232124202355027313387890653939717489933643679211 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (621910474661383553420677891846567548333401217322557583275943475755917731047852843813812513406989820219589158232124202355027313387890653939717489933643679211 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS003G008082F04AtanSeries.hi) = N3.frac (621910474661383553420677891846567548333401217322557583275943475755917731047852843813812513406989820219589158232124202355027313387890653939717489933643679211) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS003G008082F04AtanShifted.lo = N3.frac (621910474644218128037450230437388495430079730024414393526026868110101240677291337347076038577059469868225684389665701651035781659303776212603980819283048981) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2fde661deabab6e3
  have hBridge17 : q11EdgeS003G008082F04AtanShifted.hi = N3.frac (621910474661383553420677891846567548333401217322557583275943475755917731047852843813812513406989820219589158232124202355027313387890653939717489933643679211) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a344b1cac5b286de
  have hInt18 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (621910474644218128037450230437388495430079730024414393526026868110101240677291337347076038577059469868225684389665701651035781659303776212603980819283048981 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (621910474644218128037450230437388495430079730024414393526026868110101240677291337347076038577059469868225684389665701651035781659303776212603980819283048981 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS003G008082F04AtanSeries.lo) = q11EdgeS003G008082F04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (621910474661383553420677891846567548333401217322557583275943475755917731047852843813812513406989820219589158232124202355027313387890653939717489933643679211 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (621910474661383553420677891846567548333401217322557583275943475755917731047852843813812513406989820219589158232124202355027313387890653939717489933643679211 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS003G008082F04AtanSeries.hi) = q11EdgeS003G008082F04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS003G008082F04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_f7c6c707251050c0 : q11EdgeS003G008082F04AtanPositive.lo = N3.frac (553601206546174097384352149044440125971532302561002891746910436675739902998133950644020139687516517442385810452368312043954202316294983447673327220897358880856718011038721) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G008082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_02ea3871e5e11ea1 : q11EdgeS003G008082F04AtanPositive.hi = N3.frac (553601206546501501892515516975159412845265016840750791378207352452236462075847295535745799950954197346545018572334886264032918856974218553230273623635370261038141149774847) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G008082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G008082F04AtanPositive_exact : atanP q11EdgeS003G008082F04AtanMagnitude = q11EdgeS003G008082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G008082F04AtanMagnitude q11EdgeS003G008082F04AtanReduced q11EdgeS003G008082F04AtanShifted q11EdgeS003G008082F04AtanPositive
    q11EdgeS003G008082F04AtanReduced_exact q11EdgeS003G008082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G008082F04AtanMagnitude = N3.frac (138998664810295189) (4581854900000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (4581854900000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4581854899999999 rfl
  have hInt7 : (1 : Int) * 4581854900000000 < (138998664810295189 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 134416809910295188 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G008082F04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G008082F04AtanShifted.lo = N3.frac (621910474644218128037450230437388495430079730024414393526026868110101240677291337347076038577059469868225684389665701651035781659303776212603980819283048981) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2fde661deabab6e3
  have hBridge24 : q11EdgeS003G008082F04AtanShifted.hi = N3.frac (621910474661383553420677891846567548333401217322557583275943475755917731047852843813812513406989820219589158232124202355027313387890653939717489933643679211) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a344b1cac5b286de
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (621910474661383553420677891846567548333401217322557583275943475755917731047852843813812513406989820219589158232124202355027313387890653939717489933643679211 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (553601206546174097384352149044440125971532302561002891746910436675739902998133950644020139687516517442385810452368312043954202316294983447673327220897358880856718011038721 : Int) * 100000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G008082F04AtanShifted.hi) = N3.frac (553601206546174097384352149044440125971532302561002891746910436675739902998133950644020139687516517442385810452368312043954202316294983447673327220897358880856718011038721) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (621910474644218128037450230437388495430079730024414393526026868110101240677291337347076038577059469868225684389665701651035781659303776212603980819283048981 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (553601206546501501892515516975159412845265016840750791378207352452236462075847295535745799950954197346545018572334886264032918856974218553230273623635370261038141149774847 : Int) * 200000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G008082F04AtanShifted.lo) = N3.frac (553601206546501501892515516975159412845265016840750791378207352452236462075847295535745799950954197346545018572334886264032918856974218553230273623635370261038141149774847) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G008082F04AtanPositive.lo = N3.frac (553601206546174097384352149044440125971532302561002891746910436675739902998133950644020139687516517442385810452368312043954202316294983447673327220897358880856718011038721) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f7c6c707251050c0
  have hBridge46 : q11EdgeS003G008082F04AtanPositive.hi = N3.frac (553601206546501501892515516975159412845265016840750791378207352452236462075847295535745799950954197346545018572334886264032918856974218553230273623635370261038141149774847) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_02ea3871e5e11ea1
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (553601206546174097384352149044440125971532302561002891746910436675739902998133950644020139687516517442385810452368312043954202316294983447673327220897358880856718011038721 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (553601206546174097384352149044440125971532302561002891746910436675739902998133950644020139687516517442385810452368312043954202316294983447673327220897358880856718011038721 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G008082F04AtanShifted.hi) = q11EdgeS003G008082F04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (553601206546501501892515516975159412845265016840750791378207352452236462075847295535745799950954197346545018572334886264032918856974218553230273623635370261038141149774847 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (553601206546501501892515516975159412845265016840750791378207352452236462075847295535745799950954197346545018572334886264032918856974218553230273623635370261038141149774847 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G008082F04AtanShifted.lo) = q11EdgeS003G008082F04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G008082F04AtanValue_exact : atanI q11EdgeS003G008082F04AtanArgument = q11EdgeS003G008082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G008082F04AtanArgument q11EdgeS003G008082F04AtanMagnitude q11EdgeS003G008082F04AtanPositive q11EdgeS003G008082F04AtanValue
    q11EdgeS003G008082F04AtanMagnitude_exact q11EdgeS003G008082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G008082F04AtanArgument = N3.frac (138998664810295189) (4581854900000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (4581854900000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4581854899999999 rfl
  have hInt7 : (0 : Int) * 4581854900000000 ≤ (138998664810295189 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 138998664810295189 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G008082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G008082F04AtanPositive.lo = N3.frac (553601206546174097384352149044440125971532302561002891746910436675739902998133950644020139687516517442385810452368312043954202316294983447673327220897358880856718011038721) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f7c6c707251050c0
  have hBridge10 : q11EdgeS003G008082F04AtanPositive.hi = N3.frac (553601206546501501892515516975159412845265016840750791378207352452236462075847295535745799950954197346545018572334886264032918856974218553230273623635370261038141149774847) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_02ea3871e5e11ea1
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1690878411465 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (553601206546174097384352149044440125971532302561002891746910436675739902998133950644020139687516517442385810452368312043954202316294983447673327220897358880856718011038721 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 104574563791560549432490097204088767176276302767768639936555584098698472215866014658397344698240257065693379786954931106795009492074207953563332486851665742201263275114496 rfl
  have hInt13 : (553601206546174097384352149044440125971532302561002891746910436675739902998133950644020139687516517442385810452368312043954202316294983447673327220897358880856718011038721 : Int) * 1099511627776 < ((1690878411465 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 255410494637838157927725063668956164004384441773271041318998272531893194920483021778899777637746932286996294740696297893718152912978056524188580416623534257798736724885503 rfl
  have hBridge14 : (rdn q11EdgeS003G008082F04AtanPositive.lo) = N3.frac (1690878411465) 1099511627776 := root129_rdn_cert (1690878411465 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1690878411467 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (553601206546501501892515516975159412845265016840750791378207352452236462075847295535745799950954197346545018572334886264032918856974218553230273623635370261038141149774847 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 104574569074067195711834841386810690863948112751071058065108401467655930898492168101824631317187660356608412688370988601403358680543265814269975475865407210190240871350271 rfl
  have hInt17 : (553601206546501501892515516975159412845265016840750791378207352452236462075847295535745799950954197346545018572334886264032918856974218553230273623635370261038141149774847 : Int) * 1099511627776 ≤ (1690878411467 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 255410489355331511648380319486234240316712631789968623190445455162935736237856868335472491018799528996081261839280240399109803724508998663481937427609792789809759128649728 rfl
  have hBridge18 : (rup q11EdgeS003G008082F04AtanPositive.hi) = N3.frac (1690878411467) 1099511627776 := root129_rup_cert (1690878411467 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G008082F04AtanValue.lo = N3.frac (1690878411465) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G008082F04AtanValue.hi = N3.frac (1690878411467) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1690878411465 : Int) * 1099511627776 = (1690878411465 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G008082F04AtanPositive.lo) = q11EdgeS003G008082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1690878411467 : Int) * 1099511627776 = (1690878411467 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G008082F04AtanPositive.hi) = q11EdgeS003G008082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G008082F04 : EV := ⟨⟨((3707282950699 : Rat) / 549755813888), ((7414565901681 : Rat) / 1099511627776)⟩, ⟨((2121306141199 : Rat) / 1099511627776), ((265163267655 : Rat) / 137438953472)⟩, ⟨((1690878411465 : Rat) / 1099511627776), ((1690878411467 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G008082F04AtU_exact : edge q11EdgeS003G008082F04U q11EdgeS003G008082Y = q11EdgeS003G008082F04 := by
  refine q11Edge082_exact q11EdgeS003G008082F04U q11EdgeS003G008082Y q11EdgeS003G008082F04LogArgument q11EdgeS003G008082F04AtanArgument q11EdgeS003G008082F04LogValue q11EdgeS003G008082F04AtanValue q11EdgeS003G008082F04
    q11EdgeS003G008082F04LogArgument_exact q11EdgeS003G008082F04AtanArgument_exact q11EdgeS003G008082F04LogValue_exact q11EdgeS003G008082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G008082F04U = N3.frac (138998664810295189) (20200162032805000) := rfl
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
  have hInt18 : (0 : Int) * 20200162032805000 ≤ (138998664810295189 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 138998664810295189 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G008082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (4040032406561 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4040032406560 rfl
  have hInt22 : (0 : Int) * 4040032406561 ≤ (916370980000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 916370980000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G008082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G008082F04LogValue.lo = N3.frac (2121306141199) (549755813888) := rfl
  have hBridge25 : q11EdgeS003G008082F04LogValue.hi = N3.frac (265163267655) (68719476736) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (2121306141199 : Int) * (1099511627776 : Int) = (2121306141199 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G008082F04LogValue.lo) = N3.frac (2121306141199) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (265163267655 : Int) * (137438953472 : Int) = (265163267655 : Int) * 2 * 68719476736 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G008082F04LogValue.hi) = N3.frac (265163267655) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G008082F04AtanValue.lo = N3.frac (1690878411465) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G008082F04AtanValue.hi = N3.frac (1690878411467) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((2121306141199 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1021794513423 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G008082F04LogValue.lo) - (1 : Rat)) = N3.frac (1021794513423) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (20200162032805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (22210313038028378661191680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (138998664810295189 : Int) * (1021794513423 : Int) * (22210313038028378661191680000 : Int) = (142028073076282245245252821947 : Int) * 20200162032805000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS003G008082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G008082F04LogValue.lo) - (1 : Rat))) = N3.frac (142028073076282245245252821947) (22210313038028378661191680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (4040032406561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (138814456487677366632448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (916370980000 : Int) * (1690878411465 : Int) * (138814456487677366632448 : Int) = (48420997092969540178125 : Int) * 4040032406561 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G008082Y * q11EdgeS003G008082F04AtanValue.lo) = N3.frac (48420997092969540178125) (138814456487677366632448) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (22210313038028378661191680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (138814456487677366632448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (22210313038028378661191680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((142028073076282245245252821947 : Int) * 138814456487677366632448 + (48420997092969540178125 : Int) * 22210313038028378661191680000) * (22210313038028378661191680000 : Int) = (149775432611157371673752821947 : Int) * 22210313038028378661191680000 * 138814456487677366632448 := rfl
  have hBridge57 : ((q11EdgeS003G008082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G008082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G008082Y * q11EdgeS003G008082F04AtanValue.lo)) = N3.frac (149775432611157371673752821947) (22210313038028378661191680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((265163267655 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (127724314183 : Int) * 137438953472 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G008082F04LogValue.hi) - (1 : Rat)) = N3.frac (127724314183) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (20200162032805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2776289129753547332648960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (138998664810295189 : Int) * (127724314183 : Int) * (2776289129753547332648960000 : Int) = (17753509135247648812809365587 : Int) * 20200162032805000 * 137438953472 := rfl
  have hBridge67 : (q11EdgeS003G008082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G008082F04LogValue.hi) - (1 : Rat))) = N3.frac (17753509135247648812809365587) (2776289129753547332648960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (4040032406561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (138814456487677366632448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (916370980000 : Int) * (1690878411467 : Int) * (138814456487677366632448 : Int) = (48420997093026813364375 : Int) * 4040032406561 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G008082Y * q11EdgeS003G008082F04AtanValue.hi) = N3.frac (48420997093026813364375) (138814456487677366632448) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2776289129753547332648960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (138814456487677366632448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2776289129753547332648960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((17753509135247648812809365587 : Int) * 138814456487677366632448 + (48420997093026813364375 : Int) * 2776289129753547332648960000) * (2776289129753547332648960000 : Int) = (18721929077108185080096865587 : Int) * 2776289129753547332648960000 * 138814456487677366632448 := rfl
  have hBridge77 : ((q11EdgeS003G008082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G008082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G008082Y * q11EdgeS003G008082F04AtanValue.hi)) = N3.frac (18721929077108185080096865587) (2776289129753547332648960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (22210313038028378661191680000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (7414565901398 : Int) * 22210313038028378661191680000 ≤ (149775432611157371673752821947 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7598507586641613561498959872 rfl
  have hInt80 : (149775432611157371673752821947 : Int) * 1099511627776 < ((7414565901398 : Int)+1) * 22210313038028378661191680000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14611805451386765099692720127 rfl
  have hBridge81 : (rdn ((q11EdgeS003G008082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G008082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G008082Y * q11EdgeS003G008082F04AtanValue.lo))) = N3.frac (7414565901398) 1099511627776 := root129_rdn_cert (7414565901398 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2776289129753547332648960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((7414565901681 : Int)-1) * 2776289129753547332648960000 < (18721929077108185080096865587 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2552801589486616003594944511 rfl
  have hInt84 : (18721929077108185080096865587 : Int) * 1099511627776 ≤ (7414565901681 : Int) * 2776289129753547332648960000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 223487540266931329054015488 rfl
  have hBridge85 : (rup ((q11EdgeS003G008082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G008082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G008082Y * q11EdgeS003G008082F04AtanValue.hi))) = N3.frac (7414565901681) 1099511627776 := root129_rup_cert (7414565901681 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G008082F04.g.lo = N3.frac (3707282950699) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (7414565901398 : Int) * 549755813888 = (3707282950699 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G008082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G008082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G008082Y * q11EdgeS003G008082F04AtanValue.lo))) = q11EdgeS003G008082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G008082F04.g.hi = N3.frac (7414565901681) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7414565901681 : Int) * 1099511627776 = (7414565901681 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G008082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G008082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G008082Y * q11EdgeS003G008082F04AtanValue.hi))) = q11EdgeS003G008082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G008082F04.l.lo = N3.frac (2121306141199) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2121306141199 : Int) * 1099511627776 = (2121306141199 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G008082F04LogValue.lo) = q11EdgeS003G008082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G008082F04.l.hi = N3.frac (265163267655) (137438953472) := rfl
  have hInt102 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (265163267655 : Int) * 137438953472 = (265163267655 : Int) * 137438953472 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G008082F04LogValue.hi) = q11EdgeS003G008082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G008082F04.a.lo = N3.frac (1690878411465) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1690878411465 : Int) * 1099511627776 = (1690878411465 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G008082F04AtanValue.lo = q11EdgeS003G008082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G008082F04.a.hi = N3.frac (1690878411467) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1690878411467 : Int) * 1099511627776 = (1690878411467 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G008082F04AtanValue.hi = q11EdgeS003G008082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G008082F04_exact : edge (q11EdgeS003G008082X + frequencyEdge 4) q11EdgeS003G008082Y = q11EdgeS003G008082F04 := by
  rw [q11EdgeS003G008082F04U_exact]
  exact q11EdgeS003G008082F04AtU_exact

end Li2Lean.P0.Q11Data
end
