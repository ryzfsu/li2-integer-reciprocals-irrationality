/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G009.Coordinates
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
def q11EdgeS000G009082E2U : Rat := ((507857297579772612889 : Rat) / 1250066367045031805000)
def q11EdgeS000G009082E2LogArgument : Rat := ((258354078981093824199631084722138248926321 : Rat) / 1562665922017164178753632733461558025000000)
def q11EdgeS000G009082E2AtanArgument : Rat := ((507857297579772612889 : Rat) / 20857715025000000000)
theorem q11EdgeS000G009082E2U_exact : q11EdgeS000G009082X - 2 = q11EdgeS000G009082E2U := by
  have hBridge1 : q11EdgeS000G009082X = N3.frac (3007990031669836222889) (1250066367045031805000) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (1250066367045031805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1250066367045031805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007990031669836222889 : Int) * 1 - (2 : Int) * 1250066367045031805000) * (1250066367045031805000 : Int) = (507857297579772612889 : Int) * 1250066367045031805000 * 1 := rfl
  have hBridge7 : (q11EdgeS000G009082X - (2 : Rat)) = N3.frac (507857297579772612889) (1250066367045031805000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G009082E2U = N3.frac (507857297579772612889) (1250066367045031805000) := rfl
  have hInt9 : (1250066367045031805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1250066367045031805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (507857297579772612889 : Int) * 1250066367045031805000 = (507857297579772612889 : Int) * 1250066367045031805000 := rfl
  have hBridge12 : (q11EdgeS000G009082X - (2 : Rat)) = q11EdgeS000G009082E2U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G009082E2LogArgument_exact : q11EdgeS000G009082E2U ^ 2 + q11EdgeS000G009082Y ^ 2 = q11EdgeS000G009082E2LogArgument := by
  have hBridge1 : q11EdgeS000G009082E2U = N3.frac (507857297579772612889) (1250066367045031805000) := rfl
  have hInt2 : (1250066367045031805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1250066367045031805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1562665922017164178753632733461558025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (507857297579772612889 : Int) * (507857297579772612889 : Int) * (1562665922017164178753632733461558025000000 : Int) = (257919034705029713449006084722138248926321 : Int) * 1250066367045031805000 * 1250066367045031805000 := rfl
  have hBridge6 : (q11EdgeS000G009082E2U * q11EdgeS000G009082E2U) = N3.frac (257919034705029713449006084722138248926321) (1562665922017164178753632733461558025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082E2U ^ 2) = (q11EdgeS000G009082E2U * q11EdgeS000G009082E2U) := pow_two q11EdgeS000G009082E2U
  have hBridge8 : (q11EdgeS000G009082E2U ^ 2) = N3.frac (257919034705029713449006084722138248926321) (1562665922017164178753632733461558025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G009082Y = N3.frac (4171543005000000) (250013273409006361) := rfl
  have hInt10 : (250013273409006361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (250013273409006361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (62506636880686567150145309338462321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4171543005000000 : Int) * (4171543005000000 : Int) * (62506636880686567150145309338462321 : Int) = (17401771042564430025000000000000 : Int) * 250013273409006361 * 250013273409006361 := rfl
  have hBridge14 : (q11EdgeS000G009082Y * q11EdgeS000G009082Y) = N3.frac (17401771042564430025000000000000) (62506636880686567150145309338462321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G009082Y ^ 2) = (q11EdgeS000G009082Y * q11EdgeS000G009082Y) := pow_two q11EdgeS000G009082Y
  have hBridge16 : (q11EdgeS000G009082Y ^ 2) = N3.frac (17401771042564430025000000000000) (62506636880686567150145309338462321) := hBridge15.trans hBridge14
  have hInt17 : (1562665922017164178753632733461558025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (62506636880686567150145309338462321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1562665922017164178753632733461558025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((257919034705029713449006084722138248926321 : Int) * 62506636880686567150145309338462321 + (17401771042564430025000000000000 : Int) * 1562665922017164178753632733461558025000000) * (1562665922017164178753632733461558025000000 : Int) = (258354078981093824199631084722138248926321 : Int) * 1562665922017164178753632733461558025000000 * 62506636880686567150145309338462321 := rfl
  have hBridge21 : ((q11EdgeS000G009082E2U ^ 2) + (q11EdgeS000G009082Y ^ 2)) = N3.frac (258354078981093824199631084722138248926321) (1562665922017164178753632733461558025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G009082E2LogArgument = N3.frac (258354078981093824199631084722138248926321) (1562665922017164178753632733461558025000000) := rfl
  have hInt23 : (1562665922017164178753632733461558025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1562665922017164178753632733461558025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (258354078981093824199631084722138248926321 : Int) * 1562665922017164178753632733461558025000000 = (258354078981093824199631084722138248926321 : Int) * 1562665922017164178753632733461558025000000 := rfl
  have hBridge26 : ((q11EdgeS000G009082E2U ^ 2) + (q11EdgeS000G009082Y ^ 2)) = q11EdgeS000G009082E2LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G009082E2AtanArgument_exact : q11EdgeS000G009082E2U / q11EdgeS000G009082Y = q11EdgeS000G009082E2AtanArgument := by
  have hBridge1 : q11EdgeS000G009082E2U = N3.frac (507857297579772612889) (1250066367045031805000) := rfl
  have hBridge2 : q11EdgeS000G009082Y = N3.frac (4171543005000000) (250013273409006361) := rfl
  have hInt3 : (1250066367045031805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250013273409006361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (20857715025000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4171543005000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (507857297579772612889 : Int) * 250013273409006361 * (20857715025000000000 : Int) = (507857297579772612889 : Int) * 1250066367045031805000 * (4171543005000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G009082E2U / q11EdgeS000G009082Y) = N3.frac (507857297579772612889) (20857715025000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G009082E2AtanArgument = N3.frac (507857297579772612889) (20857715025000000000) := rfl
  have hInt10 : (20857715025000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (20857715025000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (507857297579772612889 : Int) * 20857715025000000000 = (507857297579772612889 : Int) * 20857715025000000000 := rfl
  have hBridge13 : (q11EdgeS000G009082E2U / q11EdgeS000G009082Y) = q11EdgeS000G009082E2AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G009082E2LogK : Int := -3
def q11EdgeS000G009082E2LogDown : Rat := ((1454249740373 : Rat) / 1099511627776)
def q11EdgeS000G009082E2LogUp : Rat := ((727124870187 : Rat) / 549755813888)
def q11EdgeS000G009082E2LogY : Rat := ((354738112597 : Rat) / 2553761368149)
theorem q11EdgeS000G009082E2LogK_exact : logRed q11EdgeS000G009082E2LogArgument = q11EdgeS000G009082E2LogK := by
  have hBridge1 : q11EdgeS000G009082E2LogArgument = N3.frac (258354078981093824199631084722138248926321) (1562665922017164178753632733461558025000000) := rfl
  have hInt2 : (1562665922017164178753632733461558025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (238097725639964976276065105257785738408081 : Int) * 258354078981093824199631084722138248926321 + (-39364471796890353348972760426048957398800 : Int) * 1562665922017164178753632733461558025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G009082E2LogArgument.num = (258354078981093824199631084722138248926321 : Int) ∧ q11EdgeS000G009082E2LogArgument.den = (1562665922017164178753632733461558025000000 : Nat) := N3.canonical hInt2 (238097725639964976276065105257785738408081) (-39364471796890353348972760426048957398800) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 137 ≤ 258354078981093824199631084722138248926321 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (258354078981093824199631084722138248926321 : Nat) < 2 ^ (137 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 258354078981093824199631084722138248926321 = 137 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1562665922017164178753632733461558025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1562665922017164178753632733461558025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1562665922017164178753632733461558025000000 = 140 := N3.log2 hInt8 hInt9
  have hInt11 : (-3 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt12 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge13 : ((2 : Rat) ^ 3) = 8 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 8) = N3.frac (1) (8) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-3 : Int) = ((1 : Rat) / 8) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 3 = ((1 : Rat) / 8); rw [hBridge13]
  have hBridge16 : pow2z (-3 : Int) = ((1 : Rat) / 8) := hBridge15
  have hBridge17 : pow2z (-3 : Int) = N3.frac (1) (8) := hBridge16.trans hBridge14
  have hInt18 : (1562665922017164178753632733461558025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (195333240252145522344204091682694753125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (258354078981093824199631084722138248926321 : Int) * 8 * (195333240252145522344204091682694753125000 : Int) = (258354078981093824199631084722138248926321 : Int) * 1562665922017164178753632733461558025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS000G009082E2LogArgument / pow2z (-3 : Int)) = N3.frac (258354078981093824199631084722138248926321) (195333240252145522344204091682694753125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hBridge24 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge25 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4 : Int) * 1 * (3 : Int) = (4 : Int) * 1 * (3 : Int) := rfl
  have hBridge31 : ((4 : Rat) / (3 : Rat)) = N3.frac (4) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge24 hBridge25).trans (N3.div hInt26 hInt29 hInt27 hInt28 hInt30)
  have hBridge32 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge33 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt34 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (2 : Int) * 1 * (3 : Int) = (2 : Int) * 1 * (3 : Int) := rfl
  have hBridge39 : ((2 : Rat) / (3 : Rat)) = N3.frac (2) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge33).trans (N3.div hInt34 hInt37 hInt35 hInt36 hInt38)
  have hInt40 : 0 < (195333240252145522344204091682694753125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 195333240252145522344204091682694753124999 rfl
  have hInt41 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt42 : (258354078981093824199631084722138248926321 : Int) * 3 ≤ (4 : Int) * 195333240252145522344204091682694753125000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6270724065300616777923112564364265721037 rfl
  have hBridge43 : (q11EdgeS000G009082E2LogArgument / pow2z (-3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge23, hBridge31] using N3.le hInt40 hInt41 hInt42
  have hInt44 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt45 : 0 < (195333240252145522344204091682694753125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 195333240252145522344204091682694753124999 rfl
  have hInt46 : (2 : Int) * 195333240252145522344204091682694753125000 ≤ (258354078981093824199631084722138248926321 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 384395756438990427910485070801025240528963 rfl
  have hBridge47 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G009082E2LogArgument / pow2z (-3 : Int)) := by simpa only [hBridge39, hBridge23] using N3.le hInt44 hInt45 hInt46
  have hInt48 : (137 : Int) - 140 = -3 := rfl
  have he : (Nat.log2 q11EdgeS000G009082E2LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G009082E2LogArgument.den : Int) = -3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 258354078981093824199631084722138248926321 : Int) - (Nat.log2 1562665922017164178753632733461558025000000 : Int)) = -3
    rw [hBridge7, hBridge10]
    exact hInt48
  exact root129_logRed_middle q11EdgeS000G009082E2LogArgument (-3) he hBridge43 hBridge47
theorem q11EdgeS000G009082E2LogDown_exact : rdn (q11EdgeS000G009082E2LogArgument / pow2z q11EdgeS000G009082E2LogK) = q11EdgeS000G009082E2LogDown := by
  have hInt1 : (-3 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt2 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge3 : ((2 : Rat) ^ 3) = 8 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 8) = N3.frac (1) (8) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-3 : Int) = ((1 : Rat) / 8) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 3 = ((1 : Rat) / 8); rw [hBridge3]
  have hBridge6 : pow2z (-3 : Int) = ((1 : Rat) / 8) := hBridge5
  have hBridge7 : pow2z (-3 : Int) = N3.frac (1) (8) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS000G009082E2LogK = pow2z (-3 : Int) := by simp only [q11EdgeS000G009082E2LogK]
  have hBridge9 : pow2z q11EdgeS000G009082E2LogK = N3.frac (1) (8) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS000G009082E2LogArgument = N3.frac (258354078981093824199631084722138248926321) (1562665922017164178753632733461558025000000) := rfl
  have hInt11 : (1562665922017164178753632733461558025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (195333240252145522344204091682694753125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (258354078981093824199631084722138248926321 : Int) * 8 * (195333240252145522344204091682694753125000 : Int) = (258354078981093824199631084722138248926321 : Int) * 1562665922017164178753632733461558025000000 * (1 : Int) := rfl
  have hBridge16 : (q11EdgeS000G009082E2LogArgument / pow2z q11EdgeS000G009082E2LogK) = N3.frac (258354078981093824199631084722138248926321) (195333240252145522344204091682694753125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (195333240252145522344204091682694753125000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt18 : (1454249740373 : Int) * 195333240252145522344204091682694753125000 ≤ (258354078981093824199631084722138248926321 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 172279249443883670643657311248906585467096 rfl
  have hInt19 : (258354078981093824199631084722138248926321 : Int) * 1099511627776 < ((1454249740373 : Int)+1) * 195333240252145522344204091682694753125000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23053990808261851700546780433788167657903 rfl
  have hBridge20 : (rdn (q11EdgeS000G009082E2LogArgument / pow2z q11EdgeS000G009082E2LogK)) = N3.frac (1454249740373) 1099511627776 := root129_rdn_cert (1454249740373 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS000G009082E2LogDown = N3.frac (1454249740373) (1099511627776) := rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1454249740373 : Int) * 1099511627776 = (1454249740373 : Int) * 1099511627776 := rfl
  have hBridge25 : (rdn (q11EdgeS000G009082E2LogArgument / pow2z q11EdgeS000G009082E2LogK)) = q11EdgeS000G009082E2LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS000G009082E2LogUp_exact : rup (q11EdgeS000G009082E2LogArgument / pow2z q11EdgeS000G009082E2LogK) = q11EdgeS000G009082E2LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge2 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge8 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hInt9 : (-3 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt10 : (-(-3 : Int)).toNat = 3 := by decide +kernel
  have hInt11 : (2 : Nat) ^ 3 = 8 := rfl
  have hBridge12 : (2 : Rat) ^ 3 = 8 := by exact_mod_cast hInt11
  have hBridge13 : pow2z (-3 : Int) = ((1 : Rat) / (8 : Rat)) := by rw [root129_pow2z_neg _ hInt9, hInt10, hBridge12]
  have hBridge14 : pow2z (-3 : Int) = N3.frac (1) (8) := hBridge13.trans hBridge8
  have hBridge15 : pow2z q11EdgeS000G009082E2LogK = pow2z (-3 : Int) := by simp only [q11EdgeS000G009082E2LogK]
  have hBridge16 : pow2z q11EdgeS000G009082E2LogK = N3.frac (1) (8) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS000G009082E2LogArgument = N3.frac (258354078981093824199631084722138248926321) (1562665922017164178753632733461558025000000) := rfl
  have hInt18 : (1562665922017164178753632733461558025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (195333240252145522344204091682694753125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (258354078981093824199631084722138248926321 : Int) * 8 * (195333240252145522344204091682694753125000 : Int) = (258354078981093824199631084722138248926321 : Int) * 1562665922017164178753632733461558025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS000G009082E2LogArgument / pow2z q11EdgeS000G009082E2LogK) = N3.frac (258354078981093824199631084722138248926321) (195333240252145522344204091682694753125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (195333240252145522344204091682694753125000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt25 : ((1454249740374 : Int)-1) * 195333240252145522344204091682694753125000 < (258354078981093824199631084722138248926321 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 172279249443883670643657311248906585467095 rfl
  have hInt26 : (258354078981093824199631084722138248926321 : Int) * 1099511627776 ≤ (1454249740374 : Int) * 195333240252145522344204091682694753125000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23053990808261851700546780433788167657904 rfl
  have hBridge27 : (rup (q11EdgeS000G009082E2LogArgument / pow2z q11EdgeS000G009082E2LogK)) = N3.frac (1454249740374) 1099511627776 := root129_rup_cert (1454249740374 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS000G009082E2LogUp = N3.frac (727124870187) (549755813888) := rfl
  have hInt29 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1454249740374 : Int) * 549755813888 = (727124870187 : Int) * 1099511627776 := rfl
  have hBridge32 : (rup (q11EdgeS000G009082E2LogArgument / pow2z q11EdgeS000G009082E2LogK)) = q11EdgeS000G009082E2LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS000G009082E2LogY_exact : logCoordinate q11EdgeS000G009082E2LogDown = q11EdgeS000G009082E2LogY := by
  have hBridge1 : q11EdgeS000G009082E2LogDown = N3.frac (1454249740373) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1454249740373 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (354738112597 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G009082E2LogDown - (1 : Rat)) = N3.frac (354738112597) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1454249740373 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2553761368149 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G009082E2LogDown + (1 : Rat)) = N3.frac (2553761368149) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2553761368149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2553761368149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (354738112597 : Int) * 1099511627776 * (2553761368149 : Int) = (354738112597 : Int) * 1099511627776 * (2553761368149 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G009082E2LogDown - (1 : Rat)) / (q11EdgeS000G009082E2LogDown + (1 : Rat))) = N3.frac (354738112597) (2553761368149) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G009082E2LogDown = ((q11EdgeS000G009082E2LogDown - (1 : Rat)) / (q11EdgeS000G009082E2LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G009082E2LogDown = N3.frac (354738112597) (2553761368149) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G009082E2LogY = N3.frac (354738112597) (2553761368149) := rfl
  have hInt23 : (2553761368149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2553761368149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (354738112597 : Int) * 2553761368149 = (354738112597 : Int) * 2553761368149 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G009082E2LogDown = q11EdgeS000G009082E2LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G009082E2LogH0 : Rat := ((138537344337931815001292479024409313490157953680973706973610043384680142794184354656606901596788645537576636799513353448668844 : Rat) / 137641665429332866213723947825638529314402396743809446905865493022150898098027786986713462614713396902776803102838451333028345)
def q11EdgeS000G009082E2LogH1 : Rat := ((7117650281513018259536187822052236886224362729755027616142962119433733678602114598312896552576168011 : Rat) / 21105191299393592284093151079336367845006609136491820199374094108780988193987459806785686885449489345)
def q11EdgeS000G009082E2LogH2 : Rat := ((656286450915247170390576206324125245448112750859487661305255889536535650144 : Rat) / 3236150175854188902777526124384212661419001841440755801500634354737867750345)
def q11EdgeS000G009082E2LogH3 : Rat := ((14393640277524355283101207321518860670528063927335 : Rat) / 99242577924247529423166034501153708418381085562269)
def q11EdgeS000G009082E2LogH4 : Rat := ((245357644904756606327636 : Rat) / 2173899041816750770562067)
def q11EdgeS000G009082E2LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G009082E2LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G009082E2LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G009082E2LogP1 : Rat := ((125839128528881850084409 : Rat) / 6521697125450252311686201)
def q11EdgeS000G009082E2LogP2 : Rat := ((15835486268908445939013521259411276160424879281 : Rat) / 42532533396106084038499729071923017893591893812401)
def q11EdgeS000G009082E2LogP3 : Rat := ((1992723791910513623687156624816528097353012880798360317587253485229929 : Rat) / 277384300787501905952359382090075370978771586409207640128625801834674378601)
def q11EdgeS000G009082E2LogP4 : Rat := ((250762625372787934209763236763576817192932743341613481834919788483738100596487004323423076961 : Rat) / 1809016397090879338636555806800260101000566497413584588517779495038370416627496554867344590181384801)
def q11EdgeS000G009082E2LogP5 : Rat := ((31555750244526109809061619548415574296794488930843278453676126323254069482530050472471789660627996831761876353201049 : Rat) / 11797857036799959961176338385054731084091634006612238306217042259041505551259524598861153938404005448809440265957581542831001)
def q11EdgeS000G009082E2LogP6 : Rat := ((3970948110846216001731071353750230164763107429626299051638833315745057507805651220020426540917976272550355643570948524569684438157997345041 : Rat) / 76942050323371330482681332977574868640476607845734000623348667052022765492003320839830035976450248992141139054024604541176346020143087094965486717201)
theorem q11EdgeS000G009082E2LogH6_exact : hsum (q11EdgeS000G009082E2LogY ^ 2) 6 0 = q11EdgeS000G009082E2LogH6 := by
  have hBridge1 : q11EdgeS000G009082E2LogY = N3.frac (354738112597) (2553761368149) := rfl
  have hInt2 : (2553761368149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2553761368149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6521697125450252311686201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (354738112597 : Int) * (354738112597 : Int) * (6521697125450252311686201 : Int) = (125839128528881850084409 : Int) * 2553761368149 * 2553761368149 := rfl
  have hBridge6 : (q11EdgeS000G009082E2LogY * q11EdgeS000G009082E2LogY) = N3.frac (125839128528881850084409) (6521697125450252311686201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082E2LogY ^ 2) = (q11EdgeS000G009082E2LogY * q11EdgeS000G009082E2LogY) := pow_two q11EdgeS000G009082E2LogY
  have hBridge8 : (q11EdgeS000G009082E2LogY ^ 2) = N3.frac (125839128528881850084409) (6521697125450252311686201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G009082E2LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G009082E2LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G009082E2LogH5_exact : hsum (q11EdgeS000G009082E2LogY ^ 2) 5 1 = q11EdgeS000G009082E2LogH5 := by
  have hBridge1 : q11EdgeS000G009082E2LogY = N3.frac (354738112597) (2553761368149) := rfl
  have hInt2 : (2553761368149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2553761368149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6521697125450252311686201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (354738112597 : Int) * (354738112597 : Int) * (6521697125450252311686201 : Int) = (125839128528881850084409 : Int) * 2553761368149 * 2553761368149 := rfl
  have hBridge6 : (q11EdgeS000G009082E2LogY * q11EdgeS000G009082E2LogY) = N3.frac (125839128528881850084409) (6521697125450252311686201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082E2LogY ^ 2) = (q11EdgeS000G009082E2LogY * q11EdgeS000G009082E2LogY) := pow_two q11EdgeS000G009082E2LogY
  have hBridge8 : (q11EdgeS000G009082E2LogY ^ 2) = N3.frac (125839128528881850084409) (6521697125450252311686201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G009082E2LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G009082E2LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (6521697125450252311686201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (125839128528881850084409 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 6521697125450252311686201 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G009082E2LogY ^ 2) * q11EdgeS000G009082E2LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G009082E2LogY ^ 2) * q11EdgeS000G009082E2LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G009082E2LogY ^ 2) * q11EdgeS000G009082E2LogH6)) = q11EdgeS000G009082E2LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G009082E2LogY ^ 2) 5 0 q11EdgeS000G009082E2LogH6 q11EdgeS000G009082E2LogH5 q11EdgeS000G009082E2LogH6_exact hBridge32
theorem q11EdgeS000G009082E2LogH4_exact : hsum (q11EdgeS000G009082E2LogY ^ 2) 4 2 = q11EdgeS000G009082E2LogH4 := by
  have hBridge1 : q11EdgeS000G009082E2LogY = N3.frac (354738112597) (2553761368149) := rfl
  have hInt2 : (2553761368149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2553761368149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6521697125450252311686201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (354738112597 : Int) * (354738112597 : Int) * (6521697125450252311686201 : Int) = (125839128528881850084409 : Int) * 2553761368149 * 2553761368149 := rfl
  have hBridge6 : (q11EdgeS000G009082E2LogY * q11EdgeS000G009082E2LogY) = N3.frac (125839128528881850084409) (6521697125450252311686201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082E2LogY ^ 2) = (q11EdgeS000G009082E2LogY * q11EdgeS000G009082E2LogY) := pow_two q11EdgeS000G009082E2LogY
  have hBridge8 : (q11EdgeS000G009082E2LogY ^ 2) = N3.frac (125839128528881850084409) (6521697125450252311686201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G009082E2LogH4 = N3.frac (245357644904756606327636) (2173899041816750770562067) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G009082E2LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (6521697125450252311686201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6521697125450252311686201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (125839128528881850084409 : Int) * (1 : Int) * (6521697125450252311686201 : Int) = (11439920775352895462219 : Int) * 6521697125450252311686201 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G009082E2LogY ^ 2) * q11EdgeS000G009082E2LogH5) = N3.frac (11439920775352895462219) (6521697125450252311686201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6521697125450252311686201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2173899041816750770562067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6521697125450252311686201 + (11439920775352895462219 : Int) * 9) * (2173899041816750770562067 : Int) = (245357644904756606327636 : Int) * 9 * 6521697125450252311686201 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G009082E2LogY ^ 2) * q11EdgeS000G009082E2LogH5)) = N3.frac (245357644904756606327636) (2173899041816750770562067) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2173899041816750770562067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2173899041816750770562067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (245357644904756606327636 : Int) * 2173899041816750770562067 = (245357644904756606327636 : Int) * 2173899041816750770562067 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G009082E2LogY ^ 2) * q11EdgeS000G009082E2LogH5)) = q11EdgeS000G009082E2LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G009082E2LogY ^ 2) 4 1 q11EdgeS000G009082E2LogH5 q11EdgeS000G009082E2LogH4 q11EdgeS000G009082E2LogH5_exact hBridge32
theorem q11EdgeS000G009082E2LogH3_exact : hsum (q11EdgeS000G009082E2LogY ^ 2) 3 3 = q11EdgeS000G009082E2LogH3 := by
  have hBridge1 : q11EdgeS000G009082E2LogY = N3.frac (354738112597) (2553761368149) := rfl
  have hInt2 : (2553761368149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2553761368149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6521697125450252311686201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (354738112597 : Int) * (354738112597 : Int) * (6521697125450252311686201 : Int) = (125839128528881850084409 : Int) * 2553761368149 * 2553761368149 := rfl
  have hBridge6 : (q11EdgeS000G009082E2LogY * q11EdgeS000G009082E2LogY) = N3.frac (125839128528881850084409) (6521697125450252311686201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082E2LogY ^ 2) = (q11EdgeS000G009082E2LogY * q11EdgeS000G009082E2LogY) := pow_two q11EdgeS000G009082E2LogY
  have hBridge8 : (q11EdgeS000G009082E2LogY ^ 2) = N3.frac (125839128528881850084409) (6521697125450252311686201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G009082E2LogH3 = N3.frac (14393640277524355283101207321518860670528063927335) (99242577924247529423166034501153708418381085562269) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G009082E2LogH4 = N3.frac (245357644904756606327636) (2173899041816750770562067) := rfl
  have hInt19 : (6521697125450252311686201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2173899041816750770562067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14177511132035361346166576357307672631197297937467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (125839128528881850084409 : Int) * (245357644904756606327636 : Int) * (14177511132035361346166576357307672631197297937467 : Int) = (30875592212713419562090137744455434190109427124 : Int) * 6521697125450252311686201 * 2173899041816750770562067 := rfl
  have hBridge23 : ((q11EdgeS000G009082E2LogY ^ 2) * q11EdgeS000G009082E2LogH4) = N3.frac (30875592212713419562090137744455434190109427124) (14177511132035361346166576357307672631197297937467) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14177511132035361346166576357307672631197297937467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (99242577924247529423166034501153708418381085562269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 14177511132035361346166576357307672631197297937467 + (30875592212713419562090137744455434190109427124 : Int) * 7) * (99242577924247529423166034501153708418381085562269 : Int) = (14393640277524355283101207321518860670528063927335 : Int) * 7 * 14177511132035361346166576357307672631197297937467 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G009082E2LogY ^ 2) * q11EdgeS000G009082E2LogH4)) = N3.frac (14393640277524355283101207321518860670528063927335) (99242577924247529423166034501153708418381085562269) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (99242577924247529423166034501153708418381085562269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (99242577924247529423166034501153708418381085562269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (14393640277524355283101207321518860670528063927335 : Int) * 99242577924247529423166034501153708418381085562269 = (14393640277524355283101207321518860670528063927335 : Int) * 99242577924247529423166034501153708418381085562269 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G009082E2LogY ^ 2) * q11EdgeS000G009082E2LogH4)) = q11EdgeS000G009082E2LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G009082E2LogY ^ 2) 3 2 q11EdgeS000G009082E2LogH4 q11EdgeS000G009082E2LogH3 q11EdgeS000G009082E2LogH4_exact hBridge32
theorem q11EdgeS000G009082E2LogH2_exact : hsum (q11EdgeS000G009082E2LogY ^ 2) 2 4 = q11EdgeS000G009082E2LogH2 := by
  have hBridge1 : q11EdgeS000G009082E2LogY = N3.frac (354738112597) (2553761368149) := rfl
  have hInt2 : (2553761368149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2553761368149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6521697125450252311686201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (354738112597 : Int) * (354738112597 : Int) * (6521697125450252311686201 : Int) = (125839128528881850084409 : Int) * 2553761368149 * 2553761368149 := rfl
  have hBridge6 : (q11EdgeS000G009082E2LogY * q11EdgeS000G009082E2LogY) = N3.frac (125839128528881850084409) (6521697125450252311686201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082E2LogY ^ 2) = (q11EdgeS000G009082E2LogY * q11EdgeS000G009082E2LogY) := pow_two q11EdgeS000G009082E2LogY
  have hBridge8 : (q11EdgeS000G009082E2LogY ^ 2) = N3.frac (125839128528881850084409) (6521697125450252311686201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G009082E2LogH2 = N3.frac (656286450915247170390576206324125245448112750859487661305255889536535650144) (3236150175854188902777526124384212661419001841440755801500634354737867750345) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G009082E2LogH3 = N3.frac (14393640277524355283101207321518860670528063927335) (99242577924247529423166034501153708418381085562269) := rfl
  have hInt19 : (6521697125450252311686201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (99242577924247529423166034501153708418381085562269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (647230035170837780555505224876842532283800368288151160300126870947573550069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (125839128528881850084409 : Int) * (14393640277524355283101207321518860670528063927335 : Int) * (647230035170837780555505224876842532283800368288151160300126870947573550069 : Int) = (1811283148881877967014196289456542632862476514267300201025803717792420015 : Int) * 6521697125450252311686201 * 99242577924247529423166034501153708418381085562269 := rfl
  have hBridge23 : ((q11EdgeS000G009082E2LogY ^ 2) * q11EdgeS000G009082E2LogH3) = N3.frac (1811283148881877967014196289456542632862476514267300201025803717792420015) (647230035170837780555505224876842532283800368288151160300126870947573550069) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (647230035170837780555505224876842532283800368288151160300126870947573550069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3236150175854188902777526124384212661419001841440755801500634354737867750345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 647230035170837780555505224876842532283800368288151160300126870947573550069 + (1811283148881877967014196289456542632862476514267300201025803717792420015 : Int) * 5) * (3236150175854188902777526124384212661419001841440755801500634354737867750345 : Int) = (656286450915247170390576206324125245448112750859487661305255889536535650144 : Int) * 5 * 647230035170837780555505224876842532283800368288151160300126870947573550069 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G009082E2LogY ^ 2) * q11EdgeS000G009082E2LogH3)) = N3.frac (656286450915247170390576206324125245448112750859487661305255889536535650144) (3236150175854188902777526124384212661419001841440755801500634354737867750345) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3236150175854188902777526124384212661419001841440755801500634354737867750345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3236150175854188902777526124384212661419001841440755801500634354737867750345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (656286450915247170390576206324125245448112750859487661305255889536535650144 : Int) * 3236150175854188902777526124384212661419001841440755801500634354737867750345 = (656286450915247170390576206324125245448112750859487661305255889536535650144 : Int) * 3236150175854188902777526124384212661419001841440755801500634354737867750345 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G009082E2LogY ^ 2) * q11EdgeS000G009082E2LogH3)) = q11EdgeS000G009082E2LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G009082E2LogY ^ 2) 2 3 q11EdgeS000G009082E2LogH3 q11EdgeS000G009082E2LogH2 q11EdgeS000G009082E2LogH3_exact hBridge32
theorem q11EdgeS000G009082E2LogH1_exact : hsum (q11EdgeS000G009082E2LogY ^ 2) 1 5 = q11EdgeS000G009082E2LogH1 := by
  have hBridge1 : q11EdgeS000G009082E2LogY = N3.frac (354738112597) (2553761368149) := rfl
  have hInt2 : (2553761368149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2553761368149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6521697125450252311686201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (354738112597 : Int) * (354738112597 : Int) * (6521697125450252311686201 : Int) = (125839128528881850084409 : Int) * 2553761368149 * 2553761368149 := rfl
  have hBridge6 : (q11EdgeS000G009082E2LogY * q11EdgeS000G009082E2LogY) = N3.frac (125839128528881850084409) (6521697125450252311686201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082E2LogY ^ 2) = (q11EdgeS000G009082E2LogY * q11EdgeS000G009082E2LogY) := pow_two q11EdgeS000G009082E2LogY
  have hBridge8 : (q11EdgeS000G009082E2LogY ^ 2) = N3.frac (125839128528881850084409) (6521697125450252311686201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G009082E2LogH1 = N3.frac (7117650281513018259536187822052236886224362729755027616142962119433733678602114598312896552576168011) (21105191299393592284093151079336367845006609136491820199374094108780988193987459806785686885449489345) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G009082E2LogH2 = N3.frac (656286450915247170390576206324125245448112750859487661305255889536535650144) (3236150175854188902777526124384212661419001841440755801500634354737867750345) := rfl
  have hInt19 : (6521697125450252311686201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3236150175854188902777526124384212661419001841440755801500634354737867750345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (21105191299393592284093151079336367845006609136491820199374094108780988193987459806785686885449489345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (125839128528881850084409 : Int) * (656286450915247170390576206324125245448112750859487661305255889536535650144 : Int) * (21105191299393592284093151079336367845006609136491820199374094108780988193987459806785686885449489345 : Int) = (82586515048487498171804128940114271222159684257754216351597416506737613939627996051000924093004896 : Int) * 6521697125450252311686201 * 3236150175854188902777526124384212661419001841440755801500634354737867750345 := rfl
  have hBridge23 : ((q11EdgeS000G009082E2LogY ^ 2) * q11EdgeS000G009082E2LogH2) = N3.frac (82586515048487498171804128940114271222159684257754216351597416506737613939627996051000924093004896) (21105191299393592284093151079336367845006609136491820199374094108780988193987459806785686885449489345) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (21105191299393592284093151079336367845006609136491820199374094108780988193987459806785686885449489345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (21105191299393592284093151079336367845006609136491820199374094108780988193987459806785686885449489345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 21105191299393592284093151079336367845006609136491820199374094108780988193987459806785686885449489345 + (82586515048487498171804128940114271222159684257754216351597416506737613939627996051000924093004896 : Int) * 3) * (21105191299393592284093151079336367845006609136491820199374094108780988193987459806785686885449489345 : Int) = (7117650281513018259536187822052236886224362729755027616142962119433733678602114598312896552576168011 : Int) * 3 * 21105191299393592284093151079336367845006609136491820199374094108780988193987459806785686885449489345 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G009082E2LogY ^ 2) * q11EdgeS000G009082E2LogH2)) = N3.frac (7117650281513018259536187822052236886224362729755027616142962119433733678602114598312896552576168011) (21105191299393592284093151079336367845006609136491820199374094108780988193987459806785686885449489345) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (21105191299393592284093151079336367845006609136491820199374094108780988193987459806785686885449489345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (21105191299393592284093151079336367845006609136491820199374094108780988193987459806785686885449489345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7117650281513018259536187822052236886224362729755027616142962119433733678602114598312896552576168011 : Int) * 21105191299393592284093151079336367845006609136491820199374094108780988193987459806785686885449489345 = (7117650281513018259536187822052236886224362729755027616142962119433733678602114598312896552576168011 : Int) * 21105191299393592284093151079336367845006609136491820199374094108780988193987459806785686885449489345 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G009082E2LogY ^ 2) * q11EdgeS000G009082E2LogH2)) = q11EdgeS000G009082E2LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G009082E2LogY ^ 2) 1 4 q11EdgeS000G009082E2LogH2 q11EdgeS000G009082E2LogH1 q11EdgeS000G009082E2LogH2_exact hBridge32
theorem q11EdgeS000G009082E2LogH0_exact : hsum (q11EdgeS000G009082E2LogY ^ 2) 0 6 = q11EdgeS000G009082E2LogH0 := by
  have hBridge1 : q11EdgeS000G009082E2LogY = N3.frac (354738112597) (2553761368149) := rfl
  have hInt2 : (2553761368149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2553761368149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6521697125450252311686201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (354738112597 : Int) * (354738112597 : Int) * (6521697125450252311686201 : Int) = (125839128528881850084409 : Int) * 2553761368149 * 2553761368149 := rfl
  have hBridge6 : (q11EdgeS000G009082E2LogY * q11EdgeS000G009082E2LogY) = N3.frac (125839128528881850084409) (6521697125450252311686201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082E2LogY ^ 2) = (q11EdgeS000G009082E2LogY * q11EdgeS000G009082E2LogY) := pow_two q11EdgeS000G009082E2LogY
  have hBridge8 : (q11EdgeS000G009082E2LogY ^ 2) = N3.frac (125839128528881850084409) (6521697125450252311686201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G009082E2LogH0 = N3.frac (138537344337931815001292479024409313490157953680973706973610043384680142794184354656606901596788645537576636799513353448668844) (137641665429332866213723947825638529314402396743809446905865493022150898098027786986713462614713396902776803102838451333028345) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G009082E2LogH1 = N3.frac (7117650281513018259536187822052236886224362729755027616142962119433733678602114598312896552576168011) (21105191299393592284093151079336367845006609136491820199374094108780988193987459806785686885449489345) := rfl
  have hInt19 : (6521697125450252311686201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (21105191299393592284093151079336367845006609136491820199374094108780988193987459806785686885449489345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (137641665429332866213723947825638529314402396743809446905865493022150898098027786986713462614713396902776803102838451333028345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (125839128528881850084409 : Int) * (7117650281513018259536187822052236886224362729755027616142962119433733678602114598312896552576168011 : Int) * (137641665429332866213723947825638529314402396743809446905865493022150898098027786986713462614713396902776803102838451333028345 : Int) = (895678908598948787568531198770784175755556937164260067744550362529244696156567669893438982075248634799833696674902115640499 : Int) * 6521697125450252311686201 * 21105191299393592284093151079336367845006609136491820199374094108780988193987459806785686885449489345 := rfl
  have hBridge23 : ((q11EdgeS000G009082E2LogY ^ 2) * q11EdgeS000G009082E2LogH1) = N3.frac (895678908598948787568531198770784175755556937164260067744550362529244696156567669893438982075248634799833696674902115640499) (137641665429332866213723947825638529314402396743809446905865493022150898098027786986713462614713396902776803102838451333028345) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (137641665429332866213723947825638529314402396743809446905865493022150898098027786986713462614713396902776803102838451333028345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (137641665429332866213723947825638529314402396743809446905865493022150898098027786986713462614713396902776803102838451333028345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 137641665429332866213723947825638529314402396743809446905865493022150898098027786986713462614713396902776803102838451333028345 + (895678908598948787568531198770784175755556937164260067744550362529244696156567669893438982075248634799833696674902115640499 : Int) * 1) * (137641665429332866213723947825638529314402396743809446905865493022150898098027786986713462614713396902776803102838451333028345 : Int) = (138537344337931815001292479024409313490157953680973706973610043384680142794184354656606901596788645537576636799513353448668844 : Int) * 1 * 137641665429332866213723947825638529314402396743809446905865493022150898098027786986713462614713396902776803102838451333028345 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G009082E2LogY ^ 2) * q11EdgeS000G009082E2LogH1)) = N3.frac (138537344337931815001292479024409313490157953680973706973610043384680142794184354656606901596788645537576636799513353448668844) (137641665429332866213723947825638529314402396743809446905865493022150898098027786986713462614713396902776803102838451333028345) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (137641665429332866213723947825638529314402396743809446905865493022150898098027786986713462614713396902776803102838451333028345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (137641665429332866213723947825638529314402396743809446905865493022150898098027786986713462614713396902776803102838451333028345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (138537344337931815001292479024409313490157953680973706973610043384680142794184354656606901596788645537576636799513353448668844 : Int) * 137641665429332866213723947825638529314402396743809446905865493022150898098027786986713462614713396902776803102838451333028345 = (138537344337931815001292479024409313490157953680973706973610043384680142794184354656606901596788645537576636799513353448668844 : Int) * 137641665429332866213723947825638529314402396743809446905865493022150898098027786986713462614713396902776803102838451333028345 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G009082E2LogY ^ 2) * q11EdgeS000G009082E2LogH1)) = q11EdgeS000G009082E2LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G009082E2LogY ^ 2) 0 5 q11EdgeS000G009082E2LogH1 q11EdgeS000G009082E2LogH0 q11EdgeS000G009082E2LogH1_exact hBridge32
theorem q11EdgeS000G009082E2LogP0_exact : (q11EdgeS000G009082E2LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G009082E2LogP0 := by
  have hBridge1 : q11EdgeS000G009082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G009082E2LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G009082E2LogP1_exact : (q11EdgeS000G009082E2LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G009082E2LogP1 := by
  have hBridge1 : q11EdgeS000G009082E2LogP1 = N3.frac (125839128528881850084409) (6521697125450252311686201) := rfl
  have hBridge2 : q11EdgeS000G009082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G009082E2LogY = N3.frac (354738112597) (2553761368149) := rfl
  have hInt4 : (2553761368149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2553761368149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6521697125450252311686201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (354738112597 : Int) * (354738112597 : Int) * (6521697125450252311686201 : Int) = (125839128528881850084409 : Int) * 2553761368149 * 2553761368149 := rfl
  have hBridge8 : (q11EdgeS000G009082E2LogY * q11EdgeS000G009082E2LogY) = N3.frac (125839128528881850084409) (6521697125450252311686201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G009082E2LogY ^ 2) = (q11EdgeS000G009082E2LogY * q11EdgeS000G009082E2LogY) := pow_two q11EdgeS000G009082E2LogY
  have hBridge10 : (q11EdgeS000G009082E2LogY ^ 2) = N3.frac (125839128528881850084409) (6521697125450252311686201) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6521697125450252311686201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6521697125450252311686201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (125839128528881850084409 : Int) * (6521697125450252311686201 : Int) = (125839128528881850084409 : Int) * 1 * 6521697125450252311686201 := rfl
  have hBridge15 : (q11EdgeS000G009082E2LogP0 * (q11EdgeS000G009082E2LogY ^ 2)) = N3.frac (125839128528881850084409) (6521697125450252311686201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6521697125450252311686201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6521697125450252311686201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (125839128528881850084409 : Int) * 6521697125450252311686201 = (125839128528881850084409 : Int) * 6521697125450252311686201 := rfl
  have hBridge19 : (q11EdgeS000G009082E2LogP0 * (q11EdgeS000G009082E2LogY ^ 2)) = q11EdgeS000G009082E2LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G009082E2LogY ^ 2) 0 q11EdgeS000G009082E2LogP0 q11EdgeS000G009082E2LogP1 q11EdgeS000G009082E2LogP0_exact hBridge19
theorem q11EdgeS000G009082E2LogP2_exact : (q11EdgeS000G009082E2LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G009082E2LogP2 := by
  have hBridge1 : q11EdgeS000G009082E2LogP2 = N3.frac (15835486268908445939013521259411276160424879281) (42532533396106084038499729071923017893591893812401) := rfl
  have hBridge2 : q11EdgeS000G009082E2LogP1 = N3.frac (125839128528881850084409) (6521697125450252311686201) := rfl
  have hBridge3 : q11EdgeS000G009082E2LogY = N3.frac (354738112597) (2553761368149) := rfl
  have hInt4 : (2553761368149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2553761368149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6521697125450252311686201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (354738112597 : Int) * (354738112597 : Int) * (6521697125450252311686201 : Int) = (125839128528881850084409 : Int) * 2553761368149 * 2553761368149 := rfl
  have hBridge8 : (q11EdgeS000G009082E2LogY * q11EdgeS000G009082E2LogY) = N3.frac (125839128528881850084409) (6521697125450252311686201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G009082E2LogY ^ 2) = (q11EdgeS000G009082E2LogY * q11EdgeS000G009082E2LogY) := pow_two q11EdgeS000G009082E2LogY
  have hBridge10 : (q11EdgeS000G009082E2LogY ^ 2) = N3.frac (125839128528881850084409) (6521697125450252311686201) := hBridge9.trans hBridge8
  have hInt11 : (6521697125450252311686201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6521697125450252311686201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (42532533396106084038499729071923017893591893812401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (125839128528881850084409 : Int) * (125839128528881850084409 : Int) * (42532533396106084038499729071923017893591893812401 : Int) = (15835486268908445939013521259411276160424879281 : Int) * 6521697125450252311686201 * 6521697125450252311686201 := rfl
  have hBridge15 : (q11EdgeS000G009082E2LogP1 * (q11EdgeS000G009082E2LogY ^ 2)) = N3.frac (15835486268908445939013521259411276160424879281) (42532533396106084038499729071923017893591893812401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (42532533396106084038499729071923017893591893812401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (42532533396106084038499729071923017893591893812401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (15835486268908445939013521259411276160424879281 : Int) * 42532533396106084038499729071923017893591893812401 = (15835486268908445939013521259411276160424879281 : Int) * 42532533396106084038499729071923017893591893812401 := rfl
  have hBridge19 : (q11EdgeS000G009082E2LogP1 * (q11EdgeS000G009082E2LogY ^ 2)) = q11EdgeS000G009082E2LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G009082E2LogY ^ 2) 1 q11EdgeS000G009082E2LogP1 q11EdgeS000G009082E2LogP2 q11EdgeS000G009082E2LogP1_exact hBridge19
theorem q11EdgeS000G009082E2LogP3_exact : (q11EdgeS000G009082E2LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G009082E2LogP3 := by
  have hBridge1 : q11EdgeS000G009082E2LogP3 = N3.frac (1992723791910513623687156624816528097353012880798360317587253485229929) (277384300787501905952359382090075370978771586409207640128625801834674378601) := rfl
  have hBridge2 : q11EdgeS000G009082E2LogP2 = N3.frac (15835486268908445939013521259411276160424879281) (42532533396106084038499729071923017893591893812401) := rfl
  have hBridge3 : q11EdgeS000G009082E2LogY = N3.frac (354738112597) (2553761368149) := rfl
  have hInt4 : (2553761368149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2553761368149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6521697125450252311686201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (354738112597 : Int) * (354738112597 : Int) * (6521697125450252311686201 : Int) = (125839128528881850084409 : Int) * 2553761368149 * 2553761368149 := rfl
  have hBridge8 : (q11EdgeS000G009082E2LogY * q11EdgeS000G009082E2LogY) = N3.frac (125839128528881850084409) (6521697125450252311686201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G009082E2LogY ^ 2) = (q11EdgeS000G009082E2LogY * q11EdgeS000G009082E2LogY) := pow_two q11EdgeS000G009082E2LogY
  have hBridge10 : (q11EdgeS000G009082E2LogY ^ 2) = N3.frac (125839128528881850084409) (6521697125450252311686201) := hBridge9.trans hBridge8
  have hInt11 : (42532533396106084038499729071923017893591893812401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6521697125450252311686201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (277384300787501905952359382090075370978771586409207640128625801834674378601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (15835486268908445939013521259411276160424879281 : Int) * (125839128528881850084409 : Int) * (277384300787501905952359382090075370978771586409207640128625801834674378601 : Int) = (1992723791910513623687156624816528097353012880798360317587253485229929 : Int) * 42532533396106084038499729071923017893591893812401 * 6521697125450252311686201 := rfl
  have hBridge15 : (q11EdgeS000G009082E2LogP2 * (q11EdgeS000G009082E2LogY ^ 2)) = N3.frac (1992723791910513623687156624816528097353012880798360317587253485229929) (277384300787501905952359382090075370978771586409207640128625801834674378601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (277384300787501905952359382090075370978771586409207640128625801834674378601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (277384300787501905952359382090075370978771586409207640128625801834674378601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1992723791910513623687156624816528097353012880798360317587253485229929 : Int) * 277384300787501905952359382090075370978771586409207640128625801834674378601 = (1992723791910513623687156624816528097353012880798360317587253485229929 : Int) * 277384300787501905952359382090075370978771586409207640128625801834674378601 := rfl
  have hBridge19 : (q11EdgeS000G009082E2LogP2 * (q11EdgeS000G009082E2LogY ^ 2)) = q11EdgeS000G009082E2LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G009082E2LogY ^ 2) 2 q11EdgeS000G009082E2LogP2 q11EdgeS000G009082E2LogP3 q11EdgeS000G009082E2LogP2_exact hBridge19
theorem q11EdgeS000G009082E2LogP4_exact : (q11EdgeS000G009082E2LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G009082E2LogP4 := by
  have hBridge1 : q11EdgeS000G009082E2LogP4 = N3.frac (250762625372787934209763236763576817192932743341613481834919788483738100596487004323423076961) (1809016397090879338636555806800260101000566497413584588517779495038370416627496554867344590181384801) := rfl
  have hBridge2 : q11EdgeS000G009082E2LogP3 = N3.frac (1992723791910513623687156624816528097353012880798360317587253485229929) (277384300787501905952359382090075370978771586409207640128625801834674378601) := rfl
  have hBridge3 : q11EdgeS000G009082E2LogY = N3.frac (354738112597) (2553761368149) := rfl
  have hInt4 : (2553761368149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2553761368149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6521697125450252311686201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (354738112597 : Int) * (354738112597 : Int) * (6521697125450252311686201 : Int) = (125839128528881850084409 : Int) * 2553761368149 * 2553761368149 := rfl
  have hBridge8 : (q11EdgeS000G009082E2LogY * q11EdgeS000G009082E2LogY) = N3.frac (125839128528881850084409) (6521697125450252311686201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G009082E2LogY ^ 2) = (q11EdgeS000G009082E2LogY * q11EdgeS000G009082E2LogY) := pow_two q11EdgeS000G009082E2LogY
  have hBridge10 : (q11EdgeS000G009082E2LogY ^ 2) = N3.frac (125839128528881850084409) (6521697125450252311686201) := hBridge9.trans hBridge8
  have hInt11 : (277384300787501905952359382090075370978771586409207640128625801834674378601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6521697125450252311686201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1809016397090879338636555806800260101000566497413584588517779495038370416627496554867344590181384801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1992723791910513623687156624816528097353012880798360317587253485229929 : Int) * (125839128528881850084409 : Int) * (1809016397090879338636555806800260101000566497413584588517779495038370416627496554867344590181384801 : Int) = (250762625372787934209763236763576817192932743341613481834919788483738100596487004323423076961 : Int) * 277384300787501905952359382090075370978771586409207640128625801834674378601 * 6521697125450252311686201 := rfl
  have hBridge15 : (q11EdgeS000G009082E2LogP3 * (q11EdgeS000G009082E2LogY ^ 2)) = N3.frac (250762625372787934209763236763576817192932743341613481834919788483738100596487004323423076961) (1809016397090879338636555806800260101000566497413584588517779495038370416627496554867344590181384801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1809016397090879338636555806800260101000566497413584588517779495038370416627496554867344590181384801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1809016397090879338636555806800260101000566497413584588517779495038370416627496554867344590181384801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (250762625372787934209763236763576817192932743341613481834919788483738100596487004323423076961 : Int) * 1809016397090879338636555806800260101000566497413584588517779495038370416627496554867344590181384801 = (250762625372787934209763236763576817192932743341613481834919788483738100596487004323423076961 : Int) * 1809016397090879338636555806800260101000566497413584588517779495038370416627496554867344590181384801 := rfl
  have hBridge19 : (q11EdgeS000G009082E2LogP3 * (q11EdgeS000G009082E2LogY ^ 2)) = q11EdgeS000G009082E2LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G009082E2LogY ^ 2) 3 q11EdgeS000G009082E2LogP3 q11EdgeS000G009082E2LogP4 q11EdgeS000G009082E2LogP3_exact hBridge19
theorem q11EdgeS000G009082E2LogP5_exact : (q11EdgeS000G009082E2LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G009082E2LogP5 := by
  have hBridge1 : q11EdgeS000G009082E2LogP5 = N3.frac (31555750244526109809061619548415574296794488930843278453676126323254069482530050472471789660627996831761876353201049) (11797857036799959961176338385054731084091634006612238306217042259041505551259524598861153938404005448809440265957581542831001) := rfl
  have hBridge2 : q11EdgeS000G009082E2LogP4 = N3.frac (250762625372787934209763236763576817192932743341613481834919788483738100596487004323423076961) (1809016397090879338636555806800260101000566497413584588517779495038370416627496554867344590181384801) := rfl
  have hBridge3 : q11EdgeS000G009082E2LogY = N3.frac (354738112597) (2553761368149) := rfl
  have hInt4 : (2553761368149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2553761368149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6521697125450252311686201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (354738112597 : Int) * (354738112597 : Int) * (6521697125450252311686201 : Int) = (125839128528881850084409 : Int) * 2553761368149 * 2553761368149 := rfl
  have hBridge8 : (q11EdgeS000G009082E2LogY * q11EdgeS000G009082E2LogY) = N3.frac (125839128528881850084409) (6521697125450252311686201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G009082E2LogY ^ 2) = (q11EdgeS000G009082E2LogY * q11EdgeS000G009082E2LogY) := pow_two q11EdgeS000G009082E2LogY
  have hBridge10 : (q11EdgeS000G009082E2LogY ^ 2) = N3.frac (125839128528881850084409) (6521697125450252311686201) := hBridge9.trans hBridge8
  have hInt11 : (1809016397090879338636555806800260101000566497413584588517779495038370416627496554867344590181384801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6521697125450252311686201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11797857036799959961176338385054731084091634006612238306217042259041505551259524598861153938404005448809440265957581542831001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (250762625372787934209763236763576817192932743341613481834919788483738100596487004323423076961 : Int) * (125839128528881850084409 : Int) * (11797857036799959961176338385054731084091634006612238306217042259041505551259524598861153938404005448809440265957581542831001 : Int) = (31555750244526109809061619548415574296794488930843278453676126323254069482530050472471789660627996831761876353201049 : Int) * 1809016397090879338636555806800260101000566497413584588517779495038370416627496554867344590181384801 * 6521697125450252311686201 := rfl
  have hBridge15 : (q11EdgeS000G009082E2LogP4 * (q11EdgeS000G009082E2LogY ^ 2)) = N3.frac (31555750244526109809061619548415574296794488930843278453676126323254069482530050472471789660627996831761876353201049) (11797857036799959961176338385054731084091634006612238306217042259041505551259524598861153938404005448809440265957581542831001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11797857036799959961176338385054731084091634006612238306217042259041505551259524598861153938404005448809440265957581542831001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11797857036799959961176338385054731084091634006612238306217042259041505551259524598861153938404005448809440265957581542831001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (31555750244526109809061619548415574296794488930843278453676126323254069482530050472471789660627996831761876353201049 : Int) * 11797857036799959961176338385054731084091634006612238306217042259041505551259524598861153938404005448809440265957581542831001 = (31555750244526109809061619548415574296794488930843278453676126323254069482530050472471789660627996831761876353201049 : Int) * 11797857036799959961176338385054731084091634006612238306217042259041505551259524598861153938404005448809440265957581542831001 := rfl
  have hBridge19 : (q11EdgeS000G009082E2LogP4 * (q11EdgeS000G009082E2LogY ^ 2)) = q11EdgeS000G009082E2LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G009082E2LogY ^ 2) 4 q11EdgeS000G009082E2LogP4 q11EdgeS000G009082E2LogP5 q11EdgeS000G009082E2LogP4_exact hBridge19
theorem q11EdgeS000G009082E2LogP6_exact : (q11EdgeS000G009082E2LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G009082E2LogP6 := by
  have hBridge1 : q11EdgeS000G009082E2LogP6 = N3.frac (3970948110846216001731071353750230164763107429626299051638833315745057507805651220020426540917976272550355643570948524569684438157997345041) (76942050323371330482681332977574868640476607845734000623348667052022765492003320839830035976450248992141139054024604541176346020143087094965486717201) := rfl
  have hBridge2 : q11EdgeS000G009082E2LogP5 = N3.frac (31555750244526109809061619548415574296794488930843278453676126323254069482530050472471789660627996831761876353201049) (11797857036799959961176338385054731084091634006612238306217042259041505551259524598861153938404005448809440265957581542831001) := rfl
  have hBridge3 : q11EdgeS000G009082E2LogY = N3.frac (354738112597) (2553761368149) := rfl
  have hInt4 : (2553761368149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2553761368149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6521697125450252311686201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (354738112597 : Int) * (354738112597 : Int) * (6521697125450252311686201 : Int) = (125839128528881850084409 : Int) * 2553761368149 * 2553761368149 := rfl
  have hBridge8 : (q11EdgeS000G009082E2LogY * q11EdgeS000G009082E2LogY) = N3.frac (125839128528881850084409) (6521697125450252311686201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G009082E2LogY ^ 2) = (q11EdgeS000G009082E2LogY * q11EdgeS000G009082E2LogY) := pow_two q11EdgeS000G009082E2LogY
  have hBridge10 : (q11EdgeS000G009082E2LogY ^ 2) = N3.frac (125839128528881850084409) (6521697125450252311686201) := hBridge9.trans hBridge8
  have hInt11 : (11797857036799959961176338385054731084091634006612238306217042259041505551259524598861153938404005448809440265957581542831001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6521697125450252311686201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (76942050323371330482681332977574868640476607845734000623348667052022765492003320839830035976450248992141139054024604541176346020143087094965486717201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (31555750244526109809061619548415574296794488930843278453676126323254069482530050472471789660627996831761876353201049 : Int) * (125839128528881850084409 : Int) * (76942050323371330482681332977574868640476607845734000623348667052022765492003320839830035976450248992141139054024604541176346020143087094965486717201 : Int) = (3970948110846216001731071353750230164763107429626299051638833315745057507805651220020426540917976272550355643570948524569684438157997345041 : Int) * 11797857036799959961176338385054731084091634006612238306217042259041505551259524598861153938404005448809440265957581542831001 * 6521697125450252311686201 := rfl
  have hBridge15 : (q11EdgeS000G009082E2LogP5 * (q11EdgeS000G009082E2LogY ^ 2)) = N3.frac (3970948110846216001731071353750230164763107429626299051638833315745057507805651220020426540917976272550355643570948524569684438157997345041) (76942050323371330482681332977574868640476607845734000623348667052022765492003320839830035976450248992141139054024604541176346020143087094965486717201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (76942050323371330482681332977574868640476607845734000623348667052022765492003320839830035976450248992141139054024604541176346020143087094965486717201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (76942050323371330482681332977574868640476607845734000623348667052022765492003320839830035976450248992141139054024604541176346020143087094965486717201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3970948110846216001731071353750230164763107429626299051638833315745057507805651220020426540917976272550355643570948524569684438157997345041 : Int) * 76942050323371330482681332977574868640476607845734000623348667052022765492003320839830035976450248992141139054024604541176346020143087094965486717201 = (3970948110846216001731071353750230164763107429626299051638833315745057507805651220020426540917976272550355643570948524569684438157997345041 : Int) * 76942050323371330482681332977574868640476607845734000623348667052022765492003320839830035976450248992141139054024604541176346020143087094965486717201 := rfl
  have hBridge19 : (q11EdgeS000G009082E2LogP5 * (q11EdgeS000G009082E2LogY ^ 2)) = q11EdgeS000G009082E2LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G009082E2LogY ^ 2) 5 q11EdgeS000G009082E2LogP5 q11EdgeS000G009082E2LogP6 q11EdgeS000G009082E2LogP5_exact hBridge19
def q11EdgeS000G009082E2LogPositive : QI := ⟨((-1978920294289 : Rat) / 1099511627776), ((-1978920294255 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G009082E2LogPositive_exact : logPos q11EdgeS000G009082E2LogArgument q11EdgeS000G009082E2LogK = q11EdgeS000G009082E2LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G009082E2LogArgument q11EdgeS000G009082E2LogK q11EdgeS000G009082E2LogDown q11EdgeS000G009082E2LogUp q11EdgeS000G009082E2LogY q11EdgeS000G009082E2LogH0 q11EdgeS000G009082E2LogP6 q11EdgeS000G009082E2LogPositive
    q11EdgeS000G009082E2LogDown_exact q11EdgeS000G009082E2LogUp_exact q11EdgeS000G009082E2LogY_exact q11EdgeS000G009082E2LogH0_exact q11EdgeS000G009082E2LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G009082E2LogDown = N3.frac (1454249740373) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G009082E2LogUp = N3.frac (727124870187) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G009082E2LogY = N3.frac (354738112597) (2553761368149) := rfl
  have hBridge7 : q11EdgeS000G009082E2LogH0 = N3.frac (138537344337931815001292479024409313490157953680973706973610043384680142794184354656606901596788645537576636799513353448668844) (137641665429332866213723947825638529314402396743809446905865493022150898098027786986713462614713396902776803102838451333028345) := rfl
  have hBridge8 : q11EdgeS000G009082E2LogP6 = N3.frac (3970948110846216001731071353750230164763107429626299051638833315745057507805651220020426540917976272550355643570948524569684438157997345041) (76942050323371330482681332977574868640476607845734000623348667052022765492003320839830035976450248992141139054024604541176346020143087094965486717201) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1454249740373 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1454249740372 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G009082E2LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2553761368149 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2553761368148 rfl
  have hInt15 : (0 : Int) * 2553761368149 ≤ (354738112597 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 354738112597 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS000G009082E2LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2553761368149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137641665429332866213723947825638529314402396743809446905865493022150898098027786986713462614713396902776803102838451333028345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (351503967821120015898291246439408144321476507678795515776474036273216490289548523213808110371987647331954547829085111821558819158597183405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (354738112597 : Int) * (138537344337931815001292479024409313490157953680973706973610043384680142794184354656606901596788645537576636799513353448668844 : Int) * (351503967821120015898291246439408144321476507678795515776474036273216490289548523213808110371987647331954547829085111821558819158597183405 : Int) = (49144476054638616608037065124690171760287123224196361481000963677764719479353407798951200328608909634319982579502341690478946642637827868 : Int) * 2553761368149 * 137641665429332866213723947825638529314402396743809446905865493022150898098027786986713462614713396902776803102838451333028345 := rfl
  have hBridge21 : (q11EdgeS000G009082E2LogY * q11EdgeS000G009082E2LogH0) = N3.frac (49144476054638616608037065124690171760287123224196361481000963677764719479353407798951200328608909634319982579502341690478946642637827868) (351503967821120015898291246439408144321476507678795515776474036273216490289548523213808110371987647331954547829085111821558819158597183405) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (351503967821120015898291246439408144321476507678795515776474036273216490289548523213808110371987647331954547829085111821558819158597183405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (351503967821120015898291246439408144321476507678795515776474036273216490289548523213808110371987647331954547829085111821558819158597183405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (49144476054638616608037065124690171760287123224196361481000963677764719479353407798951200328608909634319982579502341690478946642637827868 : Int) * (351503967821120015898291246439408144321476507678795515776474036273216490289548523213808110371987647331954547829085111821558819158597183405 : Int) = (98288952109277233216074130249380343520574246448392722962001927355529438958706815597902400657217819268639965159004683380957893285275655736 : Int) * 1 * 351503967821120015898291246439408144321476507678795515776474036273216490289548523213808110371987647331954547829085111821558819158597183405 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS000G009082E2LogY * q11EdgeS000G009082E2LogH0)) = N3.frac (98288952109277233216074130249380343520574246448392722962001927355529438958706815597902400657217819268639965159004683380957893285275655736) (351503967821120015898291246439408144321476507678795515776474036273216490289548523213808110371987647331954547829085111821558819158597183405) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2553761368149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (76942050323371330482681332977574868640476607845734000623348667052022765492003320839830035976450248992141139054024604541176346020143087094965486717201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (196491635702001976803614709454794628475382497651552208965010110804629136160752985746775756367843479010602063619513129717783183818277241212383527248854912411830949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (354738112597 : Int) * (3970948110846216001731071353750230164763107429626299051638833315745057507805651220020426540917976272550355643570948524569684438157997345041 : Int) * (196491635702001976803614709454794628475382497651552208965010110804629136160752985746775756367843479010602063619513129717783183818277241212383527248854912411830949 : Int) = (1408646638062209408973459936800090366402401065202381326612650770138485063150201308880516490912128294713342420641465536866891739196050345461181317581477 : Int) * 2553761368149 * 76942050323371330482681332977574868640476607845734000623348667052022765492003320839830035976450248992141139054024604541176346020143087094965486717201 := rfl
  have hBridge31 : (q11EdgeS000G009082E2LogY * q11EdgeS000G009082E2LogP6) = N3.frac (1408646638062209408973459936800090366402401065202381326612650770138485063150201308880516490912128294713342420641465536866891739196050345461181317581477) (196491635702001976803614709454794628475382497651552208965010110804629136160752985746775756367843479010602063619513129717783183818277241212383527248854912411830949) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2553761368149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2553761368149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (6521697125450252311686201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (354738112597 : Int) * (354738112597 : Int) * (6521697125450252311686201 : Int) = (125839128528881850084409 : Int) * 2553761368149 * 2553761368149 := rfl
  have hBridge36 : (q11EdgeS000G009082E2LogY * q11EdgeS000G009082E2LogY) = N3.frac (125839128528881850084409) (6521697125450252311686201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS000G009082E2LogY ^ 2) = (q11EdgeS000G009082E2LogY * q11EdgeS000G009082E2LogY) := pow_two q11EdgeS000G009082E2LogY
  have hBridge38 : (q11EdgeS000G009082E2LogY ^ 2) = N3.frac (125839128528881850084409) (6521697125450252311686201) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (6521697125450252311686201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (6521697125450252311686201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 6521697125450252311686201 - (125839128528881850084409 : Int) * 1) * (6521697125450252311686201 : Int) = (6395857996921370461601792 : Int) * 1 * 6521697125450252311686201 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS000G009082E2LogY ^ 2)) = N3.frac (6395857996921370461601792) (6521697125450252311686201) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (196491635702001976803614709454794628475382497651552208965010110804629136160752985746775756367843479010602063619513129717783183818277241212383527248854912411830949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (6521697125450252311686201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (192700239731854502095280569856900442927226636494983772625379783004787379729417600594986376980459825174471775272006802214513719025793609215774822879964878505771008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (6395857996921370461601792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1408646638062209408973459936800090366402401065202381326612650770138485063150201308880516490912128294713342420641465536866891739196050345461181317581477 : Int) * 6521697125450252311686201 * (192700239731854502095280569856900442927226636494983772625379783004787379729417600594986376980459825174471775272006802214513719025793609215774822879964878505771008 : Int) = (1408646638062209408973459936800090366402401065202381326612650770138485063150201308880516490912128294713342420641465536866891739196050345461181317581477 : Int) * 196491635702001976803614709454794628475382497651552208965010110804629136160752985746775756367843479010602063619513129717783183818277241212383527248854912411830949 * (6395857996921370461601792 : Int) := rfl
  have hBridge49 : ((q11EdgeS000G009082E2LogY * q11EdgeS000G009082E2LogP6) / ((1 : Rat) - (q11EdgeS000G009082E2LogY ^ 2))) = N3.frac (1408646638062209408973459936800090366402401065202381326612650770138485063150201308880516490912128294713342420641465536866891739196050345461181317581477) (192700239731854502095280569856900442927226636494983772625379783004787379729417600594986376980459825174471775272006802214513719025793609215774822879964878505771008) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (192700239731854502095280569856900442927226636494983772625379783004787379729417600594986376980459825174471775272006802214513719025793609215774822879964878505771008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (96350119865927251047640284928450221463613318247491886312689891502393689864708800297493188490229912587235887636003401107256859512896804607887411439982439252885504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (1408646638062209408973459936800090366402401065202381326612650770138485063150201308880516490912128294713342420641465536866891739196050345461181317581477 : Int) * (96350119865927251047640284928450221463613318247491886312689891502393689864708800297493188490229912587235887636003401107256859512896804607887411439982439252885504 : Int) = (1408646638062209408973459936800090366402401065202381326612650770138485063150201308880516490912128294713342420641465536866891739196050345461181317581477 : Int) * 1 * 192700239731854502095280569856900442927226636494983772625379783004787379729417600594986376980459825174471775272006802214513719025793609215774822879964878505771008 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS000G009082E2LogY * q11EdgeS000G009082E2LogP6) / ((1 : Rat) - (q11EdgeS000G009082E2LogY ^ 2)))) = N3.frac (1408646638062209408973459936800090366402401065202381326612650770138485063150201308880516490912128294713342420641465536866891739196050345461181317581477) (96350119865927251047640284928450221463613318247491886312689891502393689864708800297493188490229912587235887636003401107256859512896804607887411439982439252885504) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (-3 : Rat) = N3.frac (-3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-3 : Int)
  have hBridge60 : (q11EdgeS000G009082E2LogK : Rat) = (-3 : Rat) := by simp only [q11EdgeS000G009082E2LogK, Int.cast_ofNat, Int.cast_neg]
  have hBridge61 : (q11EdgeS000G009082E2LogK : Rat) = N3.frac (-3) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (-3 : Int) * 1 < (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hBridge65 : (q11EdgeS000G009082E2LogK : Rat) < (0 : Rat) := by simpa only [hBridge61, hBridge1] using N3.lt hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((727124870187 : Int) * 1099511627776 - (1454249740373 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS000G009082E2LogUp - q11EdgeS000G009082E2LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1454249740373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1454249740373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1454249740373 : Int) = (1 : Int) * 1099511627776 * (1454249740373 : Int) := rfl
  have hBridge76 : ((q11EdgeS000G009082E2LogUp - q11EdgeS000G009082E2LogDown) / q11EdgeS000G009082E2LogDown) = N3.frac (1) (1454249740373) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (351503967821120015898291246439408144321476507678795515776474036273216490289548523213808110371987647331954547829085111821558819158597183405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (96350119865927251047640284928450221463613318247491886312689891502393689864708800297493188490229912587235887636003401107256859512896804607887411439982439252885504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (3372254195307453786667409972495757751226466138662216020944146202583779145264808010412261597158046940553256067260119038753990082951388161276059400399385373850992640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((98288952109277233216074130249380343520574246448392722962001927355529438958706815597902400657217819268639965159004683380957893285275655736 : Int) * 96350119865927251047640284928450221463613318247491886312689891502393689864708800297493188490229912587235887636003401107256859512896804607887411439982439252885504 - (1408646638062209408973459936800090366402401065202381326612650770138485063150201308880516490912128294713342420641465536866891739196050345461181317581477 : Int) * 351503967821120015898291246439408144321476507678795515776474036273216490289548523213808110371987647331954547829085111821558819158597183405) * (3372254195307453786667409972495757751226466138662216020944146202583779145264808010412261597158046940553256067260119038753990082951388161276059400399385373850992640 : Int) = (942963270486410960199421240931563366533354156761244188659240849609792600752113974241446085467454415790856749416010158835204688082836245601551507423090986453666673 : Int) * 351503967821120015898291246439408144321476507678795515776474036273216490289548523213808110371987647331954547829085111821558819158597183405 * 96350119865927251047640284928450221463613318247491886312689891502393689864708800297493188490229912587235887636003401107256859512896804607887411439982439252885504 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS000G009082E2LogY * q11EdgeS000G009082E2LogH0)) - ((2 : Rat) * ((q11EdgeS000G009082E2LogY * q11EdgeS000G009082E2LogP6) / ((1 : Rat) - (q11EdgeS000G009082E2LogY ^ 2))))) = N3.frac (942963270486410960199421240931563366533354156761244188659240849609792600752113974241446085467454415790856749416010158835204688082836245601551507423090986453666673) (3372254195307453786667409972495757751226466138662216020944146202583779145264808010412261597158046940553256067260119038753990082951388161276059400399385373850992640) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (-3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (-1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS000G009082E2LogK : Rat) * L2.hi) = N3.frac (-1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (3372254195307453786667409972495757751226466138662216020944146202583779145264808010412261597158046940553256067260119038753990082951388161276059400399385373850992640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (321603221445794466654530522584510588762899984232160188764967556246164240385514069596506271091274923377347571111690429568671234412325683715444507636965310464000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((942963270486410960199421240931563366533354156761244188659240849609792600752113974241446085467454415790856749416010158835204688082836245601551507423090986453666673 : Int) * 500000000000000000000 + (-1039720770839917964127 : Int) * 3372254195307453786667409972495757751226466138662216020944146202583779145264808010412261597158046940553256067260119038753990082951388161276059400399385373850992640) * (321603221445794466654530522584510588762899984232160188764967556246164240385514069596506271091274923377347571111690429568671234412325683715444507636965310464000000000000000000000 : Int) = (-578827113374711539450629392885020131631978350685595911670424414746814081745341670648937099248858518118949784262819196487691083440224955383402005112640290300146234575683464059231 : Int) * 3372254195307453786667409972495757751226466138662216020944146202583779145264808010412261597158046940553256067260119038753990082951388161276059400399385373850992640 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS000G009082E2LogY * q11EdgeS000G009082E2LogH0)) - ((2 : Rat) * ((q11EdgeS000G009082E2LogY * q11EdgeS000G009082E2LogP6) / ((1 : Rat) - (q11EdgeS000G009082E2LogY ^ 2))))) + ((q11EdgeS000G009082E2LogK : Rat) * L2.hi)) = N3.frac (-578827113374711539450629392885020131631978350685595911670424414746814081745341670648937099248858518118949784262819196487691083440224955383402005112640290300146234575683464059231) (321603221445794466654530522584510588762899984232160188764967556246164240385514069596506271091274923377347571111690429568671234412325683715444507636965310464000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (351503967821120015898291246439408144321476507678795515776474036273216490289548523213808110371987647331954547829085111821558819158597183405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (96350119865927251047640284928450221463613318247491886312689891502393689864708800297493188490229912587235887636003401107256859512896804607887411439982439252885504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3372254195307453786667409972495757751226466138662216020944146202583779145264808010412261597158046940553256067260119038753990082951388161276059400399385373850992640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((98288952109277233216074130249380343520574246448392722962001927355529438958706815597902400657217819268639965159004683380957893285275655736 : Int) * 96350119865927251047640284928450221463613318247491886312689891502393689864708800297493188490229912587235887636003401107256859512896804607887411439982439252885504 + (1408646638062209408973459936800090366402401065202381326612650770138485063150201308880516490912128294713342420641465536866891739196050345461181317581477 : Int) * 351503967821120015898291246439408144321476507678795515776474036273216490289548523213808110371987647331954547829085111821558819158597183405) * (3372254195307453786667409972495757751226466138662216020944146202583779145264808010412261597158046940553256067260119038753990082951388161276059400399385373850992640 : Int) = (942963270585016224863775899559705562109360482409412263223407542472678154661807928661960177089090570154705730045944128280107275663518667345275031605373678684370063 : Int) * 351503967821120015898291246439408144321476507678795515776474036273216490289548523213808110371987647331954547829085111821558819158597183405 * 96350119865927251047640284928450221463613318247491886312689891502393689864708800297493188490229912587235887636003401107256859512896804607887411439982439252885504 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS000G009082E2LogY * q11EdgeS000G009082E2LogH0)) + ((2 : Rat) * ((q11EdgeS000G009082E2LogY * q11EdgeS000G009082E2LogP6) / ((1 : Rat) - (q11EdgeS000G009082E2LogY ^ 2))))) = N3.frac (942963270585016224863775899559705562109360482409412263223407542472678154661807928661960177089090570154705730045944128280107275663518667345275031605373678684370063) (3372254195307453786667409972495757751226466138662216020944146202583779145264808010412261597158046940553256067260119038753990082951388161276059400399385373850992640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (3372254195307453786667409972495757751226466138662216020944146202583779145264808010412261597158046940553256067260119038753990082951388161276059400399385373850992640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1454249740373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3372254195307453786667409972495757751226466138662216020944146202583779145264808010412261597158046940553256067260119038753990082951388161276059400399385373850992640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((942963270585016224863775899559705562109360482409412263223407542472678154661807928661960177089090570154705730045944128280107275663518667345275031605373678684370063 : Int) * 1454249740373 + (1 : Int) * 3372254195307453786667409972495757751226466138662216020944146202583779145264808010412261597158046940553256067260119038753990082951388161276059400399385373850992640) * (3372254195307453786667409972495757751226466138662216020944146202583779145264808010412261597158046940553256067260119038753990082951388161276059400399385373850992640 : Int) = (942963270587335121062748233915736273352737636086913892219369479798140797398939319453417220255004276624594618887887260089926496173533282051491817228355600869913743 : Int) * 3372254195307453786667409972495757751226466138662216020944146202583779145264808010412261597158046940553256067260119038753990082951388161276059400399385373850992640 * 1454249740373 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS000G009082E2LogY * q11EdgeS000G009082E2LogH0)) + ((2 : Rat) * ((q11EdgeS000G009082E2LogY * q11EdgeS000G009082E2LogP6) / ((1 : Rat) - (q11EdgeS000G009082E2LogY ^ 2))))) + ((q11EdgeS000G009082E2LogUp - q11EdgeS000G009082E2LogDown) / q11EdgeS000G009082E2LogDown)) = N3.frac (942963270587335121062748233915736273352737636086913892219369479798140797398939319453417220255004276624594618887887260089926496173533282051491817228355600869913743) (3372254195307453786667409972495757751226466138662216020944146202583779145264808010412261597158046940553256067260119038753990082951388161276059400399385373850992640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (-3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (-2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS000G009082E2LogK : Rat) * L2.lo) = N3.frac (-2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (3372254195307453786667409972495757751226466138662216020944146202583779145264808010412261597158046940553256067260119038753990082951388161276059400399385373850992640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (321603221445794466654530522584510588762899984232160188764967556246164240385514069596506271091274923377347571111690429568671234412325683715444507636965310464000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((942963270587335121062748233915736273352737636086913892219369479798140797398939319453417220255004276624594618887887260089926496173533282051491817228355600869913743 : Int) * 1000000000000000000000 + (-2079441541679835928251 : Int) * 3372254195307453786667409972495757751226466138662216020944146202583779145264808010412261597158046940553256067260119038753990082951388161276059400399385373850992640) * (321603221445794466654530522584510588762899984232160188764967556246164240385514069596506271091274923377347571111690429568671234412325683715444507636965310464000000000000000000000 : Int) = (-578827113365086661437643805233758299568362007259544106478067539460298383816945657024772282180439606674765037113985803192748077278298934421049034984188105727919209715187118909089 : Int) * 3372254195307453786667409972495757751226466138662216020944146202583779145264808010412261597158046940553256067260119038753990082951388161276059400399385373850992640 * 1000000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS000G009082E2LogY * q11EdgeS000G009082E2LogH0)) + ((2 : Rat) * ((q11EdgeS000G009082E2LogY * q11EdgeS000G009082E2LogP6) / ((1 : Rat) - (q11EdgeS000G009082E2LogY ^ 2))))) + ((q11EdgeS000G009082E2LogUp - q11EdgeS000G009082E2LogDown) / q11EdgeS000G009082E2LogDown)) + ((q11EdgeS000G009082E2LogK : Rat) * L2.lo)) = N3.frac (-578827113365086661437643805233758299568362007259544106478067539460298383816945657024772282180439606674765037113985803192748077278298934421049034984188105727919209715187118909089) (321603221445794466654530522584510588762899984232160188764967556246164240385514069596506271091274923377347571111690429568671234412325683715444507636965310464000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (321603221445794466654530522584510588762899984232160188764967556246164240385514069596506271091274923377347571111690429568671234412325683715444507636965310464000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (-1978920294289 : Int) * 321603221445794466654530522584510588762899984232160188764967556246164240385514069596506271091274923377347571111690429568671234412325683715444507636965310464000000000000000000000 ≤ (-578827113374711539450629392885020131631978350685595911670424414746814081745341670648937099248858518118949784262819196487691083440224955383402005112640290300146234575683464059231 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 289636637578974489353537450508389504268574011640324365154808781270294017972105234831688383216914334169416845338101436725667297859267173410700337228161150949141764508530711199744 rfl
  have hInt114 : (-578827113374711539450629392885020131631978350685595911670424414746814081745341670648937099248858518118949784262819196487691083440224955383402005112640290300146234575683464059231 : Int) * 1099511627776 < ((-1978920294289 : Int)+1) * 321603221445794466654530522584510588762899984232160188764967556246164240385514069596506271091274923377347571111690429568671234412325683715444507636965310464000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31966583866819977300993072076121084494325972591835823610158774975870222413408834764817887874360589207930725773588992843003936553058510304744170408804159514858235491469288800255 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS000G009082E2LogY * q11EdgeS000G009082E2LogH0)) - ((2 : Rat) * ((q11EdgeS000G009082E2LogY * q11EdgeS000G009082E2LogP6) / ((1 : Rat) - (q11EdgeS000G009082E2LogY ^ 2))))) + ((q11EdgeS000G009082E2LogK : Rat) * L2.hi))) = N3.frac (-1978920294289) 1099511627776 := root129_rdn_cert (-1978920294289 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (321603221445794466654530522584510588762899984232160188764967556246164240385514069596506271091274923377347571111690429568671234412325683715444507636965310464000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((-1978920294255 : Int)-1) * 321603221445794466654530522584510588762899984232160188764967556246164240385514069596506271091274923377347571111690429568671234412325683715444507636965310464000000000000000000000 < (-578827113365086661437643805233758299568362007259544106478067539460298383816945657024772282180439606674765037113985803192748077278298934421049034984188105727919209715187118909089 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 259395621070973033820851797866295020628131543930594876092780837774286117905072041553527121862408169601726199800706035205594105859931811803796855600836251419097539839884248743935 rfl
  have hInt118 : (-578827113365086661437643805233758299568362007259544106478067539460298383816945657024772282180439606674765037113985803192748077278298934421049034984188105727919209715187118909089 : Int) * 1099511627776 ≤ (-1978920294255 : Int) * 321603221445794466654530522584510588762899984232160188764967556246164240385514069596506271091274923377347571111690429568671234412325683715444507636965310464000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 62207600374821432833678724718215568134768440301565312672186718471878122480442028042979149228866753775621371310984394363077128552393871911647652036129059044902460160115751256064 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS000G009082E2LogY * q11EdgeS000G009082E2LogH0)) + ((2 : Rat) * ((q11EdgeS000G009082E2LogY * q11EdgeS000G009082E2LogP6) / ((1 : Rat) - (q11EdgeS000G009082E2LogY ^ 2))))) + ((q11EdgeS000G009082E2LogUp - q11EdgeS000G009082E2LogDown) / q11EdgeS000G009082E2LogDown)) + ((q11EdgeS000G009082E2LogK : Rat) * L2.lo))) = N3.frac (-1978920294255) 1099511627776 := root129_rup_cert (-1978920294255 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS000G009082E2LogPositive.lo = N3.frac (-1978920294289) (1099511627776) := rfl
  have hBridge121 : q11EdgeS000G009082E2LogPositive.hi = N3.frac (-1978920294255) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (-1978920294289 : Int) * 1099511627776 = (-1978920294289 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS000G009082E2LogY * q11EdgeS000G009082E2LogH0)) - ((2 : Rat) * ((q11EdgeS000G009082E2LogY * q11EdgeS000G009082E2LogP6) / ((1 : Rat) - (q11EdgeS000G009082E2LogY ^ 2))))) + ((q11EdgeS000G009082E2LogK : Rat) * L2.hi))) = q11EdgeS000G009082E2LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (-1978920294255 : Int) * 1099511627776 = (-1978920294255 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS000G009082E2LogY * q11EdgeS000G009082E2LogH0)) + ((2 : Rat) * ((q11EdgeS000G009082E2LogY * q11EdgeS000G009082E2LogP6) / ((1 : Rat) - (q11EdgeS000G009082E2LogY ^ 2))))) + ((q11EdgeS000G009082E2LogUp - q11EdgeS000G009082E2LogDown) / q11EdgeS000G009082E2LogDown)) + ((q11EdgeS000G009082E2LogK : Rat) * L2.lo))) = q11EdgeS000G009082E2LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge65), abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS000G009082E2LogValue : QI := ⟨((-1978920294289 : Rat) / 1099511627776), ((-1978920294255 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G009082E2LogValue_exact : logI q11EdgeS000G009082E2LogArgument = q11EdgeS000G009082E2LogValue := by
  refine q11LogI082_exact q11EdgeS000G009082E2LogArgument q11EdgeS000G009082E2LogK q11EdgeS000G009082E2LogPositive q11EdgeS000G009082E2LogValue q11EdgeS000G009082E2LogK_exact q11EdgeS000G009082E2LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G009082E2LogArgument = N3.frac (258354078981093824199631084722138248926321) (1562665922017164178753632733461558025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1562665922017164178753632733461558025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1562665922017164178753632733461558024999999 rfl
  have hInt7 : (0 : Int) * 1562665922017164178753632733461558025000000 < (258354078981093824199631084722138248926321 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 258354078981093824199631084722138248926320 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G009082E2LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G009082E2LogPositive.lo = N3.frac (-1978920294289) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G009082E2LogPositive.hi = N3.frac (-1978920294255) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G009082E2LogValue.lo = N3.frac (-1978920294289) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G009082E2LogValue.hi = N3.frac (-1978920294255) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (-1978920294289 : Int) * 1099511627776 = (-1978920294289 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G009082E2LogPositive.lo = q11EdgeS000G009082E2LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (-1978920294255 : Int) * 1099511627776 = (-1978920294255 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G009082E2LogPositive.hi = q11EdgeS000G009082E2LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G009082E2AtanMagnitude : Rat := ((507857297579772612889 : Rat) / 20857715025000000000)
def q11EdgeS000G009082E2AtanReduced : Rat := ((20857715025000000000 : Rat) / 507857297579772612889)
def q11EdgeS000G009082E2AtanRatio : Rat := ((20857715025000000000 : Rat) / 507857297579772612889)
def q11EdgeS000G009082E2AtanDown : Rat := ((11289244197 : Rat) / 274877906944)
def q11EdgeS000G009082E2AtanUp : Rat := ((45156976789 : Rat) / 1099511627776)
def q11EdgeS000G009082E2AtanIndex : Nat := 0
theorem q11EdgeS000G009082E2AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G009082E2AtanArgument = q11EdgeS000G009082E2AtanMagnitude := by
  have hBridge1 : q11EdgeS000G009082E2AtanArgument = N3.frac (507857297579772612889) (20857715025000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (20857715025000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20857715024999999999 rfl
  have hInt5 : (0 : Int) * 20857715025000000000 ≤ (507857297579772612889 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 507857297579772612889 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G009082E2AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G009082E2AtanMagnitude = N3.frac (507857297579772612889) (20857715025000000000) := rfl
  have hInt8 : (20857715025000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (20857715025000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (507857297579772612889 : Int) * 20857715025000000000 = (507857297579772612889 : Int) * 20857715025000000000 := rfl
  have hBridge11 : q11EdgeS000G009082E2AtanArgument = q11EdgeS000G009082E2AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G009082E2AtanReduced_exact : q11AtanPArg082 q11EdgeS000G009082E2AtanMagnitude = q11EdgeS000G009082E2AtanReduced := by
  have hBridge1 : q11EdgeS000G009082E2AtanMagnitude = N3.frac (507857297579772612889) (20857715025000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (20857715025000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20857715024999999999 rfl
  have hInt5 : (1 : Int) * 20857715025000000000 < (507857297579772612889 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 486999582554772612888 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G009082E2AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (20857715025000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (507857297579772612889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (507857297579772612889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 20857715025000000000 * (507857297579772612889 : Int) = (20857715025000000000 : Int) * 1 * (507857297579772612889 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G009082E2AtanMagnitude) = N3.frac (20857715025000000000) (507857297579772612889) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G009082E2AtanReduced = N3.frac (20857715025000000000) (507857297579772612889) := rfl
  have hInt14 : (507857297579772612889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (507857297579772612889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (20857715025000000000 : Int) * 507857297579772612889 = (20857715025000000000 : Int) * 507857297579772612889 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G009082E2AtanMagnitude) = q11EdgeS000G009082E2AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G009082E2AtanIndex_exact : atIdx q11EdgeS000G009082E2AtanReduced = q11EdgeS000G009082E2AtanIndex := by
  have hBridge1 : q11EdgeS000G009082E2AtanReduced = N3.frac (20857715025000000000) (507857297579772612889) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (507857297579772612889 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 507857297579772612888 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (20857715025000000000 : Int) * 8 < (1 : Int) * 507857297579772612889 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 340995577379772612888 rfl
  have hBridge13 : q11EdgeS000G009082E2AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G009082E2AtanIndex]
theorem q11EdgeS000G009082E2AtanRatio_exact : (q11EdgeS000G009082E2AtanReduced - (q11EdgeS000G009082E2AtanIndex : Rat) / 4) / (1 + q11EdgeS000G009082E2AtanReduced * ((q11EdgeS000G009082E2AtanIndex : Rat) / 4)) = q11EdgeS000G009082E2AtanRatio := by
  have hBridge1 : q11EdgeS000G009082E2AtanReduced = N3.frac (20857715025000000000) (507857297579772612889) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G009082E2AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G009082E2AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G009082E2AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G009082E2AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (507857297579772612889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (507857297579772612889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((20857715025000000000 : Int) * 1 - (0 : Int) * 507857297579772612889) * (507857297579772612889 : Int) = (20857715025000000000 : Int) * 507857297579772612889 * 1 := rfl
  have hBridge16 : (q11EdgeS000G009082E2AtanReduced - ((q11EdgeS000G009082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (20857715025000000000) (507857297579772612889) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (507857297579772612889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (20857715025000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 507857297579772612889 * 1 := rfl
  have hBridge22 : (q11EdgeS000G009082E2AtanReduced * ((q11EdgeS000G009082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G009082E2AtanReduced * ((q11EdgeS000G009082E2AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (507857297579772612889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (507857297579772612889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (20857715025000000000 : Int) * 1 * (507857297579772612889 : Int) = (20857715025000000000 : Int) * 507857297579772612889 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G009082E2AtanReduced - ((q11EdgeS000G009082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G009082E2AtanReduced * ((q11EdgeS000G009082E2AtanIndex : Rat) / (4 : Rat))))) = N3.frac (20857715025000000000) (507857297579772612889) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G009082E2AtanRatio = N3.frac (20857715025000000000) (507857297579772612889) := rfl
  have hInt35 : (507857297579772612889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (507857297579772612889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (20857715025000000000 : Int) * 507857297579772612889 = (20857715025000000000 : Int) * 507857297579772612889 := rfl
  have hBridge38 : ((q11EdgeS000G009082E2AtanReduced - ((q11EdgeS000G009082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G009082E2AtanReduced * ((q11EdgeS000G009082E2AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G009082E2AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G009082E2AtanDown_exact : rdn q11EdgeS000G009082E2AtanRatio = q11EdgeS000G009082E2AtanDown := by
  have hBridge1 : q11EdgeS000G009082E2AtanRatio = N3.frac (20857715025000000000) (507857297579772612889) := rfl
  have hInt2 : 0 < (507857297579772612889 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (45156976788 : Int) * 507857297579772612889 ≤ (20857715025000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 399482075853317379468 rfl
  have hInt4 : (20857715025000000000 : Int) * 1099511627776 < ((45156976788 : Int)+1) * 507857297579772612889 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 108375221726455233420 rfl
  have hBridge5 : (rdn q11EdgeS000G009082E2AtanRatio) = N3.frac (45156976788) 1099511627776 := root129_rdn_cert (45156976788 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G009082E2AtanDown = N3.frac (11289244197) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (45156976788 : Int) * 274877906944 = (11289244197 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G009082E2AtanRatio) = q11EdgeS000G009082E2AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G009082E2AtanUp_exact : rup q11EdgeS000G009082E2AtanRatio = q11EdgeS000G009082E2AtanUp := by
  have hBridge1 : q11EdgeS000G009082E2AtanRatio = N3.frac (20857715025000000000) (507857297579772612889) := rfl
  have hInt2 : 0 < (507857297579772612889 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((45156976789 : Int)-1) * 507857297579772612889 < (20857715025000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 399482075853317379467 rfl
  have hInt4 : (20857715025000000000 : Int) * 1099511627776 ≤ (45156976789 : Int) * 507857297579772612889 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 108375221726455233421 rfl
  have hBridge5 : (rup q11EdgeS000G009082E2AtanRatio) = N3.frac (45156976789) 1099511627776 := root129_rup_cert (45156976789 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G009082E2AtanUp = N3.frac (45156976789) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (45156976789 : Int) * 1099511627776 = (45156976789 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G009082E2AtanRatio) = q11EdgeS000G009082E2AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G009082E2AtanH0 : Rat := ((12306210889215226046141521863340531173257991675151142019247088356143399455516399415709381912826747156712292219720841 : Rat) / (5 * 2 ^ 380))
def q11EdgeS000G009082E2AtanH1 : Rat := ((162798150220716930773581746996581070282635495677746363056819562725749852903200292645116306413 : Rat) / (15 * 2 ^ 304))
def q11EdgeS000G009082E2AtanH2 : Rat := ((430840117588623146964818597757335533872034589374725978235873456164121 : Rat) / (5 * 2 ^ 228))
def q11EdgeS000G009082E2AtanH3 : Rat := ((5701511398264244084164657098862507732913909541 : Rat) / (7 * 2 ^ 152))
def q11EdgeS000G009082E2AtanH4 : Rat := ((75453588879472915821565 : Rat) / (9 * 2 ^ 76))
def q11EdgeS000G009082E2AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G009082E2AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G009082E2AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G009082E2AtanP1 : Rat := ((127447034539498174809 : Rat) / (1 * 2 ^ 76))
def q11EdgeS000G009082E2AtanP2 : Rat := ((16242746612912040746699413634242322186481 : Rat) / (1 * 2 ^ 152))
def q11EdgeS000G009082E2AtanP3 : Rat := ((2070089888592117847605098372527115946563660670582225634557129 : Rat) / (1 * 2 ^ 228))
def q11EdgeS000G009082E2AtanP4 : Rat := ((263826817531265572041747520303592195744916446679969017547801723805968932539163361 : Rat) / (1 * 2 ^ 304))
def q11EdgeS000G009082E2AtanP5 : Rat := ((33623945526353085946818905047929691647826680877820277622410335626865854851806623165557957171385973049 : Rat) / (1 * 2 ^ 380))
def q11EdgeS000G009082E2AtanP6 : Rat := ((4285272146851326882013881861879773954064028332103376713189310914208626062688499221639242970628347660368311526799964722641 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS000G009082E2AtanH6_exact : hsum (-q11EdgeS000G009082E2AtanDown ^ 2) 6 0 = q11EdgeS000G009082E2AtanH6 := by
  have hBridge1 : q11EdgeS000G009082E2AtanDown = N3.frac (11289244197) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11289244197 : Int) * (11289244197 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (127447034539498174809 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G009082E2AtanDown * q11EdgeS000G009082E2AtanDown) = N3.frac (127447034539498174809) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082E2AtanDown ^ 2) = (q11EdgeS000G009082E2AtanDown * q11EdgeS000G009082E2AtanDown) := pow_two q11EdgeS000G009082E2AtanDown
  have hBridge8 : (q11EdgeS000G009082E2AtanDown ^ 2) = N3.frac (127447034539498174809) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G009082E2AtanDown ^ 2)) = N3.frac (-127447034539498174809) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (127447034539498174809) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G009082E2AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G009082E2AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G009082E2AtanH5_exact : hsum (-q11EdgeS000G009082E2AtanDown ^ 2) 5 1 = q11EdgeS000G009082E2AtanH5 := by
  have hBridge1 : q11EdgeS000G009082E2AtanDown = N3.frac (11289244197) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11289244197 : Int) * (11289244197 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (127447034539498174809 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G009082E2AtanDown * q11EdgeS000G009082E2AtanDown) = N3.frac (127447034539498174809) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082E2AtanDown ^ 2) = (q11EdgeS000G009082E2AtanDown * q11EdgeS000G009082E2AtanDown) := pow_two q11EdgeS000G009082E2AtanDown
  have hBridge8 : (q11EdgeS000G009082E2AtanDown ^ 2) = N3.frac (127447034539498174809) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G009082E2AtanDown ^ 2)) = N3.frac (-127447034539498174809) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (127447034539498174809) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G009082E2AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G009082E2AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-127447034539498174809 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G009082E2AtanDown ^ 2)) * q11EdgeS000G009082E2AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G009082E2AtanDown ^ 2)) * q11EdgeS000G009082E2AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G009082E2AtanDown ^ 2)) * q11EdgeS000G009082E2AtanH6)) = q11EdgeS000G009082E2AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G009082E2AtanDown ^ 2) 5 0 q11EdgeS000G009082E2AtanH6 q11EdgeS000G009082E2AtanH5 q11EdgeS000G009082E2AtanH6_exact hBridge33
private theorem root158SharedFracBridge_6b0598776f75190b : q11EdgeS000G009082E2AtanH4 = N3.frac (75453588879472915821565) (((9 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS000G009082E2AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G009082E2AtanH4_exact : hsum (-q11EdgeS000G009082E2AtanDown ^ 2) 4 2 = q11EdgeS000G009082E2AtanH4 := by
  have hBridge1 : q11EdgeS000G009082E2AtanDown = N3.frac (11289244197) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11289244197 : Int) * (11289244197 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (127447034539498174809 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G009082E2AtanDown * q11EdgeS000G009082E2AtanDown) = N3.frac (127447034539498174809) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082E2AtanDown ^ 2) = (q11EdgeS000G009082E2AtanDown * q11EdgeS000G009082E2AtanDown) := pow_two q11EdgeS000G009082E2AtanDown
  have hBridge8 : (q11EdgeS000G009082E2AtanDown ^ 2) = N3.frac (127447034539498174809) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G009082E2AtanDown ^ 2)) = N3.frac (-127447034539498174809) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (127447034539498174809) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G009082E2AtanH4 = N3.frac (75453588879472915821565) (((9 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_6b0598776f75190b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G009082E2AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-127447034539498174809 : Int) * (1 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (-11586094049045288619 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G009082E2AtanDown ^ 2)) * q11EdgeS000G009082E2AtanH5) = N3.frac (-11586094049045288619) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 76 : Nat) : Int) + (-11586094049045288619 : Int) * 9) * (((9 * 2 ^ 76 : Nat) : Int) : Int) = (75453588879472915821565 : Int) * 9 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G009082E2AtanDown ^ 2)) * q11EdgeS000G009082E2AtanH5)) = N3.frac (75453588879472915821565) (((9 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (75453588879472915821565 : Int) * ((9 * 2 ^ 76 : Nat) : Int) = (75453588879472915821565 : Int) * ((9 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G009082E2AtanDown ^ 2)) * q11EdgeS000G009082E2AtanH5)) = q11EdgeS000G009082E2AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G009082E2AtanDown ^ 2) 4 1 q11EdgeS000G009082E2AtanH5 q11EdgeS000G009082E2AtanH4 q11EdgeS000G009082E2AtanH5_exact hBridge33
private theorem root158SharedFracBridge_32ca32be0bfadf17 : q11EdgeS000G009082E2AtanH3 = N3.frac (5701511398264244084164657098862507732913909541) (((7 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS000G009082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G009082E2AtanH3_exact : hsum (-q11EdgeS000G009082E2AtanDown ^ 2) 3 3 = q11EdgeS000G009082E2AtanH3 := by
  have hBridge1 : q11EdgeS000G009082E2AtanDown = N3.frac (11289244197) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11289244197 : Int) * (11289244197 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (127447034539498174809 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G009082E2AtanDown * q11EdgeS000G009082E2AtanDown) = N3.frac (127447034539498174809) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082E2AtanDown ^ 2) = (q11EdgeS000G009082E2AtanDown * q11EdgeS000G009082E2AtanDown) := pow_two q11EdgeS000G009082E2AtanDown
  have hBridge8 : (q11EdgeS000G009082E2AtanDown ^ 2) = N3.frac (127447034539498174809) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G009082E2AtanDown ^ 2)) = N3.frac (-127447034539498174809) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (127447034539498174809) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G009082E2AtanH3 = N3.frac (5701511398264244084164657098862507732913909541) (((7 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_32ca32be0bfadf17
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G009082E2AtanH4 = N3.frac (75453588879472915821565) (((9 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_6b0598776f75190b
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-127447034539498174809 : Int) * (75453588879472915821565 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (-1068481794227920009783825562210401802439565 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((9 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G009082E2AtanDown ^ 2)) * q11EdgeS000G009082E2AtanH4) = N3.frac (-1068481794227920009783825562210401802439565) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((7 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 152 : Nat) : Int) + (-1068481794227920009783825562210401802439565 : Int) * 7) * (((7 * 2 ^ 152 : Nat) : Int) : Int) = (5701511398264244084164657098862507732913909541 : Int) * 7 * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G009082E2AtanDown ^ 2)) * q11EdgeS000G009082E2AtanH4)) = N3.frac (5701511398264244084164657098862507732913909541) (((7 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((7 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt31 : (((7 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt32 : (5701511398264244084164657098862507732913909541 : Int) * ((7 * 2 ^ 152 : Nat) : Int) = (5701511398264244084164657098862507732913909541 : Int) * ((7 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G009082E2AtanDown ^ 2)) * q11EdgeS000G009082E2AtanH4)) = q11EdgeS000G009082E2AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G009082E2AtanDown ^ 2) 3 2 q11EdgeS000G009082E2AtanH4 q11EdgeS000G009082E2AtanH3 q11EdgeS000G009082E2AtanH4_exact hBridge33
private theorem root158SharedFracBridge_9f5c7c270615b734 : q11EdgeS000G009082E2AtanH2 = N3.frac (430840117588623146964818597757335533872034589374725978235873456164121) (((5 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS000G009082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G009082E2AtanH2_exact : hsum (-q11EdgeS000G009082E2AtanDown ^ 2) 2 4 = q11EdgeS000G009082E2AtanH2 := by
  have hBridge1 : q11EdgeS000G009082E2AtanDown = N3.frac (11289244197) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11289244197 : Int) * (11289244197 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (127447034539498174809 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G009082E2AtanDown * q11EdgeS000G009082E2AtanDown) = N3.frac (127447034539498174809) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082E2AtanDown ^ 2) = (q11EdgeS000G009082E2AtanDown * q11EdgeS000G009082E2AtanDown) := pow_two q11EdgeS000G009082E2AtanDown
  have hBridge8 : (q11EdgeS000G009082E2AtanDown ^ 2) = N3.frac (127447034539498174809) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G009082E2AtanDown ^ 2)) = N3.frac (-127447034539498174809) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (127447034539498174809) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G009082E2AtanH2 = N3.frac (430840117588623146964818597757335533872034589374725978235873456164121) (((5 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_9f5c7c270615b734
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G009082E2AtanH3 = N3.frac (5701511398264244084164657098862507732913909541) (((7 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_32ca32be0bfadf17
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((7 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt22 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-127447034539498174809 : Int) * (5701511398264244084164657098862507732913909541 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (-103805817157417949970728726995711381231944277184636292356861564667 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((7 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G009082E2AtanDown ^ 2)) * q11EdgeS000G009082E2AtanH3) = N3.frac (-103805817157417949970728726995711381231944277184636292356861564667) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((5 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 228 : Nat) : Int) + (-103805817157417949970728726995711381231944277184636292356861564667 : Int) * 5) * (((5 * 2 ^ 228 : Nat) : Int) : Int) = (430840117588623146964818597757335533872034589374725978235873456164121 : Int) * 5 * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G009082E2AtanDown ^ 2)) * q11EdgeS000G009082E2AtanH3)) = N3.frac (430840117588623146964818597757335533872034589374725978235873456164121) (((5 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((5 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt31 : (((5 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt32 : (430840117588623146964818597757335533872034589374725978235873456164121 : Int) * ((5 * 2 ^ 228 : Nat) : Int) = (430840117588623146964818597757335533872034589374725978235873456164121 : Int) * ((5 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G009082E2AtanDown ^ 2)) * q11EdgeS000G009082E2AtanH3)) = q11EdgeS000G009082E2AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G009082E2AtanDown ^ 2) 2 3 q11EdgeS000G009082E2AtanH3 q11EdgeS000G009082E2AtanH2 q11EdgeS000G009082E2AtanH3_exact hBridge33
private theorem root158SharedFracBridge_ce36c4c2c6d5946b : q11EdgeS000G009082E2AtanH1 = N3.frac (162798150220716930773581746996581070282635495677746363056819562725749852903200292645116306413) (((15 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS000G009082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G009082E2AtanH1_exact : hsum (-q11EdgeS000G009082E2AtanDown ^ 2) 1 5 = q11EdgeS000G009082E2AtanH1 := by
  have hBridge1 : q11EdgeS000G009082E2AtanDown = N3.frac (11289244197) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11289244197 : Int) * (11289244197 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (127447034539498174809 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G009082E2AtanDown * q11EdgeS000G009082E2AtanDown) = N3.frac (127447034539498174809) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082E2AtanDown ^ 2) = (q11EdgeS000G009082E2AtanDown * q11EdgeS000G009082E2AtanDown) := pow_two q11EdgeS000G009082E2AtanDown
  have hBridge8 : (q11EdgeS000G009082E2AtanDown ^ 2) = N3.frac (127447034539498174809) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G009082E2AtanDown ^ 2)) = N3.frac (-127447034539498174809) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (127447034539498174809) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G009082E2AtanH1 = N3.frac (162798150220716930773581746996581070282635495677746363056819562725749852903200292645116306413) (((15 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_ce36c4c2c6d5946b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G009082E2AtanH2 = N3.frac (430840117588623146964818597757335533872034589374725978235873456164121) (((5 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_9f5c7c270615b734
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((5 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt22 : (((5 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt23 : (-127447034539498174809 : Int) * (430840117588623146964818597757335533872034589374725978235873456164121 : Int) * (((5 * 2 ^ 304 : Nat) : Int) : Int) = (-54909295347318709297969358723060867160658605176178998023891074200217025955547949851827889 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((5 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G009082E2AtanDown ^ 2)) * q11EdgeS000G009082E2AtanH2) = N3.frac (-54909295347318709297969358723060867160658605176178998023891074200217025955547949851827889) (((5 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((5 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt27 : (((15 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 15 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 14)
  have hInt28 : ((1 : Int) * ((5 * 2 ^ 304 : Nat) : Int) + (-54909295347318709297969358723060867160658605176178998023891074200217025955547949851827889 : Int) * 3) * (((15 * 2 ^ 304 : Nat) : Int) : Int) = (162798150220716930773581746996581070282635495677746363056819562725749852903200292645116306413 : Int) * 3 * ((5 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G009082E2AtanDown ^ 2)) * q11EdgeS000G009082E2AtanH2)) = N3.frac (162798150220716930773581746996581070282635495677746363056819562725749852903200292645116306413) (((15 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((15 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 15 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 14)
  have hInt31 : (((15 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 15 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 14)
  have hInt32 : (162798150220716930773581746996581070282635495677746363056819562725749852903200292645116306413 : Int) * ((15 * 2 ^ 304 : Nat) : Int) = (162798150220716930773581746996581070282635495677746363056819562725749852903200292645116306413 : Int) * ((15 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G009082E2AtanDown ^ 2)) * q11EdgeS000G009082E2AtanH2)) = q11EdgeS000G009082E2AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G009082E2AtanDown ^ 2) 1 4 q11EdgeS000G009082E2AtanH2 q11EdgeS000G009082E2AtanH1 q11EdgeS000G009082E2AtanH2_exact hBridge33
private theorem root158SharedFracBridge_268389301788d102 : q11EdgeS000G009082E2AtanH0 = N3.frac (12306210889215226046141521863340531173257991675151142019247088356143399455516399415709381912826747156712292219720841) (((5 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS000G009082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G009082E2AtanH0_exact : hsum (-q11EdgeS000G009082E2AtanDown ^ 2) 0 6 = q11EdgeS000G009082E2AtanH0 := by
  have hBridge1 : q11EdgeS000G009082E2AtanDown = N3.frac (11289244197) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11289244197 : Int) * (11289244197 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (127447034539498174809 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G009082E2AtanDown * q11EdgeS000G009082E2AtanDown) = N3.frac (127447034539498174809) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082E2AtanDown ^ 2) = (q11EdgeS000G009082E2AtanDown * q11EdgeS000G009082E2AtanDown) := pow_two q11EdgeS000G009082E2AtanDown
  have hBridge8 : (q11EdgeS000G009082E2AtanDown ^ 2) = N3.frac (127447034539498174809) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G009082E2AtanDown ^ 2)) = N3.frac (-127447034539498174809) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (127447034539498174809) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G009082E2AtanH0 = N3.frac (12306210889215226046141521863340531173257991675151142019247088356143399455516399415709381912826747156712292219720841) (((5 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_268389301788d102
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G009082E2AtanH1 = N3.frac (162798150220716930773581746996581070282635495677746363056819562725749852903200292645116306413) (((15 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_ce36c4c2c6d5946b
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((15 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 15 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 14)
  have hInt22 : (((5 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt23 : (-127447034539498174809 : Int) * (162798150220716930773581746996581070282635495677746363056819562725749852903200292645116306413 : Int) * (((5 * 2 ^ 380 : Nat) : Int) : Int) = (-6916047158048707695678167954348140829426846869310064486753332683388598076478900357576291824788981039779027250039 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((15 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G009082E2AtanDown ^ 2)) * q11EdgeS000G009082E2AtanH1) = N3.frac (-6916047158048707695678167954348140829426846869310064486753332683388598076478900357576291824788981039779027250039) (((5 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((5 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt27 : (((5 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt28 : ((1 : Int) * ((5 * 2 ^ 380 : Nat) : Int) + (-6916047158048707695678167954348140829426846869310064486753332683388598076478900357576291824788981039779027250039 : Int) * 1) * (((5 * 2 ^ 380 : Nat) : Int) : Int) = (12306210889215226046141521863340531173257991675151142019247088356143399455516399415709381912826747156712292219720841 : Int) * 1 * ((5 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G009082E2AtanDown ^ 2)) * q11EdgeS000G009082E2AtanH1)) = N3.frac (12306210889215226046141521863340531173257991675151142019247088356143399455516399415709381912826747156712292219720841) (((5 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((5 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt31 : (((5 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt32 : (12306210889215226046141521863340531173257991675151142019247088356143399455516399415709381912826747156712292219720841 : Int) * ((5 * 2 ^ 380 : Nat) : Int) = (12306210889215226046141521863340531173257991675151142019247088356143399455516399415709381912826747156712292219720841 : Int) * ((5 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G009082E2AtanDown ^ 2)) * q11EdgeS000G009082E2AtanH1)) = q11EdgeS000G009082E2AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G009082E2AtanDown ^ 2) 0 5 q11EdgeS000G009082E2AtanH1 q11EdgeS000G009082E2AtanH0 q11EdgeS000G009082E2AtanH1_exact hBridge33
theorem q11EdgeS000G009082E2AtanP0_exact : (q11EdgeS000G009082E2AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G009082E2AtanP0 := by
  have hBridge1 : q11EdgeS000G009082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G009082E2AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_4bb21502ca43414b : q11EdgeS000G009082E2AtanP1 = N3.frac (127447034539498174809) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS000G009082E2AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G009082E2AtanP1_exact : (q11EdgeS000G009082E2AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G009082E2AtanP1 := by
  have hBridge1 : q11EdgeS000G009082E2AtanP1 = N3.frac (127447034539498174809) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_4bb21502ca43414b
  have hBridge2 : q11EdgeS000G009082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G009082E2AtanDown = N3.frac (11289244197) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11289244197 : Int) * (11289244197 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (127447034539498174809 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G009082E2AtanDown * q11EdgeS000G009082E2AtanDown) = N3.frac (127447034539498174809) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G009082E2AtanDown ^ 2) = (q11EdgeS000G009082E2AtanDown * q11EdgeS000G009082E2AtanDown) := pow_two q11EdgeS000G009082E2AtanDown
  have hBridge10 : (q11EdgeS000G009082E2AtanDown ^ 2) = N3.frac (127447034539498174809) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (127447034539498174809 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (127447034539498174809 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G009082E2AtanP0 * (q11EdgeS000G009082E2AtanDown ^ 2)) = N3.frac (127447034539498174809) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (127447034539498174809 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (127447034539498174809 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G009082E2AtanP0 * (q11EdgeS000G009082E2AtanDown ^ 2)) = q11EdgeS000G009082E2AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G009082E2AtanDown ^ 2) 0 q11EdgeS000G009082E2AtanP0 q11EdgeS000G009082E2AtanP1 q11EdgeS000G009082E2AtanP0_exact hBridge19
private theorem root158SharedFracBridge_7a4f1a01f31de916 : q11EdgeS000G009082E2AtanP2 = N3.frac (16242746612912040746699413634242322186481) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS000G009082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G009082E2AtanP2_exact : (q11EdgeS000G009082E2AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G009082E2AtanP2 := by
  have hBridge1 : q11EdgeS000G009082E2AtanP2 = N3.frac (16242746612912040746699413634242322186481) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_7a4f1a01f31de916
  have hBridge2 : q11EdgeS000G009082E2AtanP1 = N3.frac (127447034539498174809) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_4bb21502ca43414b
  have hBridge3 : q11EdgeS000G009082E2AtanDown = N3.frac (11289244197) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11289244197 : Int) * (11289244197 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (127447034539498174809 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G009082E2AtanDown * q11EdgeS000G009082E2AtanDown) = N3.frac (127447034539498174809) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G009082E2AtanDown ^ 2) = (q11EdgeS000G009082E2AtanDown * q11EdgeS000G009082E2AtanDown) := pow_two q11EdgeS000G009082E2AtanDown
  have hBridge10 : (q11EdgeS000G009082E2AtanDown ^ 2) = N3.frac (127447034539498174809) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (127447034539498174809 : Int) * (127447034539498174809 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (16242746612912040746699413634242322186481 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G009082E2AtanP1 * (q11EdgeS000G009082E2AtanDown ^ 2)) = N3.frac (16242746612912040746699413634242322186481) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (16242746612912040746699413634242322186481 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (16242746612912040746699413634242322186481 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G009082E2AtanP1 * (q11EdgeS000G009082E2AtanDown ^ 2)) = q11EdgeS000G009082E2AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G009082E2AtanDown ^ 2) 1 q11EdgeS000G009082E2AtanP1 q11EdgeS000G009082E2AtanP2 q11EdgeS000G009082E2AtanP1_exact hBridge19
private theorem root158SharedFracBridge_4eeedd6cbec9dd83 : q11EdgeS000G009082E2AtanP3 = N3.frac (2070089888592117847605098372527115946563660670582225634557129) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS000G009082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G009082E2AtanP3_exact : (q11EdgeS000G009082E2AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G009082E2AtanP3 := by
  have hBridge1 : q11EdgeS000G009082E2AtanP3 = N3.frac (2070089888592117847605098372527115946563660670582225634557129) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_4eeedd6cbec9dd83
  have hBridge2 : q11EdgeS000G009082E2AtanP2 = N3.frac (16242746612912040746699413634242322186481) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_7a4f1a01f31de916
  have hBridge3 : q11EdgeS000G009082E2AtanDown = N3.frac (11289244197) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11289244197 : Int) * (11289244197 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (127447034539498174809 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G009082E2AtanDown * q11EdgeS000G009082E2AtanDown) = N3.frac (127447034539498174809) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G009082E2AtanDown ^ 2) = (q11EdgeS000G009082E2AtanDown * q11EdgeS000G009082E2AtanDown) := pow_two q11EdgeS000G009082E2AtanDown
  have hBridge10 : (q11EdgeS000G009082E2AtanDown ^ 2) = N3.frac (127447034539498174809) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (16242746612912040746699413634242322186481 : Int) * (127447034539498174809 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (2070089888592117847605098372527115946563660670582225634557129 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G009082E2AtanP2 * (q11EdgeS000G009082E2AtanDown ^ 2)) = N3.frac (2070089888592117847605098372527115946563660670582225634557129) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2070089888592117847605098372527115946563660670582225634557129 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (2070089888592117847605098372527115946563660670582225634557129 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G009082E2AtanP2 * (q11EdgeS000G009082E2AtanDown ^ 2)) = q11EdgeS000G009082E2AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G009082E2AtanDown ^ 2) 2 q11EdgeS000G009082E2AtanP2 q11EdgeS000G009082E2AtanP3 q11EdgeS000G009082E2AtanP2_exact hBridge19
private theorem root158SharedFracBridge_5e38d98bd9213ce5 : q11EdgeS000G009082E2AtanP4 = N3.frac (263826817531265572041747520303592195744916446679969017547801723805968932539163361) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS000G009082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G009082E2AtanP4_exact : (q11EdgeS000G009082E2AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G009082E2AtanP4 := by
  have hBridge1 : q11EdgeS000G009082E2AtanP4 = N3.frac (263826817531265572041747520303592195744916446679969017547801723805968932539163361) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_5e38d98bd9213ce5
  have hBridge2 : q11EdgeS000G009082E2AtanP3 = N3.frac (2070089888592117847605098372527115946563660670582225634557129) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_4eeedd6cbec9dd83
  have hBridge3 : q11EdgeS000G009082E2AtanDown = N3.frac (11289244197) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11289244197 : Int) * (11289244197 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (127447034539498174809 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G009082E2AtanDown * q11EdgeS000G009082E2AtanDown) = N3.frac (127447034539498174809) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G009082E2AtanDown ^ 2) = (q11EdgeS000G009082E2AtanDown * q11EdgeS000G009082E2AtanDown) := pow_two q11EdgeS000G009082E2AtanDown
  have hBridge10 : (q11EdgeS000G009082E2AtanDown ^ 2) = N3.frac (127447034539498174809) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2070089888592117847605098372527115946563660670582225634557129 : Int) * (127447034539498174809 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (263826817531265572041747520303592195744916446679969017547801723805968932539163361 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G009082E2AtanP3 * (q11EdgeS000G009082E2AtanDown ^ 2)) = N3.frac (263826817531265572041747520303592195744916446679969017547801723805968932539163361) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (263826817531265572041747520303592195744916446679969017547801723805968932539163361 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (263826817531265572041747520303592195744916446679969017547801723805968932539163361 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G009082E2AtanP3 * (q11EdgeS000G009082E2AtanDown ^ 2)) = q11EdgeS000G009082E2AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G009082E2AtanDown ^ 2) 3 q11EdgeS000G009082E2AtanP3 q11EdgeS000G009082E2AtanP4 q11EdgeS000G009082E2AtanP3_exact hBridge19
private theorem root158SharedFracBridge_6083b13bb9ae3fae : q11EdgeS000G009082E2AtanP5 = N3.frac (33623945526353085946818905047929691647826680877820277622410335626865854851806623165557957171385973049) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS000G009082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G009082E2AtanP5_exact : (q11EdgeS000G009082E2AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G009082E2AtanP5 := by
  have hBridge1 : q11EdgeS000G009082E2AtanP5 = N3.frac (33623945526353085946818905047929691647826680877820277622410335626865854851806623165557957171385973049) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_6083b13bb9ae3fae
  have hBridge2 : q11EdgeS000G009082E2AtanP4 = N3.frac (263826817531265572041747520303592195744916446679969017547801723805968932539163361) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_5e38d98bd9213ce5
  have hBridge3 : q11EdgeS000G009082E2AtanDown = N3.frac (11289244197) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11289244197 : Int) * (11289244197 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (127447034539498174809 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G009082E2AtanDown * q11EdgeS000G009082E2AtanDown) = N3.frac (127447034539498174809) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G009082E2AtanDown ^ 2) = (q11EdgeS000G009082E2AtanDown * q11EdgeS000G009082E2AtanDown) := pow_two q11EdgeS000G009082E2AtanDown
  have hBridge10 : (q11EdgeS000G009082E2AtanDown ^ 2) = N3.frac (127447034539498174809) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (263826817531265572041747520303592195744916446679969017547801723805968932539163361 : Int) * (127447034539498174809 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (33623945526353085946818905047929691647826680877820277622410335626865854851806623165557957171385973049 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G009082E2AtanP4 * (q11EdgeS000G009082E2AtanDown ^ 2)) = N3.frac (33623945526353085946818905047929691647826680877820277622410335626865854851806623165557957171385973049) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (33623945526353085946818905047929691647826680877820277622410335626865854851806623165557957171385973049 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (33623945526353085946818905047929691647826680877820277622410335626865854851806623165557957171385973049 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G009082E2AtanP4 * (q11EdgeS000G009082E2AtanDown ^ 2)) = q11EdgeS000G009082E2AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G009082E2AtanDown ^ 2) 4 q11EdgeS000G009082E2AtanP4 q11EdgeS000G009082E2AtanP5 q11EdgeS000G009082E2AtanP4_exact hBridge19
private theorem root158SharedFracBridge_fde89c619d0a3952 : q11EdgeS000G009082E2AtanP6 = N3.frac (4285272146851326882013881861879773954064028332103376713189310914208626062688499221639242970628347660368311526799964722641) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS000G009082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G009082E2AtanP6_exact : (q11EdgeS000G009082E2AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G009082E2AtanP6 := by
  have hBridge1 : q11EdgeS000G009082E2AtanP6 = N3.frac (4285272146851326882013881861879773954064028332103376713189310914208626062688499221639242970628347660368311526799964722641) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_fde89c619d0a3952
  have hBridge2 : q11EdgeS000G009082E2AtanP5 = N3.frac (33623945526353085946818905047929691647826680877820277622410335626865854851806623165557957171385973049) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_6083b13bb9ae3fae
  have hBridge3 : q11EdgeS000G009082E2AtanDown = N3.frac (11289244197) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11289244197 : Int) * (11289244197 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (127447034539498174809 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G009082E2AtanDown * q11EdgeS000G009082E2AtanDown) = N3.frac (127447034539498174809) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G009082E2AtanDown ^ 2) = (q11EdgeS000G009082E2AtanDown * q11EdgeS000G009082E2AtanDown) := pow_two q11EdgeS000G009082E2AtanDown
  have hBridge10 : (q11EdgeS000G009082E2AtanDown ^ 2) = N3.frac (127447034539498174809) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (33623945526353085946818905047929691647826680877820277622410335626865854851806623165557957171385973049 : Int) * (127447034539498174809 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (4285272146851326882013881861879773954064028332103376713189310914208626062688499221639242970628347660368311526799964722641 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G009082E2AtanP5 * (q11EdgeS000G009082E2AtanDown ^ 2)) = N3.frac (4285272146851326882013881861879773954064028332103376713189310914208626062688499221639242970628347660368311526799964722641) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4285272146851326882013881861879773954064028332103376713189310914208626062688499221639242970628347660368311526799964722641 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (4285272146851326882013881861879773954064028332103376713189310914208626062688499221639242970628347660368311526799964722641 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G009082E2AtanP5 * (q11EdgeS000G009082E2AtanDown ^ 2)) = q11EdgeS000G009082E2AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G009082E2AtanDown ^ 2) 5 q11EdgeS000G009082E2AtanP5 q11EdgeS000G009082E2AtanP6 q11EdgeS000G009082E2AtanP5_exact hBridge19
def q11EdgeS000G009082E2AtanSeries : QI := ⟨((136462160657350185585077088555810580178451644342472846898070264361164491376849752023778919399039899254375108569398624979695667460572038228876277506551 : Rat) / (65 * 2 ^ 494)), ((136462160660373835161921650384566505464518938032081931184420271638351834240214827468915621015567834590642770338522549754692612626922659420447552118281 : Rat) / (65 * 2 ^ 494))⟩
def q11EdgeS000G009082E2AtanShifted : QI := ⟨((136462160657350185585077088555810580178451644342472846898070264361164491376849752023778919399039899254375108569398624979695667460572038228876277506551 : Rat) / (65 * 2 ^ 494)), ((136462160660373835161921650384566505464518938032081931184420271638351834240214827468915621015567834590642770338522549754692612626922659420447552118281 : Rat) / (65 * 2 ^ 494))⟩
def q11EdgeS000G009082E2AtanPositive : QI := ⟨((97002198700865311437969142929987168982488245588928232189116890545282697174294948104047462990839763858747766178719227971703014246213335995832110504152863628349456091 : Rat) / (1239776611328125 * 2 ^ 494)), ((97002198700922982977151181208747669331909327563316578598555980180507035348112771789192838834868149465709670088530560804478679369374382733067465041976103417579782437 : Rat) / (1239776611328125 * 2 ^ 494))⟩
def q11EdgeS000G009082E2AtanValue : QI := ⟨((1681977213197 : Rat) / 1099511627776), ((1681977213199 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_897927015dd1cce9 : q11EdgeS000G009082E2AtanSeries.lo = N3.frac (136462160657350185585077088555810580178451644342472846898070264361164491376849752023778919399039899254375108569398624979695667460572038228876277506551) (((65 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G009082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5f5a6fcc2be583de : q11EdgeS000G009082E2AtanSeries.hi = N3.frac (136462160660373835161921650384566505464518938032081931184420271638351834240214827468915621015567834590642770338522549754692612626922659420447552118281) (((65 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G009082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G009082E2AtanSeries_exact : atser q11EdgeS000G009082E2AtanRatio = q11EdgeS000G009082E2AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G009082E2AtanRatio q11EdgeS000G009082E2AtanDown q11EdgeS000G009082E2AtanUp q11EdgeS000G009082E2AtanH0 q11EdgeS000G009082E2AtanP6 q11EdgeS000G009082E2AtanSeries
    q11EdgeS000G009082E2AtanDown_exact q11EdgeS000G009082E2AtanUp_exact q11EdgeS000G009082E2AtanH0_exact q11EdgeS000G009082E2AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G009082E2AtanDown = N3.frac (11289244197) (274877906944) := rfl
  have hBridge5 : q11EdgeS000G009082E2AtanUp = N3.frac (45156976789) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G009082E2AtanH0 = N3.frac (12306210889215226046141521863340531173257991675151142019247088356143399455516399415709381912826747156712292219720841) (((5 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_268389301788d102
  have hBridge7 : q11EdgeS000G009082E2AtanP6 = N3.frac (4285272146851326882013881861879773954064028332103376713189310914208626062688499221639242970628347660368311526799964722641) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_fde89c619d0a3952
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (11289244197 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11289244197 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G009082E2AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((5 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt14 : (((5 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt15 : (11289244197 : Int) * (12306210889215226046141521863340531173257991675151142019247088356143399455516399415709381912826747156712292219720841 : Int) * (((5 * 2 ^ 418 : Nat) : Int) : Int) = (138927819868131200525446429936465718582600384102574339138708054533738141603041471742131330397836115205300494540051753219209677 : Int) * 274877906944 * ((5 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G009082E2AtanDown * q11EdgeS000G009082E2AtanH0) = N3.frac (138927819868131200525446429936465718582600384102574339138708054533738141603041471742131330397836115205300494540051753219209677) (((5 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (11289244197 : Int) * (4285272146851326882013881861879773954064028332103376713189310914208626062688499221639242970628347660368311526799964722641 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (48377483716407073824525319482669793622589076414641634363477361600658496625549098056529840533639115268511487786614711724879623764277 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G009082E2AtanDown * q11EdgeS000G009082E2AtanP6) = N3.frac (48377483716407073824525319482669793622589076414641634363477361600658496625549098056529840533639115268511487786614711724879623764277) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (48377483716407073824525319482669793622589076414641634363477361600658496625549098056529840533639115268511487786614711724879623764277 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (48377483716407073824525319482669793622589076414641634363477361600658496625549098056529840533639115268511487786614711724879623764277 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G009082E2AtanDown * q11EdgeS000G009082E2AtanP6) / (13 : Rat)) = N3.frac (48377483716407073824525319482669793622589076414641634363477361600658496625549098056529840533639115268511487786614711724879623764277) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((5 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((65 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 65 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 64)
  have hInt32 : ((138927819868131200525446429936465718582600384102574339138708054533738141603041471742131330397836115205300494540051753219209677 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (48377483716407073824525319482669793622589076414641634363477361600658496625549098056529840533639115268511487786614711724879623764277 : Int) * ((5 * 2 ^ 418 : Nat) : Int)) * (((65 * 2 ^ 494 : Nat) : Int) : Int) = (136462160657350185585077088555810580178451644342472846898070264361164491376849752023778919399039899254375108569398624979695667460572038228876277506551 : Int) * ((5 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G009082E2AtanDown * q11EdgeS000G009082E2AtanH0) - ((q11EdgeS000G009082E2AtanDown * q11EdgeS000G009082E2AtanP6) / (13 : Rat))) = N3.frac (136462160657350185585077088555810580178451644342472846898070264361164491376849752023778919399039899254375108569398624979695667460572038228876277506551) (((65 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((5 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((65 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 65 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 64)
  have hInt37 : ((138927819868131200525446429936465718582600384102574339138708054533738141603041471742131330397836115205300494540051753219209677 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (48377483716407073824525319482669793622589076414641634363477361600658496625549098056529840533639115268511487786614711724879623764277 : Int) * ((5 * 2 ^ 418 : Nat) : Int)) * (((65 * 2 ^ 494 : Nat) : Int) : Int) = (136462160657350186068851925719881318423704839169170783123961028507580835011623368030363885654530879819673513905789777664810545326719155477672515149321 : Int) * ((5 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G009082E2AtanDown * q11EdgeS000G009082E2AtanH0) + ((q11EdgeS000G009082E2AtanDown * q11EdgeS000G009082E2AtanP6) / (13 : Rat))) = N3.frac (136462160657350186068851925719881318423704839169170783123961028507580835011623368030363885654530879819673513905789777664810545326719155477672515149321) (((65 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((45156976789 : Int) * 274877906944 - (11289244197 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS000G009082E2AtanUp - q11EdgeS000G009082E2AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((65 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 65 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 64)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((65 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 65 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 64)
  have hInt47 : ((136462160657350186068851925719881318423704839169170783123961028507580835011623368030363885654530879819673513905789777664810545326719155477672515149321 : Int) * 1099511627776 + (1 : Int) * ((65 * 2 ^ 494 : Nat) : Int)) * (((65 * 2 ^ 494 : Nat) : Int) : Int) = (136462160660373835161921650384566505464518938032081931184420271638351834240214827468915621015567834590642770338522549754692612626922659420447552118281 : Int) * ((65 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G009082E2AtanDown * q11EdgeS000G009082E2AtanH0) + ((q11EdgeS000G009082E2AtanDown * q11EdgeS000G009082E2AtanP6) / (13 : Rat))) + (q11EdgeS000G009082E2AtanUp - q11EdgeS000G009082E2AtanDown)) = N3.frac (136462160660373835161921650384566505464518938032081931184420271638351834240214827468915621015567834590642770338522549754692612626922659420447552118281) (((65 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G009082E2AtanSeries.lo = N3.frac (136462160657350185585077088555810580178451644342472846898070264361164491376849752023778919399039899254375108569398624979695667460572038228876277506551) (((65 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_897927015dd1cce9
  have hBridge52 : q11EdgeS000G009082E2AtanSeries.hi = N3.frac (136462160660373835161921650384566505464518938032081931184420271638351834240214827468915621015567834590642770338522549754692612626922659420447552118281) (((65 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_5f5a6fcc2be583de
  have hInt53 : (((65 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 65 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 64)
  have hInt54 : (((65 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 65 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 64)
  have hInt55 : (136462160657350185585077088555810580178451644342472846898070264361164491376849752023778919399039899254375108569398624979695667460572038228876277506551 : Int) * ((65 * 2 ^ 494 : Nat) : Int) = (136462160657350185585077088555810580178451644342472846898070264361164491376849752023778919399039899254375108569398624979695667460572038228876277506551 : Int) * ((65 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G009082E2AtanDown * q11EdgeS000G009082E2AtanH0) - ((q11EdgeS000G009082E2AtanDown * q11EdgeS000G009082E2AtanP6) / (13 : Rat))) = q11EdgeS000G009082E2AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((65 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 65 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 64)
  have hInt58 : (((65 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 65 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 64)
  have hInt59 : (136462160660373835161921650384566505464518938032081931184420271638351834240214827468915621015567834590642770338522549754692612626922659420447552118281 : Int) * ((65 * 2 ^ 494 : Nat) : Int) = (136462160660373835161921650384566505464518938032081931184420271638351834240214827468915621015567834590642770338522549754692612626922659420447552118281 : Int) * ((65 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G009082E2AtanDown * q11EdgeS000G009082E2AtanH0) + ((q11EdgeS000G009082E2AtanDown * q11EdgeS000G009082E2AtanP6) / (13 : Rat))) + (q11EdgeS000G009082E2AtanUp - q11EdgeS000G009082E2AtanDown)) = q11EdgeS000G009082E2AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_972bafaaf1b52234 : q11EdgeS000G009082E2AtanShifted.lo = N3.frac (136462160657350185585077088555810580178451644342472846898070264361164491376849752023778919399039899254375108569398624979695667460572038228876277506551) (((65 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G009082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c03432ae92e08867 : q11EdgeS000G009082E2AtanShifted.hi = N3.frac (136462160660373835161921650384566505464518938032081931184420271638351834240214827468915621015567834590642770338522549754692612626922659420447552118281) (((65 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G009082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G009082E2AtanShifted_exact : atanS q11EdgeS000G009082E2AtanReduced = q11EdgeS000G009082E2AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G009082E2AtanReduced q11EdgeS000G009082E2AtanRatio q11EdgeS000G009082E2AtanIndex q11EdgeS000G009082E2AtanSeries q11EdgeS000G009082E2AtanShifted
    q11EdgeS000G009082E2AtanIndex_exact q11EdgeS000G009082E2AtanRatio_exact q11EdgeS000G009082E2AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G009082E2AtanSeries.lo = N3.frac (136462160657350185585077088555810580178451644342472846898070264361164491376849752023778919399039899254375108569398624979695667460572038228876277506551) (((65 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_897927015dd1cce9
  have hBridge5 : q11EdgeS000G009082E2AtanSeries.hi = N3.frac (136462160660373835161921650384566505464518938032081931184420271638351834240214827468915621015567834590642770338522549754692612626922659420447552118281) (((65 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_5f5a6fcc2be583de
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((65 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 65 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 64)
  have hInt8 : (((65 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 65 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 64)
  have hInt9 : ((0 : Int) * ((65 * 2 ^ 494 : Nat) : Int) + (136462160657350185585077088555810580178451644342472846898070264361164491376849752023778919399039899254375108569398624979695667460572038228876277506551 : Int) * 1) * (((65 * 2 ^ 494 : Nat) : Int) : Int) = (136462160657350185585077088555810580178451644342472846898070264361164491376849752023778919399039899254375108569398624979695667460572038228876277506551 : Int) * 1 * ((65 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G009082E2AtanSeries.lo) = N3.frac (136462160657350185585077088555810580178451644342472846898070264361164491376849752023778919399039899254375108569398624979695667460572038228876277506551) (((65 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((65 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 65 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 64)
  have hInt13 : (((65 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 65 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 64)
  have hInt14 : ((0 : Int) * ((65 * 2 ^ 494 : Nat) : Int) + (136462160660373835161921650384566505464518938032081931184420271638351834240214827468915621015567834590642770338522549754692612626922659420447552118281 : Int) * 1) * (((65 * 2 ^ 494 : Nat) : Int) : Int) = (136462160660373835161921650384566505464518938032081931184420271638351834240214827468915621015567834590642770338522549754692612626922659420447552118281 : Int) * 1 * ((65 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G009082E2AtanSeries.hi) = N3.frac (136462160660373835161921650384566505464518938032081931184420271638351834240214827468915621015567834590642770338522549754692612626922659420447552118281) (((65 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G009082E2AtanShifted.lo = N3.frac (136462160657350185585077088555810580178451644342472846898070264361164491376849752023778919399039899254375108569398624979695667460572038228876277506551) (((65 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_972bafaaf1b52234
  have hBridge17 : q11EdgeS000G009082E2AtanShifted.hi = N3.frac (136462160660373835161921650384566505464518938032081931184420271638351834240214827468915621015567834590642770338522549754692612626922659420447552118281) (((65 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_c03432ae92e08867
  have hInt18 : (((65 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 65 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 64)
  have hInt19 : (((65 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 65 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 64)
  have hInt20 : (136462160657350185585077088555810580178451644342472846898070264361164491376849752023778919399039899254375108569398624979695667460572038228876277506551 : Int) * ((65 * 2 ^ 494 : Nat) : Int) = (136462160657350185585077088555810580178451644342472846898070264361164491376849752023778919399039899254375108569398624979695667460572038228876277506551 : Int) * ((65 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G009082E2AtanSeries.lo) = q11EdgeS000G009082E2AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((65 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 65 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 64)
  have hInt23 : (((65 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 65 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 64)
  have hInt24 : (136462160660373835161921650384566505464518938032081931184420271638351834240214827468915621015567834590642770338522549754692612626922659420447552118281 : Int) * ((65 * 2 ^ 494 : Nat) : Int) = (136462160660373835161921650384566505464518938032081931184420271638351834240214827468915621015567834590642770338522549754692612626922659420447552118281 : Int) * ((65 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G009082E2AtanSeries.hi) = q11EdgeS000G009082E2AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G009082E2AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_03c3a2b69dd25f20 : q11EdgeS000G009082E2AtanPositive.lo = N3.frac (97002198700865311437969142929987168982488245588928232189116890545282697174294948104047462990839763858747766178719227971703014246213335995832110504152863628349456091) (((1239776611328125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G009082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7daaa26fa56d8ad2 : q11EdgeS000G009082E2AtanPositive.hi = N3.frac (97002198700922982977151181208747669331909327563316578598555980180507035348112771789192838834868149465709670088530560804478679369374382733067465041976103417579782437) (((1239776611328125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G009082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G009082E2AtanPositive_exact : atanP q11EdgeS000G009082E2AtanMagnitude = q11EdgeS000G009082E2AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G009082E2AtanMagnitude q11EdgeS000G009082E2AtanReduced q11EdgeS000G009082E2AtanShifted q11EdgeS000G009082E2AtanPositive
    q11EdgeS000G009082E2AtanReduced_exact q11EdgeS000G009082E2AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G009082E2AtanMagnitude = N3.frac (507857297579772612889) (20857715025000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (20857715025000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20857715024999999999 rfl
  have hInt7 : (1 : Int) * 20857715025000000000 < (507857297579772612889 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 486999582554772612888 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G009082E2AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G009082E2AtanShifted.lo = N3.frac (136462160657350185585077088555810580178451644342472846898070264361164491376849752023778919399039899254375108569398624979695667460572038228876277506551) (((65 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_972bafaaf1b52234
  have hBridge24 : q11EdgeS000G009082E2AtanShifted.hi = N3.frac (136462160660373835161921650384566505464518938032081931184420271638351834240214827468915621015567834590642770338522549754692612626922659420447552118281) (((65 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_c03432ae92e08867
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((65 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 65 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 64)
  have hInt32 : (((1239776611328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1239776611328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1239776611328124)
  have hInt33 : ((157079632679489661923 : Int) * ((65 * 2 ^ 494 : Nat) : Int) - (136462160660373835161921650384566505464518938032081931184420271638351834240214827468915621015567834590642770338522549754692612626922659420447552118281 : Int) * 100000000000000000000) * (((1239776611328125 * 2 ^ 494 : Nat) : Int) : Int) = (97002198700865311437969142929987168982488245588928232189116890545282697174294948104047462990839763858747766178719227971703014246213335995832110504152863628349456091 : Int) * 100000000000000000000 * ((65 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G009082E2AtanShifted.hi) = N3.frac (97002198700865311437969142929987168982488245588928232189116890545282697174294948104047462990839763858747766178719227971703014246213335995832110504152863628349456091) (((1239776611328125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((65 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 65 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 64)
  have hInt42 : (((1239776611328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1239776611328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1239776611328124)
  have hInt43 : ((314159265358979323847 : Int) * ((65 * 2 ^ 494 : Nat) : Int) - (136462160657350185585077088555810580178451644342472846898070264361164491376849752023778919399039899254375108569398624979695667460572038228876277506551 : Int) * 200000000000000000000) * (((1239776611328125 * 2 ^ 494 : Nat) : Int) : Int) = (97002198700922982977151181208747669331909327563316578598555980180507035348112771789192838834868149465709670088530560804478679369374382733067465041976103417579782437 : Int) * 200000000000000000000 * ((65 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G009082E2AtanShifted.lo) = N3.frac (97002198700922982977151181208747669331909327563316578598555980180507035348112771789192838834868149465709670088530560804478679369374382733067465041976103417579782437) (((1239776611328125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G009082E2AtanPositive.lo = N3.frac (97002198700865311437969142929987168982488245588928232189116890545282697174294948104047462990839763858747766178719227971703014246213335995832110504152863628349456091) (((1239776611328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_03c3a2b69dd25f20
  have hBridge46 : q11EdgeS000G009082E2AtanPositive.hi = N3.frac (97002198700922982977151181208747669331909327563316578598555980180507035348112771789192838834868149465709670088530560804478679369374382733067465041976103417579782437) (((1239776611328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_7daaa26fa56d8ad2
  have hInt47 : (((1239776611328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1239776611328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1239776611328124)
  have hInt48 : (((1239776611328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1239776611328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1239776611328124)
  have hInt49 : (97002198700865311437969142929987168982488245588928232189116890545282697174294948104047462990839763858747766178719227971703014246213335995832110504152863628349456091 : Int) * ((1239776611328125 * 2 ^ 494 : Nat) : Int) = (97002198700865311437969142929987168982488245588928232189116890545282697174294948104047462990839763858747766178719227971703014246213335995832110504152863628349456091 : Int) * ((1239776611328125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G009082E2AtanShifted.hi) = q11EdgeS000G009082E2AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((1239776611328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1239776611328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1239776611328124)
  have hInt52 : (((1239776611328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1239776611328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1239776611328124)
  have hInt53 : (97002198700922982977151181208747669331909327563316578598555980180507035348112771789192838834868149465709670088530560804478679369374382733067465041976103417579782437 : Int) * ((1239776611328125 * 2 ^ 494 : Nat) : Int) = (97002198700922982977151181208747669331909327563316578598555980180507035348112771789192838834868149465709670088530560804478679369374382733067465041976103417579782437 : Int) * ((1239776611328125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G009082E2AtanShifted.lo) = q11EdgeS000G009082E2AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G009082E2AtanValue_exact : atanI q11EdgeS000G009082E2AtanArgument = q11EdgeS000G009082E2AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G009082E2AtanArgument q11EdgeS000G009082E2AtanMagnitude q11EdgeS000G009082E2AtanPositive q11EdgeS000G009082E2AtanValue
    q11EdgeS000G009082E2AtanMagnitude_exact q11EdgeS000G009082E2AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G009082E2AtanArgument = N3.frac (507857297579772612889) (20857715025000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (20857715025000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20857715024999999999 rfl
  have hInt7 : (0 : Int) * 20857715025000000000 ≤ (507857297579772612889 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 507857297579772612889 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G009082E2AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G009082E2AtanPositive.lo = N3.frac (97002198700865311437969142929987168982488245588928232189116890545282697174294948104047462990839763858747766178719227971703014246213335995832110504152863628349456091) (((1239776611328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_03c3a2b69dd25f20
  have hBridge10 : q11EdgeS000G009082E2AtanPositive.hi = N3.frac (97002198700922982977151181208747669331909327563316578598555980180507035348112771789192838834868149465709670088530560804478679369374382733067465041976103417579782437) (((1239776611328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_7daaa26fa56d8ad2
  have hInt11 : 0 < ((1239776611328125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 1239776611328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1239776611328124)
  have hInt12 : (1681977213197 : Int) * ((1239776611328125 * 2 ^ 494 : Nat) : Int) ≤ (97002198700865311437969142929987168982488245588928232189116890545282697174294948104047462990839763858747766178719227971703014246213335995832110504152863628349456091 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 18355591309383080083753408930835290709527273463106199139757872043573733329328634025716809337539504184041175805210723216498234664775085405181713538255966779647983616 rfl
  have hInt13 : (97002198700865311437969142929987168982488245588928232189116890545282697174294948104047462990839763858747766178719227971703014246213335995832110504152863628349456091 : Int) * 1099511627776 < ((1681977213197 : Int)+1) * ((1239776611328125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 45054926118910512116185284799338399875991126309776027362068753698816630115447855132976908380937676480142808733192848811065552341210457890102305661744033220352016383 rfl
  have hBridge14 : (rdn q11EdgeS000G009082E2AtanPositive.lo) = N3.frac (1681977213197) 1099511627776 := root129_rdn_cert (1681977213197 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((1239776611328125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 1239776611328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1239776611328124)
  have hInt16 : ((1681977213199 : Int)-1) * ((1239776611328125 * 2 ^ 494 : Nat) : Int) < (97002198700922982977151181208747669331909327563316578598555980180507035348112771789192838834868149465709670088530560804478679369374382733067465041976103417579782437 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 18355601803479759345313702044852221034871576297562388587013378727913914420511250333983239479155049416614451284091914996808464312447960008396234756863241653806170111 rfl
  have hInt17 : (97002198700922982977151181208747669331909327563316578598555980180507035348112771789192838834868149465709670088530560804478679369374382733067465041976103417579782437 : Int) * 1099511627776 ≤ (1681977213199 : Int) * ((1239776611328125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 45054915624813832854624991685321469550646823475319837914813247014476449024265238824710478239322131247569533254311657030755322693537583286887784443136758346193829888 rfl
  have hBridge18 : (rup q11EdgeS000G009082E2AtanPositive.hi) = N3.frac (1681977213199) 1099511627776 := root129_rup_cert (1681977213199 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G009082E2AtanValue.lo = N3.frac (1681977213197) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G009082E2AtanValue.hi = N3.frac (1681977213199) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1681977213197 : Int) * 1099511627776 = (1681977213197 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G009082E2AtanPositive.lo) = q11EdgeS000G009082E2AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1681977213199 : Int) * 1099511627776 = (1681977213199 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G009082E2AtanPositive.hi) = q11EdgeS000G009082E2AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G009082E2 : EV := ⟨⟨((-820610317967 : Rat) / 1099511627776), ((-820610317959 : Rat) / 1099511627776)⟩, ⟨((-1978920294289 : Rat) / 2199023255552), ((-1978920294255 : Rat) / 2199023255552)⟩, ⟨((1681977213197 : Rat) / 1099511627776), ((1681977213199 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G009082E2AtU_exact : edge q11EdgeS000G009082E2U q11EdgeS000G009082Y = q11EdgeS000G009082E2 := by
  refine q11Edge082_exact q11EdgeS000G009082E2U q11EdgeS000G009082Y q11EdgeS000G009082E2LogArgument q11EdgeS000G009082E2AtanArgument q11EdgeS000G009082E2LogValue q11EdgeS000G009082E2AtanValue q11EdgeS000G009082E2
    q11EdgeS000G009082E2LogArgument_exact q11EdgeS000G009082E2AtanArgument_exact q11EdgeS000G009082E2LogValue_exact q11EdgeS000G009082E2AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G009082E2U = N3.frac (507857297579772612889) (1250066367045031805000) := rfl
  have hBridge5 : q11EdgeS000G009082Y = N3.frac (4171543005000000) (250013273409006361) := rfl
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
  have hInt17 : 0 < (1250066367045031805000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1250066367045031804999 rfl
  have hInt18 : (0 : Int) * 1250066367045031805000 ≤ (507857297579772612889 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 507857297579772612889 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G009082E2U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250013273409006361 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250013273409006360 rfl
  have hInt22 : (0 : Int) * 250013273409006361 ≤ (4171543005000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4171543005000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G009082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G009082E2LogValue.lo = N3.frac (-1978920294289) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G009082E2LogValue.hi = N3.frac (-1978920294255) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (-1978920294289 : Int) * (2199023255552 : Int) = (-1978920294289 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G009082E2LogValue.lo) = N3.frac (-1978920294289) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (-1978920294255 : Int) * (2199023255552 : Int) = (-1978920294255 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G009082E2LogValue.hi) = N3.frac (-1978920294255) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G009082E2AtanValue.lo = N3.frac (1681977213197) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G009082E2AtanValue.hi = N3.frac (1681977213199) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((-1978920294289 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-4177943549841 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G009082E2LogValue.lo) - (1 : Rat)) = N3.frac (-4177943549841) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1250066367045031805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2748925012115427206018482831360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (507857297579772612889 : Int) * (-4177943549841 : Int) * (2748925012115427206018482831360000 : Int) = (-2121799120663092288171060570500649 : Int) * 1250066367045031805000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G009082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G009082E2LogValue.lo) - (1 : Rat))) = N3.frac (-2121799120663092288171060570500649) (2748925012115427206018482831360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250013273409006361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4295195331430355009403879424 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (4171543005000000 : Int) * (1681977213197 : Int) * (4295195331430355009403879424 : Int) = (109631879348145922452890625 : Int) * 250013273409006361 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G009082Y * q11EdgeS000G009082E2AtanValue.lo) = N3.frac (109631879348145922452890625) (4295195331430355009403879424) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2748925012115427206018482831360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4295195331430355009403879424 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2748925012115427206018482831360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-2121799120663092288171060570500649 : Int) * 4295195331430355009403879424 + (109631879348145922452890625 : Int) * 2748925012115427206018482831360000) * (2748925012115427206018482831360000 : Int) = (-2051634717880278897801210570500649 : Int) * 2748925012115427206018482831360000 * 4295195331430355009403879424 := rfl
  have hBridge57 : ((q11EdgeS000G009082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G009082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS000G009082Y * q11EdgeS000G009082E2AtanValue.lo)) = N3.frac (-2051634717880278897801210570500649) (2748925012115427206018482831360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((-1978920294255 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-4177943549807 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G009082E2LogValue.hi) - (1 : Rat)) = N3.frac (-4177943549807) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1250066367045031805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2748925012115427206018482831360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (507857297579772612889 : Int) * (-4177943549807 : Int) * (2748925012115427206018482831360000 : Int) = (-2121799120645825140053348301662423 : Int) * 1250066367045031805000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G009082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G009082E2LogValue.hi) - (1 : Rat))) = N3.frac (-2121799120645825140053348301662423) (2748925012115427206018482831360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250013273409006361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4295195331430355009403879424 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (4171543005000000 : Int) * (1681977213199 : Int) * (4295195331430355009403879424 : Int) = (109631879348276283171796875 : Int) * 250013273409006361 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G009082Y * q11EdgeS000G009082E2AtanValue.hi) = N3.frac (109631879348276283171796875) (4295195331430355009403879424) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2748925012115427206018482831360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4295195331430355009403879424 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2748925012115427206018482831360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-2121799120645825140053348301662423 : Int) * 4295195331430355009403879424 + (109631879348276283171796875 : Int) * 2748925012115427206018482831360000) * (2748925012115427206018482831360000 : Int) = (-2051634717862928318823398301662423 : Int) * 2748925012115427206018482831360000 * 4295195331430355009403879424 := rfl
  have hBridge77 : ((q11EdgeS000G009082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G009082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS000G009082Y * q11EdgeS000G009082E2AtanValue.hi)) = N3.frac (-2051634717862928318823398301662423) (2748925012115427206018482831360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2748925012115427206018482831360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-820610317967 : Int) * 2748925012115427206018482831360000 ≤ (-2051634717880278897801210570500649 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1180063626597430686753849790693376 rfl
  have hInt80 : (-2051634717880278897801210570500649 : Int) * 1099511627776 < ((-820610317967 : Int)+1) * 2748925012115427206018482831360000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1568861385517996519264633040666623 rfl
  have hBridge81 : (rdn ((q11EdgeS000G009082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G009082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS000G009082Y * q11EdgeS000G009082E2AtanValue.lo))) = N3.frac (-820610317967) 1099511627776 := root129_rdn_cert (-820610317967 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2748925012115427206018482831360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-820610317959 : Int)-1) * 2748925012115427206018482831360000 < (-2051634717862928318823398301662423 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1014751876539854142286059643338751 rfl
  have hInt84 : (-2051634717862928318823398301662423 : Int) * 1099511627776 ≤ (-820610317959 : Int) * 2748925012115427206018482831360000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1734173135575573063732423188021248 rfl
  have hBridge85 : (rup ((q11EdgeS000G009082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G009082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS000G009082Y * q11EdgeS000G009082E2AtanValue.hi))) = N3.frac (-820610317959) 1099511627776 := root129_rup_cert (-820610317959 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G009082E2.g.lo = N3.frac (-820610317967) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-820610317967 : Int) * 1099511627776 = (-820610317967 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G009082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G009082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS000G009082Y * q11EdgeS000G009082E2AtanValue.lo))) = q11EdgeS000G009082E2.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G009082E2.g.hi = N3.frac (-820610317959) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-820610317959 : Int) * 1099511627776 = (-820610317959 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G009082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G009082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS000G009082Y * q11EdgeS000G009082E2AtanValue.hi))) = q11EdgeS000G009082E2.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G009082E2.l.lo = N3.frac (-1978920294289) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (-1978920294289 : Int) * 2199023255552 = (-1978920294289 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G009082E2LogValue.lo) = q11EdgeS000G009082E2.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G009082E2.l.hi = N3.frac (-1978920294255) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (-1978920294255 : Int) * 2199023255552 = (-1978920294255 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G009082E2LogValue.hi) = q11EdgeS000G009082E2.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G009082E2.a.lo = N3.frac (1681977213197) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1681977213197 : Int) * 1099511627776 = (1681977213197 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G009082E2AtanValue.lo = q11EdgeS000G009082E2.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G009082E2.a.hi = N3.frac (1681977213199) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1681977213199 : Int) * 1099511627776 = (1681977213199 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G009082E2AtanValue.hi = q11EdgeS000G009082E2.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G009082E2_exact : edge (q11EdgeS000G009082X - 2) q11EdgeS000G009082Y = q11EdgeS000G009082E2 := by
  rw [q11EdgeS000G009082E2U_exact]
  exact q11EdgeS000G009082E2AtU_exact

end Li2Lean.P0.Q11Data
end
