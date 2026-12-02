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
def q11EdgeS000G009082F03U : Rat := ((7383222316327447540389 : Rat) / 1250066367045031805000)
def q11EdgeS000G009082F03LogArgument : Rat := ((54512406816591703941896599133554805786271321 : Rat) / 1562665922017164178753632733461558025000000)
def q11EdgeS000G009082F03AtanArgument : Rat := ((107003221975760109281 : Rat) / 302285725000000000)
theorem q11EdgeS000G009082F03U_exact : q11EdgeS000G009082X + frequencyEdge 3 = q11EdgeS000G009082F03U := by
  have hBridge1 : q11EdgeS000G009082X = N3.frac (3007990031669836222889) (1250066367045031805000) := rfl
  have hBridge2 : frequencyEdge 3 = N3.frac (7) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1250066367045031805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1250066367045031805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007990031669836222889 : Int) * 2 + (7 : Int) * 1250066367045031805000) * (1250066367045031805000 : Int) = (7383222316327447540389 : Int) * 1250066367045031805000 * 2 := rfl
  have hBridge7 : (q11EdgeS000G009082X + frequencyEdge 3) = N3.frac (7383222316327447540389) (1250066367045031805000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G009082F03U = N3.frac (7383222316327447540389) (1250066367045031805000) := rfl
  have hInt9 : (1250066367045031805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1250066367045031805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (7383222316327447540389 : Int) * 1250066367045031805000 = (7383222316327447540389 : Int) * 1250066367045031805000 := rfl
  have hBridge12 : (q11EdgeS000G009082X + frequencyEdge 3) = q11EdgeS000G009082F03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G009082F03LogArgument_exact : q11EdgeS000G009082F03U ^ 2 + q11EdgeS000G009082Y ^ 2 = q11EdgeS000G009082F03LogArgument := by
  have hBridge1 : q11EdgeS000G009082F03U = N3.frac (7383222316327447540389) (1250066367045031805000) := rfl
  have hInt2 : (1250066367045031805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1250066367045031805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1562665922017164178753632733461558025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7383222316327447540389 : Int) * (7383222316327447540389 : Int) * (1562665922017164178753632733461558025000000 : Int) = (54511971772315639831145974133554805786271321 : Int) * 1250066367045031805000 * 1250066367045031805000 := rfl
  have hBridge6 : (q11EdgeS000G009082F03U * q11EdgeS000G009082F03U) = N3.frac (54511971772315639831145974133554805786271321) (1562665922017164178753632733461558025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082F03U ^ 2) = (q11EdgeS000G009082F03U * q11EdgeS000G009082F03U) := pow_two q11EdgeS000G009082F03U
  have hBridge8 : (q11EdgeS000G009082F03U ^ 2) = N3.frac (54511971772315639831145974133554805786271321) (1562665922017164178753632733461558025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((54511971772315639831145974133554805786271321 : Int) * 62506636880686567150145309338462321 + (17401771042564430025000000000000 : Int) * 1562665922017164178753632733461558025000000) * (1562665922017164178753632733461558025000000 : Int) = (54512406816591703941896599133554805786271321 : Int) * 1562665922017164178753632733461558025000000 * 62506636880686567150145309338462321 := rfl
  have hBridge21 : ((q11EdgeS000G009082F03U ^ 2) + (q11EdgeS000G009082Y ^ 2)) = N3.frac (54512406816591703941896599133554805786271321) (1562665922017164178753632733461558025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G009082F03LogArgument = N3.frac (54512406816591703941896599133554805786271321) (1562665922017164178753632733461558025000000) := rfl
  have hInt23 : (1562665922017164178753632733461558025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1562665922017164178753632733461558025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (54512406816591703941896599133554805786271321 : Int) * 1562665922017164178753632733461558025000000 = (54512406816591703941896599133554805786271321 : Int) * 1562665922017164178753632733461558025000000 := rfl
  have hBridge26 : ((q11EdgeS000G009082F03U ^ 2) + (q11EdgeS000G009082Y ^ 2)) = q11EdgeS000G009082F03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G009082F03AtanArgument_exact : q11EdgeS000G009082F03U / q11EdgeS000G009082Y = q11EdgeS000G009082F03AtanArgument := by
  have hBridge1 : q11EdgeS000G009082F03U = N3.frac (7383222316327447540389) (1250066367045031805000) := rfl
  have hBridge2 : q11EdgeS000G009082Y = N3.frac (4171543005000000) (250013273409006361) := rfl
  have hInt3 : (1250066367045031805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250013273409006361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (302285725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4171543005000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (7383222316327447540389 : Int) * 250013273409006361 * (302285725000000000 : Int) = (107003221975760109281 : Int) * 1250066367045031805000 * (4171543005000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G009082F03U / q11EdgeS000G009082Y) = N3.frac (107003221975760109281) (302285725000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G009082F03AtanArgument = N3.frac (107003221975760109281) (302285725000000000) := rfl
  have hInt10 : (302285725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (302285725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (107003221975760109281 : Int) * 302285725000000000 = (107003221975760109281 : Int) * 302285725000000000 := rfl
  have hBridge13 : (q11EdgeS000G009082F03U / q11EdgeS000G009082Y) = q11EdgeS000G009082F03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G009082F03LogK : Int := 5
def q11EdgeS000G009082F03LogDown : Rat := ((599306611105 : Rat) / 549755813888)
def q11EdgeS000G009082F03LogUp : Rat := ((1198613222211 : Rat) / 1099511627776)
def q11EdgeS000G009082F03LogY : Rat := ((49550797217 : Rat) / 1149062424993)
theorem q11EdgeS000G009082F03LogK_exact : logRed q11EdgeS000G009082F03LogArgument = q11EdgeS000G009082F03LogK := by
  have hBridge1 : q11EdgeS000G009082F03LogArgument = N3.frac (54512406816591703941896599133554805786271321) (1562665922017164178753632733461558025000000) := rfl
  have hInt2 : (1562665922017164178753632733461558025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (266191021073733636493128619048213947863081 : Int) * 54512406816591703941896599133554805786271321 + (-9285870400862251004895103120333009660692833 : Int) * 1562665922017164178753632733461558025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G009082F03LogArgument.num = (54512406816591703941896599133554805786271321 : Int) ∧ q11EdgeS000G009082F03LogArgument.den = (1562665922017164178753632733461558025000000 : Nat) := N3.canonical hInt2 (266191021073733636493128619048213947863081) (-9285870400862251004895103120333009660692833) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 54512406816591703941896599133554805786271321 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (54512406816591703941896599133554805786271321 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 54512406816591703941896599133554805786271321 = 145 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1562665922017164178753632733461558025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1562665922017164178753632733461558025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1562665922017164178753632733461558025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (1562665922017164178753632733461558025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (50005309504549253720116247470769856800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (54512406816591703941896599133554805786271321 : Int) * 1 * (50005309504549253720116247470769856800000000 : Int) = (54512406816591703941896599133554805786271321 : Int) * 1562665922017164178753632733461558025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS000G009082F03LogArgument / pow2z (5 : Int)) = N3.frac (54512406816591703941896599133554805786271321) (50005309504549253720116247470769856800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (50005309504549253720116247470769856800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50005309504549253720116247470769856799999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (54512406816591703941896599133554805786271321 : Int) * 3 ≤ (4 : Int) * 50005309504549253720116247470769856800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 36484017568421903054775192482415009841186037 rfl
  have hBridge42 : (q11EdgeS000G009082F03LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (50005309504549253720116247470769856800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50005309504549253720116247470769856799999999 rfl
  have hInt45 : (2 : Int) * 50005309504549253720116247470769856800000000 ≤ (54512406816591703941896599133554805786271321 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 63526601440676604385457302459124703758813963 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G009082F03LogArgument / pow2z (5 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (145 : Int) - 140 = 5 := rfl
  have he : (Nat.log2 q11EdgeS000G009082F03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G009082F03LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 54512406816591703941896599133554805786271321 : Int) - (Nat.log2 1562665922017164178753632733461558025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G009082F03LogArgument (5) he hBridge42 hBridge46
theorem q11EdgeS000G009082F03LogDown_exact : rdn (q11EdgeS000G009082F03LogArgument / pow2z q11EdgeS000G009082F03LogK) = q11EdgeS000G009082F03LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G009082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS000G009082F03LogK]
  have hBridge8 : pow2z q11EdgeS000G009082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G009082F03LogArgument = N3.frac (54512406816591703941896599133554805786271321) (1562665922017164178753632733461558025000000) := rfl
  have hInt10 : (1562665922017164178753632733461558025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50005309504549253720116247470769856800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (54512406816591703941896599133554805786271321 : Int) * 1 * (50005309504549253720116247470769856800000000 : Int) = (54512406816591703941896599133554805786271321 : Int) * 1562665922017164178753632733461558025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS000G009082F03LogArgument / pow2z q11EdgeS000G009082F03LogK) = N3.frac (54512406816591703941896599133554805786271321) (50005309504549253720116247470769856800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50005309504549253720116247470769856800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1198613222210 : Int) * 50005309504549253720116247470769856800000000 ≤ (54512406816591703941896599133554805786271321 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 42143030412840561300174882982444178295812096 rfl
  have hInt18 : (54512406816591703941896599133554805786271321 : Int) * 1099511627776 < ((1198613222210 : Int)+1) * 50005309504549253720116247470769856800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7862279091708692419941364488325678504187903 rfl
  have hBridge19 : (rdn (q11EdgeS000G009082F03LogArgument / pow2z q11EdgeS000G009082F03LogK)) = N3.frac (1198613222210) 1099511627776 := root129_rdn_cert (1198613222210 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G009082F03LogDown = N3.frac (599306611105) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1198613222210 : Int) * 549755813888 = (599306611105 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G009082F03LogArgument / pow2z q11EdgeS000G009082F03LogK)) = q11EdgeS000G009082F03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G009082F03LogUp_exact : rup (q11EdgeS000G009082F03LogArgument / pow2z q11EdgeS000G009082F03LogK) = q11EdgeS000G009082F03LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G009082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS000G009082F03LogK]
  have hBridge8 : pow2z q11EdgeS000G009082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G009082F03LogArgument = N3.frac (54512406816591703941896599133554805786271321) (1562665922017164178753632733461558025000000) := rfl
  have hInt10 : (1562665922017164178753632733461558025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50005309504549253720116247470769856800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (54512406816591703941896599133554805786271321 : Int) * 1 * (50005309504549253720116247470769856800000000 : Int) = (54512406816591703941896599133554805786271321 : Int) * 1562665922017164178753632733461558025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS000G009082F03LogArgument / pow2z q11EdgeS000G009082F03LogK) = N3.frac (54512406816591703941896599133554805786271321) (50005309504549253720116247470769856800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50005309504549253720116247470769856800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1198613222211 : Int)-1) * 50005309504549253720116247470769856800000000 < (54512406816591703941896599133554805786271321 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42143030412840561300174882982444178295812095 rfl
  have hInt18 : (54512406816591703941896599133554805786271321 : Int) * 1099511627776 ≤ (1198613222211 : Int) * 50005309504549253720116247470769856800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7862279091708692419941364488325678504187904 rfl
  have hBridge19 : (rup (q11EdgeS000G009082F03LogArgument / pow2z q11EdgeS000G009082F03LogK)) = N3.frac (1198613222211) 1099511627776 := root129_rup_cert (1198613222211 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G009082F03LogUp = N3.frac (1198613222211) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1198613222211 : Int) * 1099511627776 = (1198613222211 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G009082F03LogArgument / pow2z q11EdgeS000G009082F03LogK)) = q11EdgeS000G009082F03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G009082F03LogY_exact : logCoordinate q11EdgeS000G009082F03LogDown = q11EdgeS000G009082F03LogY := by
  have hBridge1 : q11EdgeS000G009082F03LogDown = N3.frac (599306611105) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((599306611105 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (49550797217 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS000G009082F03LogDown - (1 : Rat)) = N3.frac (49550797217) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((599306611105 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1149062424993 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS000G009082F03LogDown + (1 : Rat)) = N3.frac (1149062424993) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1149062424993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1149062424993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (49550797217 : Int) * 549755813888 * (1149062424993 : Int) = (49550797217 : Int) * 549755813888 * (1149062424993 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G009082F03LogDown - (1 : Rat)) / (q11EdgeS000G009082F03LogDown + (1 : Rat))) = N3.frac (49550797217) (1149062424993) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G009082F03LogDown = ((q11EdgeS000G009082F03LogDown - (1 : Rat)) / (q11EdgeS000G009082F03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G009082F03LogDown = N3.frac (49550797217) (1149062424993) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G009082F03LogY = N3.frac (49550797217) (1149062424993) := rfl
  have hInt23 : (1149062424993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1149062424993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (49550797217 : Int) * 1149062424993 = (49550797217 : Int) * 1149062424993 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G009082F03LogDown = q11EdgeS000G009082F03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G009082F03LogH0 : Rat := ((220835220869931368702865994272453467865001343513620194482417205854084110688083222464998367659025920324774752287050925654164 : Rat) / 220698266262067453499911150184812888321210624891595788662643845604485940660880754956182655217851771175815684795258074888695)
def q11EdgeS000G009082F03LogH1 : Rat := ((55779594964539806369521705050649211044678531180862220281820560795294562601187619237517485557347421 : Rat) / 167152037614451267449316027421650763728493998041756093674411639978852429722425013112677627236064055)
def q11EdgeS000G009082F03LogH2 : Rat := ((25353138910277659445171342518875551808337294649419024628187429609582475424 : Rat) / 126597295719060613060054030601921830570846489475981431759072070097229720695)
def q11EdgeS000G009082F03LogH3 : Rat := ((2743454581410867563579270010032213436582393960913 : Rat) / 19176404322807568201623442332615163332791131926411)
def q11EdgeS000G009082F03LogH4 : Rat := ((1616209617264699284006260 : Rat) / 14523789021838731261550539)
def q11EdgeS000G009082F03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G009082F03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G009082F03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G009082F03LogP1 : Rat := ((2455281504840254945089 : Rat) / 1320344456530793751050049)
def q11EdgeS000G009082F03LogP2 : Rat := ((6028407268010626867349143040458518405217921 : Rat) / 1743309483891597109238494757510469393890102902401)
def q11EdgeS000G009082F03LogP3 : Rat := ((14801436868791062040804210202181046192026817408591864060933739969 : Rat) / 2301769013073829328364618738216760555833572535926935122892219456313267649)
def q11EdgeS000G009082F03LogP4 : Rat := ((36341694189003349992727404527653157095486725611418880524964726728763265603719499562241 : Rat) / 3039127956626386680896655044030013885972618146213747157716575272342771449498636602048684131564801)
def q11EdgeS000G009082F03LogP5 : Rat := ((89229089596820493686404371086448866984483612768545557907682885196428958782590749216040074629293370992784449 : Rat) / 4012695750219408245452930003360234333112920452574468884775342647354289830197831908294230094870032203196648814459237725249)
def q11EdgeS000G009082F03LogP6 : Rat := ((219082533380807359135895293664769864161852541421761684373949314546262381780823929492400929631766793094054138562945098609708120961 : Rat) / 5298140589546870289566013524099767346287196821175877840882214971848190154432463592405482244932554752923528912593920825112879274844494507909987201)
theorem q11EdgeS000G009082F03LogH6_exact : hsum (q11EdgeS000G009082F03LogY ^ 2) 6 0 = q11EdgeS000G009082F03LogH6 := by
  have hBridge1 : q11EdgeS000G009082F03LogY = N3.frac (49550797217) (1149062424993) := rfl
  have hInt2 : (1149062424993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1149062424993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1320344456530793751050049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (49550797217 : Int) * (49550797217 : Int) * (1320344456530793751050049 : Int) = (2455281504840254945089 : Int) * 1149062424993 * 1149062424993 := rfl
  have hBridge6 : (q11EdgeS000G009082F03LogY * q11EdgeS000G009082F03LogY) = N3.frac (2455281504840254945089) (1320344456530793751050049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082F03LogY ^ 2) = (q11EdgeS000G009082F03LogY * q11EdgeS000G009082F03LogY) := pow_two q11EdgeS000G009082F03LogY
  have hBridge8 : (q11EdgeS000G009082F03LogY ^ 2) = N3.frac (2455281504840254945089) (1320344456530793751050049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G009082F03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G009082F03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G009082F03LogH5_exact : hsum (q11EdgeS000G009082F03LogY ^ 2) 5 1 = q11EdgeS000G009082F03LogH5 := by
  have hBridge1 : q11EdgeS000G009082F03LogY = N3.frac (49550797217) (1149062424993) := rfl
  have hInt2 : (1149062424993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1149062424993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1320344456530793751050049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (49550797217 : Int) * (49550797217 : Int) * (1320344456530793751050049 : Int) = (2455281504840254945089 : Int) * 1149062424993 * 1149062424993 := rfl
  have hBridge6 : (q11EdgeS000G009082F03LogY * q11EdgeS000G009082F03LogY) = N3.frac (2455281504840254945089) (1320344456530793751050049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082F03LogY ^ 2) = (q11EdgeS000G009082F03LogY * q11EdgeS000G009082F03LogY) := pow_two q11EdgeS000G009082F03LogY
  have hBridge8 : (q11EdgeS000G009082F03LogY ^ 2) = N3.frac (2455281504840254945089) (1320344456530793751050049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G009082F03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G009082F03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1320344456530793751050049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2455281504840254945089 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1320344456530793751050049 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G009082F03LogY ^ 2) * q11EdgeS000G009082F03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G009082F03LogY ^ 2) * q11EdgeS000G009082F03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G009082F03LogY ^ 2) * q11EdgeS000G009082F03LogH6)) = q11EdgeS000G009082F03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G009082F03LogY ^ 2) 5 0 q11EdgeS000G009082F03LogH6 q11EdgeS000G009082F03LogH5 q11EdgeS000G009082F03LogH6_exact hBridge32
theorem q11EdgeS000G009082F03LogH4_exact : hsum (q11EdgeS000G009082F03LogY ^ 2) 4 2 = q11EdgeS000G009082F03LogH4 := by
  have hBridge1 : q11EdgeS000G009082F03LogY = N3.frac (49550797217) (1149062424993) := rfl
  have hInt2 : (1149062424993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1149062424993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1320344456530793751050049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (49550797217 : Int) * (49550797217 : Int) * (1320344456530793751050049 : Int) = (2455281504840254945089 : Int) * 1149062424993 * 1149062424993 := rfl
  have hBridge6 : (q11EdgeS000G009082F03LogY * q11EdgeS000G009082F03LogY) = N3.frac (2455281504840254945089) (1320344456530793751050049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082F03LogY ^ 2) = (q11EdgeS000G009082F03LogY * q11EdgeS000G009082F03LogY) := pow_two q11EdgeS000G009082F03LogY
  have hBridge8 : (q11EdgeS000G009082F03LogY ^ 2) = N3.frac (2455281504840254945089) (1320344456530793751050049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G009082F03LogH4 = N3.frac (1616209617264699284006260) (14523789021838731261550539) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G009082F03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1320344456530793751050049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14523789021838731261550539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2455281504840254945089 : Int) * (1 : Int) * (14523789021838731261550539 : Int) = (2455281504840254945089 : Int) * 1320344456530793751050049 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G009082F03LogY ^ 2) * q11EdgeS000G009082F03LogH5) = N3.frac (2455281504840254945089) (14523789021838731261550539) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14523789021838731261550539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (14523789021838731261550539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 14523789021838731261550539 + (2455281504840254945089 : Int) * 9) * (14523789021838731261550539 : Int) = (1616209617264699284006260 : Int) * 9 * 14523789021838731261550539 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G009082F03LogY ^ 2) * q11EdgeS000G009082F03LogH5)) = N3.frac (1616209617264699284006260) (14523789021838731261550539) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (14523789021838731261550539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14523789021838731261550539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1616209617264699284006260 : Int) * 14523789021838731261550539 = (1616209617264699284006260 : Int) * 14523789021838731261550539 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G009082F03LogY ^ 2) * q11EdgeS000G009082F03LogH5)) = q11EdgeS000G009082F03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G009082F03LogY ^ 2) 4 1 q11EdgeS000G009082F03LogH5 q11EdgeS000G009082F03LogH4 q11EdgeS000G009082F03LogH5_exact hBridge32
theorem q11EdgeS000G009082F03LogH3_exact : hsum (q11EdgeS000G009082F03LogY ^ 2) 3 3 = q11EdgeS000G009082F03LogH3 := by
  have hBridge1 : q11EdgeS000G009082F03LogY = N3.frac (49550797217) (1149062424993) := rfl
  have hInt2 : (1149062424993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1149062424993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1320344456530793751050049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (49550797217 : Int) * (49550797217 : Int) * (1320344456530793751050049 : Int) = (2455281504840254945089 : Int) * 1149062424993 * 1149062424993 := rfl
  have hBridge6 : (q11EdgeS000G009082F03LogY * q11EdgeS000G009082F03LogY) = N3.frac (2455281504840254945089) (1320344456530793751050049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082F03LogY ^ 2) = (q11EdgeS000G009082F03LogY * q11EdgeS000G009082F03LogY) := pow_two q11EdgeS000G009082F03LogY
  have hBridge8 : (q11EdgeS000G009082F03LogY ^ 2) = N3.frac (2455281504840254945089) (1320344456530793751050049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G009082F03LogH3 = N3.frac (2743454581410867563579270010032213436582393960913) (19176404322807568201623442332615163332791131926411) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G009082F03LogH4 = N3.frac (1616209617264699284006260) (14523789021838731261550539) := rfl
  have hInt19 : (1320344456530793751050049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (14523789021838731261550539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (19176404322807568201623442332615163332791131926411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2455281504840254945089 : Int) * (1616209617264699284006260 : Int) * (19176404322807568201623442332615163332791131926411 : Int) = (3968249581214963347349676801475817612232257140 : Int) * 1320344456530793751050049 * 14523789021838731261550539 := rfl
  have hBridge23 : ((q11EdgeS000G009082F03LogY ^ 2) * q11EdgeS000G009082F03LogH4) = N3.frac (3968249581214963347349676801475817612232257140) (19176404322807568201623442332615163332791131926411) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (19176404322807568201623442332615163332791131926411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (19176404322807568201623442332615163332791131926411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 19176404322807568201623442332615163332791131926411 + (3968249581214963347349676801475817612232257140 : Int) * 7) * (19176404322807568201623442332615163332791131926411 : Int) = (2743454581410867563579270010032213436582393960913 : Int) * 7 * 19176404322807568201623442332615163332791131926411 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G009082F03LogY ^ 2) * q11EdgeS000G009082F03LogH4)) = N3.frac (2743454581410867563579270010032213436582393960913) (19176404322807568201623442332615163332791131926411) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (19176404322807568201623442332615163332791131926411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19176404322807568201623442332615163332791131926411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2743454581410867563579270010032213436582393960913 : Int) * 19176404322807568201623442332615163332791131926411 = (2743454581410867563579270010032213436582393960913 : Int) * 19176404322807568201623442332615163332791131926411 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G009082F03LogY ^ 2) * q11EdgeS000G009082F03LogH4)) = q11EdgeS000G009082F03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G009082F03LogY ^ 2) 3 2 q11EdgeS000G009082F03LogH4 q11EdgeS000G009082F03LogH3 q11EdgeS000G009082F03LogH4_exact hBridge32
theorem q11EdgeS000G009082F03LogH2_exact : hsum (q11EdgeS000G009082F03LogY ^ 2) 2 4 = q11EdgeS000G009082F03LogH2 := by
  have hBridge1 : q11EdgeS000G009082F03LogY = N3.frac (49550797217) (1149062424993) := rfl
  have hInt2 : (1149062424993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1149062424993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1320344456530793751050049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (49550797217 : Int) * (49550797217 : Int) * (1320344456530793751050049 : Int) = (2455281504840254945089 : Int) * 1149062424993 * 1149062424993 := rfl
  have hBridge6 : (q11EdgeS000G009082F03LogY * q11EdgeS000G009082F03LogY) = N3.frac (2455281504840254945089) (1320344456530793751050049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082F03LogY ^ 2) = (q11EdgeS000G009082F03LogY * q11EdgeS000G009082F03LogY) := pow_two q11EdgeS000G009082F03LogY
  have hBridge8 : (q11EdgeS000G009082F03LogY ^ 2) = N3.frac (2455281504840254945089) (1320344456530793751050049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G009082F03LogH2 = N3.frac (25353138910277659445171342518875551808337294649419024628187429609582475424) (126597295719060613060054030601921830570846489475981431759072070097229720695) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G009082F03LogH3 = N3.frac (2743454581410867563579270010032213436582393960913) (19176404322807568201623442332615163332791131926411) := rfl
  have hInt19 : (1320344456530793751050049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (19176404322807568201623442332615163332791131926411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (25319459143812122612010806120384366114169297895196286351814414019445944139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2455281504840254945089 : Int) * (2743454581410867563579270010032213436582393960913 : Int) * (25319459143812122612010806120384366114169297895196286351814414019445944139 : Int) = (6735953293107366632107279698237138833599350844547655274603118027306257 : Int) * 1320344456530793751050049 * 19176404322807568201623442332615163332791131926411 := rfl
  have hBridge23 : ((q11EdgeS000G009082F03LogY ^ 2) * q11EdgeS000G009082F03LogH3) = N3.frac (6735953293107366632107279698237138833599350844547655274603118027306257) (25319459143812122612010806120384366114169297895196286351814414019445944139) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (25319459143812122612010806120384366114169297895196286351814414019445944139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (126597295719060613060054030601921830570846489475981431759072070097229720695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 25319459143812122612010806120384366114169297895196286351814414019445944139 + (6735953293107366632107279698237138833599350844547655274603118027306257 : Int) * 5) * (126597295719060613060054030601921830570846489475981431759072070097229720695 : Int) = (25353138910277659445171342518875551808337294649419024628187429609582475424 : Int) * 5 * 25319459143812122612010806120384366114169297895196286351814414019445944139 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G009082F03LogY ^ 2) * q11EdgeS000G009082F03LogH3)) = N3.frac (25353138910277659445171342518875551808337294649419024628187429609582475424) (126597295719060613060054030601921830570846489475981431759072070097229720695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (126597295719060613060054030601921830570846489475981431759072070097229720695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (126597295719060613060054030601921830570846489475981431759072070097229720695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (25353138910277659445171342518875551808337294649419024628187429609582475424 : Int) * 126597295719060613060054030601921830570846489475981431759072070097229720695 = (25353138910277659445171342518875551808337294649419024628187429609582475424 : Int) * 126597295719060613060054030601921830570846489475981431759072070097229720695 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G009082F03LogY ^ 2) * q11EdgeS000G009082F03LogH3)) = q11EdgeS000G009082F03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G009082F03LogY ^ 2) 2 3 q11EdgeS000G009082F03LogH3 q11EdgeS000G009082F03LogH2 q11EdgeS000G009082F03LogH3_exact hBridge32
theorem q11EdgeS000G009082F03LogH1_exact : hsum (q11EdgeS000G009082F03LogY ^ 2) 1 5 = q11EdgeS000G009082F03LogH1 := by
  have hBridge1 : q11EdgeS000G009082F03LogY = N3.frac (49550797217) (1149062424993) := rfl
  have hInt2 : (1149062424993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1149062424993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1320344456530793751050049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (49550797217 : Int) * (49550797217 : Int) * (1320344456530793751050049 : Int) = (2455281504840254945089 : Int) * 1149062424993 * 1149062424993 := rfl
  have hBridge6 : (q11EdgeS000G009082F03LogY * q11EdgeS000G009082F03LogY) = N3.frac (2455281504840254945089) (1320344456530793751050049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082F03LogY ^ 2) = (q11EdgeS000G009082F03LogY * q11EdgeS000G009082F03LogY) := pow_two q11EdgeS000G009082F03LogY
  have hBridge8 : (q11EdgeS000G009082F03LogY ^ 2) = N3.frac (2455281504840254945089) (1320344456530793751050049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G009082F03LogH1 = N3.frac (55779594964539806369521705050649211044678531180862220281820560795294562601187619237517485557347421) (167152037614451267449316027421650763728493998041756093674411639978852429722425013112677627236064055) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G009082F03LogH2 = N3.frac (25353138910277659445171342518875551808337294649419024628187429609582475424) (126597295719060613060054030601921830570846489475981431759072070097229720695) := rfl
  have hInt19 : (1320344456530793751050049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (126597295719060613060054030601921830570846489475981431759072070097229720695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (167152037614451267449316027421650763728493998041756093674411639978852429722425013112677627236064055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2455281504840254945089 : Int) * (25353138910277659445171342518875551808337294649419024628187429609582475424 : Int) * (167152037614451267449316027421650763728493998041756093674411639978852429722425013112677627236064055 : Int) = (62249093056050553083029243432289801847198500276855723683347469010419360379281533291609811992736 : Int) * 1320344456530793751050049 * 126597295719060613060054030601921830570846489475981431759072070097229720695 := rfl
  have hBridge23 : ((q11EdgeS000G009082F03LogY ^ 2) * q11EdgeS000G009082F03LogH2) = N3.frac (62249093056050553083029243432289801847198500276855723683347469010419360379281533291609811992736) (167152037614451267449316027421650763728493998041756093674411639978852429722425013112677627236064055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (167152037614451267449316027421650763728493998041756093674411639978852429722425013112677627236064055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (167152037614451267449316027421650763728493998041756093674411639978852429722425013112677627236064055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 167152037614451267449316027421650763728493998041756093674411639978852429722425013112677627236064055 + (62249093056050553083029243432289801847198500276855723683347469010419360379281533291609811992736 : Int) * 3) * (167152037614451267449316027421650763728493998041756093674411639978852429722425013112677627236064055 : Int) = (55779594964539806369521705050649211044678531180862220281820560795294562601187619237517485557347421 : Int) * 3 * 167152037614451267449316027421650763728493998041756093674411639978852429722425013112677627236064055 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G009082F03LogY ^ 2) * q11EdgeS000G009082F03LogH2)) = N3.frac (55779594964539806369521705050649211044678531180862220281820560795294562601187619237517485557347421) (167152037614451267449316027421650763728493998041756093674411639978852429722425013112677627236064055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (167152037614451267449316027421650763728493998041756093674411639978852429722425013112677627236064055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (167152037614451267449316027421650763728493998041756093674411639978852429722425013112677627236064055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (55779594964539806369521705050649211044678531180862220281820560795294562601187619237517485557347421 : Int) * 167152037614451267449316027421650763728493998041756093674411639978852429722425013112677627236064055 = (55779594964539806369521705050649211044678531180862220281820560795294562601187619237517485557347421 : Int) * 167152037614451267449316027421650763728493998041756093674411639978852429722425013112677627236064055 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G009082F03LogY ^ 2) * q11EdgeS000G009082F03LogH2)) = q11EdgeS000G009082F03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G009082F03LogY ^ 2) 1 4 q11EdgeS000G009082F03LogH2 q11EdgeS000G009082F03LogH1 q11EdgeS000G009082F03LogH2_exact hBridge32
theorem q11EdgeS000G009082F03LogH0_exact : hsum (q11EdgeS000G009082F03LogY ^ 2) 0 6 = q11EdgeS000G009082F03LogH0 := by
  have hBridge1 : q11EdgeS000G009082F03LogY = N3.frac (49550797217) (1149062424993) := rfl
  have hInt2 : (1149062424993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1149062424993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1320344456530793751050049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (49550797217 : Int) * (49550797217 : Int) * (1320344456530793751050049 : Int) = (2455281504840254945089 : Int) * 1149062424993 * 1149062424993 := rfl
  have hBridge6 : (q11EdgeS000G009082F03LogY * q11EdgeS000G009082F03LogY) = N3.frac (2455281504840254945089) (1320344456530793751050049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082F03LogY ^ 2) = (q11EdgeS000G009082F03LogY * q11EdgeS000G009082F03LogY) := pow_two q11EdgeS000G009082F03LogY
  have hBridge8 : (q11EdgeS000G009082F03LogY ^ 2) = N3.frac (2455281504840254945089) (1320344456530793751050049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G009082F03LogH0 = N3.frac (220835220869931368702865994272453467865001343513620194482417205854084110688083222464998367659025920324774752287050925654164) (220698266262067453499911150184812888321210624891595788662643845604485940660880754956182655217851771175815684795258074888695) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G009082F03LogH1 = N3.frac (55779594964539806369521705050649211044678531180862220281820560795294562601187619237517485557347421) (167152037614451267449316027421650763728493998041756093674411639978852429722425013112677627236064055) := rfl
  have hInt19 : (1320344456530793751050049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (167152037614451267449316027421650763728493998041756093674411639978852429722425013112677627236064055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (220698266262067453499911150184812888321210624891595788662643845604485940660880754956182655217851771175815684795258074888695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2455281504840254945089 : Int) * (55779594964539806369521705050649211044678531180862220281820560795294562601187619237517485557347421 : Int) * (220698266262067453499911150184812888321210624891595788662643845604485940660880754956182655217851771175815684795258074888695 : Int) = (136954607863915202954844087640579543790718622024405819773360249598170027202467508815712441174149148959067491792850765469 : Int) * 1320344456530793751050049 * 167152037614451267449316027421650763728493998041756093674411639978852429722425013112677627236064055 := rfl
  have hBridge23 : ((q11EdgeS000G009082F03LogY ^ 2) * q11EdgeS000G009082F03LogH1) = N3.frac (136954607863915202954844087640579543790718622024405819773360249598170027202467508815712441174149148959067491792850765469) (220698266262067453499911150184812888321210624891595788662643845604485940660880754956182655217851771175815684795258074888695) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (220698266262067453499911150184812888321210624891595788662643845604485940660880754956182655217851771175815684795258074888695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (220698266262067453499911150184812888321210624891595788662643845604485940660880754956182655217851771175815684795258074888695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 220698266262067453499911150184812888321210624891595788662643845604485940660880754956182655217851771175815684795258074888695 + (136954607863915202954844087640579543790718622024405819773360249598170027202467508815712441174149148959067491792850765469 : Int) * 1) * (220698266262067453499911150184812888321210624891595788662643845604485940660880754956182655217851771175815684795258074888695 : Int) = (220835220869931368702865994272453467865001343513620194482417205854084110688083222464998367659025920324774752287050925654164 : Int) * 1 * 220698266262067453499911150184812888321210624891595788662643845604485940660880754956182655217851771175815684795258074888695 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G009082F03LogY ^ 2) * q11EdgeS000G009082F03LogH1)) = N3.frac (220835220869931368702865994272453467865001343513620194482417205854084110688083222464998367659025920324774752287050925654164) (220698266262067453499911150184812888321210624891595788662643845604485940660880754956182655217851771175815684795258074888695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (220698266262067453499911150184812888321210624891595788662643845604485940660880754956182655217851771175815684795258074888695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (220698266262067453499911150184812888321210624891595788662643845604485940660880754956182655217851771175815684795258074888695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (220835220869931368702865994272453467865001343513620194482417205854084110688083222464998367659025920324774752287050925654164 : Int) * 220698266262067453499911150184812888321210624891595788662643845604485940660880754956182655217851771175815684795258074888695 = (220835220869931368702865994272453467865001343513620194482417205854084110688083222464998367659025920324774752287050925654164 : Int) * 220698266262067453499911150184812888321210624891595788662643845604485940660880754956182655217851771175815684795258074888695 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G009082F03LogY ^ 2) * q11EdgeS000G009082F03LogH1)) = q11EdgeS000G009082F03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G009082F03LogY ^ 2) 0 5 q11EdgeS000G009082F03LogH1 q11EdgeS000G009082F03LogH0 q11EdgeS000G009082F03LogH1_exact hBridge32
theorem q11EdgeS000G009082F03LogP0_exact : (q11EdgeS000G009082F03LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G009082F03LogP0 := by
  have hBridge1 : q11EdgeS000G009082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G009082F03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G009082F03LogP1_exact : (q11EdgeS000G009082F03LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G009082F03LogP1 := by
  have hBridge1 : q11EdgeS000G009082F03LogP1 = N3.frac (2455281504840254945089) (1320344456530793751050049) := rfl
  have hBridge2 : q11EdgeS000G009082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G009082F03LogY = N3.frac (49550797217) (1149062424993) := rfl
  have hInt4 : (1149062424993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1149062424993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1320344456530793751050049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (49550797217 : Int) * (49550797217 : Int) * (1320344456530793751050049 : Int) = (2455281504840254945089 : Int) * 1149062424993 * 1149062424993 := rfl
  have hBridge8 : (q11EdgeS000G009082F03LogY * q11EdgeS000G009082F03LogY) = N3.frac (2455281504840254945089) (1320344456530793751050049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G009082F03LogY ^ 2) = (q11EdgeS000G009082F03LogY * q11EdgeS000G009082F03LogY) := pow_two q11EdgeS000G009082F03LogY
  have hBridge10 : (q11EdgeS000G009082F03LogY ^ 2) = N3.frac (2455281504840254945089) (1320344456530793751050049) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1320344456530793751050049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1320344456530793751050049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (2455281504840254945089 : Int) * (1320344456530793751050049 : Int) = (2455281504840254945089 : Int) * 1 * 1320344456530793751050049 := rfl
  have hBridge15 : (q11EdgeS000G009082F03LogP0 * (q11EdgeS000G009082F03LogY ^ 2)) = N3.frac (2455281504840254945089) (1320344456530793751050049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1320344456530793751050049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1320344456530793751050049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2455281504840254945089 : Int) * 1320344456530793751050049 = (2455281504840254945089 : Int) * 1320344456530793751050049 := rfl
  have hBridge19 : (q11EdgeS000G009082F03LogP0 * (q11EdgeS000G009082F03LogY ^ 2)) = q11EdgeS000G009082F03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G009082F03LogY ^ 2) 0 q11EdgeS000G009082F03LogP0 q11EdgeS000G009082F03LogP1 q11EdgeS000G009082F03LogP0_exact hBridge19
theorem q11EdgeS000G009082F03LogP2_exact : (q11EdgeS000G009082F03LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G009082F03LogP2 := by
  have hBridge1 : q11EdgeS000G009082F03LogP2 = N3.frac (6028407268010626867349143040458518405217921) (1743309483891597109238494757510469393890102902401) := rfl
  have hBridge2 : q11EdgeS000G009082F03LogP1 = N3.frac (2455281504840254945089) (1320344456530793751050049) := rfl
  have hBridge3 : q11EdgeS000G009082F03LogY = N3.frac (49550797217) (1149062424993) := rfl
  have hInt4 : (1149062424993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1149062424993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1320344456530793751050049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (49550797217 : Int) * (49550797217 : Int) * (1320344456530793751050049 : Int) = (2455281504840254945089 : Int) * 1149062424993 * 1149062424993 := rfl
  have hBridge8 : (q11EdgeS000G009082F03LogY * q11EdgeS000G009082F03LogY) = N3.frac (2455281504840254945089) (1320344456530793751050049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G009082F03LogY ^ 2) = (q11EdgeS000G009082F03LogY * q11EdgeS000G009082F03LogY) := pow_two q11EdgeS000G009082F03LogY
  have hBridge10 : (q11EdgeS000G009082F03LogY ^ 2) = N3.frac (2455281504840254945089) (1320344456530793751050049) := hBridge9.trans hBridge8
  have hInt11 : (1320344456530793751050049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1320344456530793751050049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1743309483891597109238494757510469393890102902401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2455281504840254945089 : Int) * (2455281504840254945089 : Int) * (1743309483891597109238494757510469393890102902401 : Int) = (6028407268010626867349143040458518405217921 : Int) * 1320344456530793751050049 * 1320344456530793751050049 := rfl
  have hBridge15 : (q11EdgeS000G009082F03LogP1 * (q11EdgeS000G009082F03LogY ^ 2)) = N3.frac (6028407268010626867349143040458518405217921) (1743309483891597109238494757510469393890102902401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1743309483891597109238494757510469393890102902401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1743309483891597109238494757510469393890102902401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6028407268010626867349143040458518405217921 : Int) * 1743309483891597109238494757510469393890102902401 = (6028407268010626867349143040458518405217921 : Int) * 1743309483891597109238494757510469393890102902401 := rfl
  have hBridge19 : (q11EdgeS000G009082F03LogP1 * (q11EdgeS000G009082F03LogY ^ 2)) = q11EdgeS000G009082F03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G009082F03LogY ^ 2) 1 q11EdgeS000G009082F03LogP1 q11EdgeS000G009082F03LogP2 q11EdgeS000G009082F03LogP1_exact hBridge19
theorem q11EdgeS000G009082F03LogP3_exact : (q11EdgeS000G009082F03LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G009082F03LogP3 := by
  have hBridge1 : q11EdgeS000G009082F03LogP3 = N3.frac (14801436868791062040804210202181046192026817408591864060933739969) (2301769013073829328364618738216760555833572535926935122892219456313267649) := rfl
  have hBridge2 : q11EdgeS000G009082F03LogP2 = N3.frac (6028407268010626867349143040458518405217921) (1743309483891597109238494757510469393890102902401) := rfl
  have hBridge3 : q11EdgeS000G009082F03LogY = N3.frac (49550797217) (1149062424993) := rfl
  have hInt4 : (1149062424993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1149062424993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1320344456530793751050049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (49550797217 : Int) * (49550797217 : Int) * (1320344456530793751050049 : Int) = (2455281504840254945089 : Int) * 1149062424993 * 1149062424993 := rfl
  have hBridge8 : (q11EdgeS000G009082F03LogY * q11EdgeS000G009082F03LogY) = N3.frac (2455281504840254945089) (1320344456530793751050049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G009082F03LogY ^ 2) = (q11EdgeS000G009082F03LogY * q11EdgeS000G009082F03LogY) := pow_two q11EdgeS000G009082F03LogY
  have hBridge10 : (q11EdgeS000G009082F03LogY ^ 2) = N3.frac (2455281504840254945089) (1320344456530793751050049) := hBridge9.trans hBridge8
  have hInt11 : (1743309483891597109238494757510469393890102902401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1320344456530793751050049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2301769013073829328364618738216760555833572535926935122892219456313267649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6028407268010626867349143040458518405217921 : Int) * (2455281504840254945089 : Int) * (2301769013073829328364618738216760555833572535926935122892219456313267649 : Int) = (14801436868791062040804210202181046192026817408591864060933739969 : Int) * 1743309483891597109238494757510469393890102902401 * 1320344456530793751050049 := rfl
  have hBridge15 : (q11EdgeS000G009082F03LogP2 * (q11EdgeS000G009082F03LogY ^ 2)) = N3.frac (14801436868791062040804210202181046192026817408591864060933739969) (2301769013073829328364618738216760555833572535926935122892219456313267649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2301769013073829328364618738216760555833572535926935122892219456313267649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2301769013073829328364618738216760555833572535926935122892219456313267649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14801436868791062040804210202181046192026817408591864060933739969 : Int) * 2301769013073829328364618738216760555833572535926935122892219456313267649 = (14801436868791062040804210202181046192026817408591864060933739969 : Int) * 2301769013073829328364618738216760555833572535926935122892219456313267649 := rfl
  have hBridge19 : (q11EdgeS000G009082F03LogP2 * (q11EdgeS000G009082F03LogY ^ 2)) = q11EdgeS000G009082F03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G009082F03LogY ^ 2) 2 q11EdgeS000G009082F03LogP2 q11EdgeS000G009082F03LogP3 q11EdgeS000G009082F03LogP2_exact hBridge19
theorem q11EdgeS000G009082F03LogP4_exact : (q11EdgeS000G009082F03LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G009082F03LogP4 := by
  have hBridge1 : q11EdgeS000G009082F03LogP4 = N3.frac (36341694189003349992727404527653157095486725611418880524964726728763265603719499562241) (3039127956626386680896655044030013885972618146213747157716575272342771449498636602048684131564801) := rfl
  have hBridge2 : q11EdgeS000G009082F03LogP3 = N3.frac (14801436868791062040804210202181046192026817408591864060933739969) (2301769013073829328364618738216760555833572535926935122892219456313267649) := rfl
  have hBridge3 : q11EdgeS000G009082F03LogY = N3.frac (49550797217) (1149062424993) := rfl
  have hInt4 : (1149062424993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1149062424993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1320344456530793751050049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (49550797217 : Int) * (49550797217 : Int) * (1320344456530793751050049 : Int) = (2455281504840254945089 : Int) * 1149062424993 * 1149062424993 := rfl
  have hBridge8 : (q11EdgeS000G009082F03LogY * q11EdgeS000G009082F03LogY) = N3.frac (2455281504840254945089) (1320344456530793751050049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G009082F03LogY ^ 2) = (q11EdgeS000G009082F03LogY * q11EdgeS000G009082F03LogY) := pow_two q11EdgeS000G009082F03LogY
  have hBridge10 : (q11EdgeS000G009082F03LogY ^ 2) = N3.frac (2455281504840254945089) (1320344456530793751050049) := hBridge9.trans hBridge8
  have hInt11 : (2301769013073829328364618738216760555833572535926935122892219456313267649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1320344456530793751050049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3039127956626386680896655044030013885972618146213747157716575272342771449498636602048684131564801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14801436868791062040804210202181046192026817408591864060933739969 : Int) * (2455281504840254945089 : Int) * (3039127956626386680896655044030013885972618146213747157716575272342771449498636602048684131564801 : Int) = (36341694189003349992727404527653157095486725611418880524964726728763265603719499562241 : Int) * 2301769013073829328364618738216760555833572535926935122892219456313267649 * 1320344456530793751050049 := rfl
  have hBridge15 : (q11EdgeS000G009082F03LogP3 * (q11EdgeS000G009082F03LogY ^ 2)) = N3.frac (36341694189003349992727404527653157095486725611418880524964726728763265603719499562241) (3039127956626386680896655044030013885972618146213747157716575272342771449498636602048684131564801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3039127956626386680896655044030013885972618146213747157716575272342771449498636602048684131564801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3039127956626386680896655044030013885972618146213747157716575272342771449498636602048684131564801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (36341694189003349992727404527653157095486725611418880524964726728763265603719499562241 : Int) * 3039127956626386680896655044030013885972618146213747157716575272342771449498636602048684131564801 = (36341694189003349992727404527653157095486725611418880524964726728763265603719499562241 : Int) * 3039127956626386680896655044030013885972618146213747157716575272342771449498636602048684131564801 := rfl
  have hBridge19 : (q11EdgeS000G009082F03LogP3 * (q11EdgeS000G009082F03LogY ^ 2)) = q11EdgeS000G009082F03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G009082F03LogY ^ 2) 3 q11EdgeS000G009082F03LogP3 q11EdgeS000G009082F03LogP4 q11EdgeS000G009082F03LogP3_exact hBridge19
theorem q11EdgeS000G009082F03LogP5_exact : (q11EdgeS000G009082F03LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G009082F03LogP5 := by
  have hBridge1 : q11EdgeS000G009082F03LogP5 = N3.frac (89229089596820493686404371086448866984483612768545557907682885196428958782590749216040074629293370992784449) (4012695750219408245452930003360234333112920452574468884775342647354289830197831908294230094870032203196648814459237725249) := rfl
  have hBridge2 : q11EdgeS000G009082F03LogP4 = N3.frac (36341694189003349992727404527653157095486725611418880524964726728763265603719499562241) (3039127956626386680896655044030013885972618146213747157716575272342771449498636602048684131564801) := rfl
  have hBridge3 : q11EdgeS000G009082F03LogY = N3.frac (49550797217) (1149062424993) := rfl
  have hInt4 : (1149062424993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1149062424993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1320344456530793751050049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (49550797217 : Int) * (49550797217 : Int) * (1320344456530793751050049 : Int) = (2455281504840254945089 : Int) * 1149062424993 * 1149062424993 := rfl
  have hBridge8 : (q11EdgeS000G009082F03LogY * q11EdgeS000G009082F03LogY) = N3.frac (2455281504840254945089) (1320344456530793751050049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G009082F03LogY ^ 2) = (q11EdgeS000G009082F03LogY * q11EdgeS000G009082F03LogY) := pow_two q11EdgeS000G009082F03LogY
  have hBridge10 : (q11EdgeS000G009082F03LogY ^ 2) = N3.frac (2455281504840254945089) (1320344456530793751050049) := hBridge9.trans hBridge8
  have hInt11 : (3039127956626386680896655044030013885972618146213747157716575272342771449498636602048684131564801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1320344456530793751050049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4012695750219408245452930003360234333112920452574468884775342647354289830197831908294230094870032203196648814459237725249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (36341694189003349992727404527653157095486725611418880524964726728763265603719499562241 : Int) * (2455281504840254945089 : Int) * (4012695750219408245452930003360234333112920452574468884775342647354289830197831908294230094870032203196648814459237725249 : Int) = (89229089596820493686404371086448866984483612768545557907682885196428958782590749216040074629293370992784449 : Int) * 3039127956626386680896655044030013885972618146213747157716575272342771449498636602048684131564801 * 1320344456530793751050049 := rfl
  have hBridge15 : (q11EdgeS000G009082F03LogP4 * (q11EdgeS000G009082F03LogY ^ 2)) = N3.frac (89229089596820493686404371086448866984483612768545557907682885196428958782590749216040074629293370992784449) (4012695750219408245452930003360234333112920452574468884775342647354289830197831908294230094870032203196648814459237725249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4012695750219408245452930003360234333112920452574468884775342647354289830197831908294230094870032203196648814459237725249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4012695750219408245452930003360234333112920452574468884775342647354289830197831908294230094870032203196648814459237725249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (89229089596820493686404371086448866984483612768545557907682885196428958782590749216040074629293370992784449 : Int) * 4012695750219408245452930003360234333112920452574468884775342647354289830197831908294230094870032203196648814459237725249 = (89229089596820493686404371086448866984483612768545557907682885196428958782590749216040074629293370992784449 : Int) * 4012695750219408245452930003360234333112920452574468884775342647354289830197831908294230094870032203196648814459237725249 := rfl
  have hBridge19 : (q11EdgeS000G009082F03LogP4 * (q11EdgeS000G009082F03LogY ^ 2)) = q11EdgeS000G009082F03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G009082F03LogY ^ 2) 4 q11EdgeS000G009082F03LogP4 q11EdgeS000G009082F03LogP5 q11EdgeS000G009082F03LogP4_exact hBridge19
theorem q11EdgeS000G009082F03LogP6_exact : (q11EdgeS000G009082F03LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G009082F03LogP6 := by
  have hBridge1 : q11EdgeS000G009082F03LogP6 = N3.frac (219082533380807359135895293664769864161852541421761684373949314546262381780823929492400929631766793094054138562945098609708120961) (5298140589546870289566013524099767346287196821175877840882214971848190154432463592405482244932554752923528912593920825112879274844494507909987201) := rfl
  have hBridge2 : q11EdgeS000G009082F03LogP5 = N3.frac (89229089596820493686404371086448866984483612768545557907682885196428958782590749216040074629293370992784449) (4012695750219408245452930003360234333112920452574468884775342647354289830197831908294230094870032203196648814459237725249) := rfl
  have hBridge3 : q11EdgeS000G009082F03LogY = N3.frac (49550797217) (1149062424993) := rfl
  have hInt4 : (1149062424993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1149062424993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1320344456530793751050049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (49550797217 : Int) * (49550797217 : Int) * (1320344456530793751050049 : Int) = (2455281504840254945089 : Int) * 1149062424993 * 1149062424993 := rfl
  have hBridge8 : (q11EdgeS000G009082F03LogY * q11EdgeS000G009082F03LogY) = N3.frac (2455281504840254945089) (1320344456530793751050049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G009082F03LogY ^ 2) = (q11EdgeS000G009082F03LogY * q11EdgeS000G009082F03LogY) := pow_two q11EdgeS000G009082F03LogY
  have hBridge10 : (q11EdgeS000G009082F03LogY ^ 2) = N3.frac (2455281504840254945089) (1320344456530793751050049) := hBridge9.trans hBridge8
  have hInt11 : (4012695750219408245452930003360234333112920452574468884775342647354289830197831908294230094870032203196648814459237725249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1320344456530793751050049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5298140589546870289566013524099767346287196821175877840882214971848190154432463592405482244932554752923528912593920825112879274844494507909987201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (89229089596820493686404371086448866984483612768545557907682885196428958782590749216040074629293370992784449 : Int) * (2455281504840254945089 : Int) * (5298140589546870289566013524099767346287196821175877840882214971848190154432463592405482244932554752923528912593920825112879274844494507909987201 : Int) = (219082533380807359135895293664769864161852541421761684373949314546262381780823929492400929631766793094054138562945098609708120961 : Int) * 4012695750219408245452930003360234333112920452574468884775342647354289830197831908294230094870032203196648814459237725249 * 1320344456530793751050049 := rfl
  have hBridge15 : (q11EdgeS000G009082F03LogP5 * (q11EdgeS000G009082F03LogY ^ 2)) = N3.frac (219082533380807359135895293664769864161852541421761684373949314546262381780823929492400929631766793094054138562945098609708120961) (5298140589546870289566013524099767346287196821175877840882214971848190154432463592405482244932554752923528912593920825112879274844494507909987201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5298140589546870289566013524099767346287196821175877840882214971848190154432463592405482244932554752923528912593920825112879274844494507909987201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5298140589546870289566013524099767346287196821175877840882214971848190154432463592405482244932554752923528912593920825112879274844494507909987201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (219082533380807359135895293664769864161852541421761684373949314546262381780823929492400929631766793094054138562945098609708120961 : Int) * 5298140589546870289566013524099767346287196821175877840882214971848190154432463592405482244932554752923528912593920825112879274844494507909987201 = (219082533380807359135895293664769864161852541421761684373949314546262381780823929492400929631766793094054138562945098609708120961 : Int) * 5298140589546870289566013524099767346287196821175877840882214971848190154432463592405482244932554752923528912593920825112879274844494507909987201 := rfl
  have hBridge19 : (q11EdgeS000G009082F03LogP5 * (q11EdgeS000G009082F03LogY ^ 2)) = q11EdgeS000G009082F03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G009082F03LogY ^ 2) 5 q11EdgeS000G009082F03LogP5 q11EdgeS000G009082F03LogP6 q11EdgeS000G009082F03LogP5_exact hBridge19
def q11EdgeS000G009082F03LogPositive : QI := ⟨((976375956277 : Rat) / 274877906944), ((1952751912555 : Rat) / 549755813888)⟩
theorem q11EdgeS000G009082F03LogPositive_exact : logPos q11EdgeS000G009082F03LogArgument q11EdgeS000G009082F03LogK = q11EdgeS000G009082F03LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G009082F03LogArgument q11EdgeS000G009082F03LogK q11EdgeS000G009082F03LogDown q11EdgeS000G009082F03LogUp q11EdgeS000G009082F03LogY q11EdgeS000G009082F03LogH0 q11EdgeS000G009082F03LogP6 q11EdgeS000G009082F03LogPositive
    q11EdgeS000G009082F03LogDown_exact q11EdgeS000G009082F03LogUp_exact q11EdgeS000G009082F03LogY_exact q11EdgeS000G009082F03LogH0_exact q11EdgeS000G009082F03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G009082F03LogDown = N3.frac (599306611105) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G009082F03LogUp = N3.frac (1198613222211) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G009082F03LogY = N3.frac (49550797217) (1149062424993) := rfl
  have hBridge7 : q11EdgeS000G009082F03LogH0 = N3.frac (220835220869931368702865994272453467865001343513620194482417205854084110688083222464998367659025920324774752287050925654164) (220698266262067453499911150184812888321210624891595788662643845604485940660880754956182655217851771175815684795258074888695) := rfl
  have hBridge8 : q11EdgeS000G009082F03LogP6 = N3.frac (219082533380807359135895293664769864161852541421761684373949314546262381780823929492400929631766793094054138562945098609708120961) (5298140589546870289566013524099767346287196821175877840882214971848190154432463592405482244932554752923528912593920825112879274844494507909987201) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (599306611105 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 599306611104 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G009082F03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1149062424993 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1149062424992 rfl
  have hInt15 : (0 : Int) * 1149062424993 ≤ (49550797217 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 49550797217 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS000G009082F03LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1149062424993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (220698266262067453499911150184812888321210624891595788662643845604485940660880754956182655217851771175815684795258074888695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (253596085022842025768348171341400917574330769355453944666243873620977698934966341341155845262870380891302909725644162238868675261154135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (49550797217 : Int) * (220835220869931368702865994272453467865001343513620194482417205854084110688083222464998367659025920324774752287050925654164 : Int) * (253596085022842025768348171341400917574330769355453944666243873620977698934966341341155845262870380891302909725644162238868675261154135 : Int) = (10942561247697375583302973208919425235247107503875952534354357239267467059966994094783032996108404377759712531777067392041623435661588 : Int) * 1149062424993 * 220698266262067453499911150184812888321210624891595788662643845604485940660880754956182655217851771175815684795258074888695 := rfl
  have hBridge21 : (q11EdgeS000G009082F03LogY * q11EdgeS000G009082F03LogH0) = N3.frac (10942561247697375583302973208919425235247107503875952534354357239267467059966994094783032996108404377759712531777067392041623435661588) (253596085022842025768348171341400917574330769355453944666243873620977698934966341341155845262870380891302909725644162238868675261154135) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (253596085022842025768348171341400917574330769355453944666243873620977698934966341341155845262870380891302909725644162238868675261154135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (253596085022842025768348171341400917574330769355453944666243873620977698934966341341155845262870380891302909725644162238868675261154135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (10942561247697375583302973208919425235247107503875952534354357239267467059966994094783032996108404377759712531777067392041623435661588 : Int) * (253596085022842025768348171341400917574330769355453944666243873620977698934966341341155845262870380891302909725644162238868675261154135 : Int) = (21885122495394751166605946417838850470494215007751905068708714478534934119933988189566065992216808755519425063554134784083246871323176 : Int) * 1 * 253596085022842025768348171341400917574330769355453944666243873620977698934966341341155845262870380891302909725644162238868675261154135 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS000G009082F03LogY * q11EdgeS000G009082F03LogH0)) = N3.frac (21885122495394751166605946417838850470494215007751905068708714478534934119933988189566065992216808755519425063554134784083246871323176) (253596085022842025768348171341400917574330769355453944666243873620977698934966341341155845262870380891302909725644162238868675261154135) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1149062424993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (5298140589546870289566013524099767346287196821175877840882214971848190154432463592405482244932554752923528912593920825112879274844494507909987201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (6087894273778569441962347605557912514191882754368635165599650930037012605910353783132627766509806950125058088592319001174048512509266202234320113344652514593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (49550797217 : Int) * (219082533380807359135895293664769864161852541421761684373949314546262381780823929492400929631766793094054138562945098609708120961 : Int) * (6087894273778569441962347605557912514191882754368635165599650930037012605910353783132627766509806950125058088592319001174048512509266202234320113344652514593 : Int) = (10855714185339018892284040042127676316056590947045806093313920082517995644897041869459064206645962846037872628352112371513715729296618165537 : Int) * 1149062424993 * 5298140589546870289566013524099767346287196821175877840882214971848190154432463592405482244932554752923528912593920825112879274844494507909987201 := rfl
  have hBridge31 : (q11EdgeS000G009082F03LogY * q11EdgeS000G009082F03LogP6) = N3.frac (10855714185339018892284040042127676316056590947045806093313920082517995644897041869459064206645962846037872628352112371513715729296618165537) (6087894273778569441962347605557912514191882754368635165599650930037012605910353783132627766509806950125058088592319001174048512509266202234320113344652514593) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1149062424993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1149062424993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1320344456530793751050049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (49550797217 : Int) * (49550797217 : Int) * (1320344456530793751050049 : Int) = (2455281504840254945089 : Int) * 1149062424993 * 1149062424993 := rfl
  have hBridge36 : (q11EdgeS000G009082F03LogY * q11EdgeS000G009082F03LogY) = N3.frac (2455281504840254945089) (1320344456530793751050049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS000G009082F03LogY ^ 2) = (q11EdgeS000G009082F03LogY * q11EdgeS000G009082F03LogY) := pow_two q11EdgeS000G009082F03LogY
  have hBridge38 : (q11EdgeS000G009082F03LogY ^ 2) = N3.frac (2455281504840254945089) (1320344456530793751050049) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1320344456530793751050049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1320344456530793751050049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1320344456530793751050049 - (2455281504840254945089 : Int) * 1) * (1320344456530793751050049 : Int) = (1317889175025953496104960 : Int) * 1 * 1320344456530793751050049 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS000G009082F03LogY ^ 2)) = N3.frac (1317889175025953496104960) (1320344456530793751050049) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (6087894273778569441962347605557912514191882754368635165599650930037012605910353783132627766509806950125058088592319001174048512509266202234320113344652514593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1320344456530793751050049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (6076573368737542518182737239096103978589817567556902627644313509777865274254848680791271689822878081042712714021826236313687484366523145445380799154849054720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1317889175025953496104960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (10855714185339018892284040042127676316056590947045806093313920082517995644897041869459064206645962846037872628352112371513715729296618165537 : Int) * 1320344456530793751050049 * (6076573368737542518182737239096103978589817567556902627644313509777865274254848680791271689822878081042712714021826236313687484366523145445380799154849054720 : Int) = (10855714185339018892284040042127676316056590947045806093313920082517995644897041869459064206645962846037872628352112371513715729296618165537 : Int) * 6087894273778569441962347605557912514191882754368635165599650930037012605910353783132627766509806950125058088592319001174048512509266202234320113344652514593 * (1317889175025953496104960 : Int) := rfl
  have hBridge49 : ((q11EdgeS000G009082F03LogY * q11EdgeS000G009082F03LogP6) / ((1 : Rat) - (q11EdgeS000G009082F03LogY ^ 2))) = N3.frac (10855714185339018892284040042127676316056590947045806093313920082517995644897041869459064206645962846037872628352112371513715729296618165537) (6076573368737542518182737239096103978589817567556902627644313509777865274254848680791271689822878081042712714021826236313687484366523145445380799154849054720) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (6076573368737542518182737239096103978589817567556902627644313509777865274254848680791271689822878081042712714021826236313687484366523145445380799154849054720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (3038286684368771259091368619548051989294908783778451313822156754888932637127424340395635844911439040521356357010913118156843742183261572722690399577424527360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (10855714185339018892284040042127676316056590947045806093313920082517995644897041869459064206645962846037872628352112371513715729296618165537 : Int) * (3038286684368771259091368619548051989294908783778451313822156754888932637127424340395635844911439040521356357010913118156843742183261572722690399577424527360 : Int) = (10855714185339018892284040042127676316056590947045806093313920082517995644897041869459064206645962846037872628352112371513715729296618165537 : Int) * 1 * 6076573368737542518182737239096103978589817567556902627644313509777865274254848680791271689822878081042712714021826236313687484366523145445380799154849054720 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS000G009082F03LogY * q11EdgeS000G009082F03LogP6) / ((1 : Rat) - (q11EdgeS000G009082F03LogY ^ 2)))) = N3.frac (10855714185339018892284040042127676316056590947045806093313920082517995644897041869459064206645962846037872628352112371513715729296618165537) (3038286684368771259091368619548051989294908783778451313822156754888932637127424340395635844911439040521356357010913118156843742183261572722690399577424527360) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge60 : (q11EdgeS000G009082F03LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS000G009082F03LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS000G009082F03LogK : Rat) = N3.frac (5) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS000G009082F03LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1198613222211 : Int) * 549755813888 - (599306611105 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS000G009082F03LogUp - q11EdgeS000G009082F03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1198613222210 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (599306611105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1198613222210 : Int) = (1 : Int) * 1099511627776 * (599306611105 : Int) := rfl
  have hBridge76 : ((q11EdgeS000G009082F03LogUp - q11EdgeS000G009082F03LogDown) / q11EdgeS000G009082F03LogDown) = N3.frac (1) (1198613222210) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (253596085022842025768348171341400917574330769355453944666243873620977698934966341341155845262870380891302909725644162238868675261154135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (3038286684368771259091368619548051989294908783778451313822156754888932637127424340395635844911439040521356357010913118156843742183261572722690399577424527360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (11140384509352161283335018271676190627414665540520988150681241434592753002800555914783998098008609815244973309040014766575093721338625766649864798450556600320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((21885122495394751166605946417838850470494215007751905068708714478534934119933988189566065992216808755519425063554134784083246871323176 : Int) * 3038286684368771259091368619548051989294908783778451313822156754888932637127424340395635844911439040521356357010913118156843742183261572722690399577424527360 - (10855714185339018892284040042127676316056590947045806093313920082517995644897041869459064206645962846037872628352112371513715729296618165537 : Int) * 253596085022842025768348171341400917574330769355453944666243873620977698934966341341155845262870380891302909725644162238868675261154135) * (11140384509352161283335018271676190627414665540520988150681241434592753002800555914783998098008609815244973309040014766575093721338625766649864798450556600320 : Int) = (961405534359924138720027934578263520821404443171377249402124790293168019128780361427881411592459413576293277537932760585228502313662603626344864400312611463 : Int) * 253596085022842025768348171341400917574330769355453944666243873620977698934966341341155845262870380891302909725644162238868675261154135 * 3038286684368771259091368619548051989294908783778451313822156754888932637127424340395635844911439040521356357010913118156843742183261572722690399577424527360 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS000G009082F03LogY * q11EdgeS000G009082F03LogH0)) - ((2 : Rat) * ((q11EdgeS000G009082F03LogY * q11EdgeS000G009082F03LogP6) / ((1 : Rat) - (q11EdgeS000G009082F03LogY ^ 2))))) = N3.frac (961405534359924138720027934578263520821404443171377249402124790293168019128780361427881411592459413576293277537932760585228502313662603626344864400312611463) (11140384509352161283335018271676190627414665540520988150681241434592753002800555914783998098008609815244973309040014766575093721338625766649864798450556600320) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS000G009082F03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (11140384509352161283335018271676190627414665540520988150681241434592753002800555914783998098008609815244973309040014766575093721338625766649864798450556600320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (212485971629183984438610425408862888859074889002246630681633785907607135826121443076782190284893223099612680607605262118818163325092807133672042817126400000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((961405534359924138720027934578263520821404443171377249402124790293168019128780361427881411592459413576293277537932760585228502313662603626344864400312611463 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 11140384509352161283335018271676190627414665540520988150681241434592753002800555914783998098008609815244973309040014766575093721338625766649864798450556600320) * (212485971629183984438610425408862888859074889002246630681633785907607135826121443076782190284893223099612680607605262118818163325092807133672042817126400000000000000000000 : Int) = (754757616031944761210098664969558021784235012701907575243867378116755785997792582949584772331415051611175864064341647902607689223141353522748144688383253412667117628293419 : Int) * 11140384509352161283335018271676190627414665540520988150681241434592753002800555914783998098008609815244973309040014766575093721338625766649864798450556600320 * 200000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS000G009082F03LogY * q11EdgeS000G009082F03LogH0)) - ((2 : Rat) * ((q11EdgeS000G009082F03LogY * q11EdgeS000G009082F03LogP6) / ((1 : Rat) - (q11EdgeS000G009082F03LogY ^ 2))))) + ((q11EdgeS000G009082F03LogK : Rat) * L2.lo)) = N3.frac (754757616031944761210098664969558021784235012701907575243867378116755785997792582949584772331415051611175864064341647902607689223141353522748144688383253412667117628293419) (212485971629183984438610425408862888859074889002246630681633785907607135826121443076782190284893223099612680607605262118818163325092807133672042817126400000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (253596085022842025768348171341400917574330769355453944666243873620977698934966341341155845262870380891302909725644162238868675261154135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (3038286684368771259091368619548051989294908783778451313822156754888932637127424340395635844911439040521356357010913118156843742183261572722690399577424527360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (33421153528056483850005054815028571882243996621562964452043724303778259008401667744351994294025829445734919927120044299725281164015877299949594395351669800960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((21885122495394751166605946417838850470494215007751905068708714478534934119933988189566065992216808755519425063554134784083246871323176 : Int) * 3038286684368771259091368619548051989294908783778451313822156754888932637127424340395635844911439040521356357010913118156843742183261572722690399577424527360 + (10855714185339018892284040042127676316056590947045806093313920082517995644897041869459064206645962846037872628352112371513715729296618165537 : Int) * 253596085022842025768348171341400917574330769355453944666243873620977698934966341341155845262870380891302909725644162238868675261154135) * (33421153528056483850005054815028571882243996621562964452043724303778259008401667744351994294025829445734919927120044299725281164015877299949594395351669800960 : Int) = (2884216603079772654985795881193206192713094256323010701451375205887238110292582899679548422512299368828292378824980894588883330687459984180780637726537476203 : Int) * 253596085022842025768348171341400917574330769355453944666243873620977698934966341341155845262870380891302909725644162238868675261154135 * 3038286684368771259091368619548051989294908783778451313822156754888932637127424340395635844911439040521356357010913118156843742183261572722690399577424527360 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS000G009082F03LogY * q11EdgeS000G009082F03LogH0)) + ((2 : Rat) * ((q11EdgeS000G009082F03LogY * q11EdgeS000G009082F03LogP6) / ((1 : Rat) - (q11EdgeS000G009082F03LogY ^ 2))))) = N3.frac (2884216603079772654985795881193206192713094256323010701451375205887238110292582899679548422512299368828292378824980894588883330687459984180780637726537476203) (33421153528056483850005054815028571882243996621562964452043724303778259008401667744351994294025829445734919927120044299725281164015877299949594395351669800960) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (33421153528056483850005054815028571882243996621562964452043724303778259008401667744351994294025829445734919927120044299725281164015877299949594395351669800960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1198613222210 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (33421153528056483850005054815028571882243996621562964452043724303778259008401667744351994294025829445734919927120044299725281164015877299949594395351669800960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((2884216603079772654985795881193206192713094256323010701451375205887238110292582899679548422512299368828292378824980894588883330687459984180780637726537476203 : Int) * 1198613222210 + (1 : Int) * 33421153528056483850005054815028571882243996621562964452043724303778259008401667744351994294025829445734919927120044299725281164015877299949594395351669800960) * (33421153528056483850005054815028571882243996621562964452043724303778259008401667744351994294025829445734919927120044299725281164015877299949594395351669800960 : Int) = (2884216603107655839409904474182631976210123923953247944420160964391576313745061781381206392865477919464919957935770253388276150126801017148089470213965801579 : Int) * 33421153528056483850005054815028571882243996621562964452043724303778259008401667744351994294025829445734919927120044299725281164015877299949594395351669800960 * 1198613222210 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS000G009082F03LogY * q11EdgeS000G009082F03LogH0)) + ((2 : Rat) * ((q11EdgeS000G009082F03LogY * q11EdgeS000G009082F03LogP6) / ((1 : Rat) - (q11EdgeS000G009082F03LogY ^ 2))))) + ((q11EdgeS000G009082F03LogUp - q11EdgeS000G009082F03LogDown) / q11EdgeS000G009082F03LogDown)) = N3.frac (2884216603107655839409904474182631976210123923953247944420160964391576313745061781381206392865477919464919957935770253388276150126801017148089470213965801579) (33421153528056483850005054815028571882243996621562964452043724303778259008401667744351994294025829445734919927120044299725281164015877299949594395351669800960) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS000G009082F03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (33421153528056483850005054815028571882243996621562964452043724303778259008401667744351994294025829445734919927120044299725281164015877299949594395351669800960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (637457914887551953315831276226588666577224667006739892044901357722821407478364329230346570854679669298838041822815786356454489975278421401016128451379200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((2884216603107655839409904474182631976210123923953247944420160964391576313745061781381206392865477919464919957935770253388276150126801017148089470213965801579 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 33421153528056483850005054815028571882243996621562964452043724303778259008401667744351994294025829445734919927120044299725281164015877299949594395351669800960) * (637457914887551953315831276226588666577224667006739892044901357722821407478364329230346570854679669298838041822815786356454489975278421401016128451379200000000000000000000 : Int) = (2264272848096366117725620061797256749545284991652518743485680171166289984462397434949074245223197715591313391158328386068915925847017547883759595251999494614713159601355903 : Int) * 33421153528056483850005054815028571882243996621562964452043724303778259008401667744351994294025829445734919927120044299725281164015877299949594395351669800960 * 100000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS000G009082F03LogY * q11EdgeS000G009082F03LogH0)) + ((2 : Rat) * ((q11EdgeS000G009082F03LogY * q11EdgeS000G009082F03LogP6) / ((1 : Rat) - (q11EdgeS000G009082F03LogY ^ 2))))) + ((q11EdgeS000G009082F03LogUp - q11EdgeS000G009082F03LogDown) / q11EdgeS000G009082F03LogDown)) + ((q11EdgeS000G009082F03LogK : Rat) * L2.hi)) = N3.frac (2264272848096366117725620061797256749545284991652518743485680171166289984462397434949074245223197715591313391158328386068915925847017547883759595251999494614713159601355903) (637457914887551953315831276226588666577224667006739892044901357722821407478364329230346570854679669298838041822815786356454489975278421401016128451379200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (212485971629183984438610425408862888859074889002246630681633785907607135826121443076782190284893223099612680607605262118818163325092807133672042817126400000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (3905503825108 : Int) * 212485971629183984438610425408862888859074889002246630681633785907607135826121443076782190284893223099612680607605262118818163325092807133672042817126400000000000000000000 ≤ (754757616031944761210098664969558021784235012701907575243867378116755785997792582949584772331415051611175864064341647902607689223141353522748144688383253412667117628293419 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 48760623345842211682082735438649714301696183964076849612221198465829701603727667595730855586877504523743682393127038413044120283211722920727904770678361114961637638406144 rfl
  have hInt114 : (754757616031944761210098664969558021784235012701907575243867378116755785997792582949584772331415051611175864064341647902607689223141353522748144688383253412667117628293419 : Int) * 1099511627776 < ((3905503825108 : Int)+1) * 212485971629183984438610425408862888859074889002246630681633785907607135826121443076782190284893223099612680607605262118818163325092807133672042817126400000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 163725348283341772756527689970213174557378705038169781069412587441777434222393775481051334698015718575868998214478223705774043041881084212944138046448038885038362361593855 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS000G009082F03LogY * q11EdgeS000G009082F03LogH0)) - ((2 : Rat) * ((q11EdgeS000G009082F03LogY * q11EdgeS000G009082F03LogP6) / ((1 : Rat) - (q11EdgeS000G009082F03LogY ^ 2))))) + ((q11EdgeS000G009082F03LogK : Rat) * L2.lo))) = N3.frac (3905503825108) 1099511627776 := root129_rdn_cert (3905503825108 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (637457914887551953315831276226588666577224667006739892044901357722821407478364329230346570854679669298838041822815786356454489975278421401016128451379200000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((3905503825110 : Int)-1) * 637457914887551953315831276226588666577224667006739892044901357722821407478364329230346570854679669298838041822815786356454489975278421401016128451379200000000000000000000 < (2264272848096366117725620061797256749545284991652518743485680171166289984462397434949074245223197715591313391158328386068915925847017547883759595251999494614713159601355903 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 93581727006515816624267656240289461592017955106428578507256504673325996484144594943968886182556730149877461577966594016805999572840123921335115912279272614912164236361727 rfl
  have hInt118 : (2264272848096366117725620061797256749545284991652518743485680171166289984462397434949074245223197715591313391158328386068915925847017547883759595251999494614713159601355903 : Int) * 1099511627776 ≤ (3905503825110 : Int) * 637457914887551953315831276226588666577224667006739892044901357722821407478364329230346570854679669298838041822815786356454489975278421401016128451379200000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 543876187881036136691563619986299204985206711900311313537644853049495410994219734286377684672122939148960580244849192339648490402438297479681012539099927385087835763638272 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS000G009082F03LogY * q11EdgeS000G009082F03LogH0)) + ((2 : Rat) * ((q11EdgeS000G009082F03LogY * q11EdgeS000G009082F03LogP6) / ((1 : Rat) - (q11EdgeS000G009082F03LogY ^ 2))))) + ((q11EdgeS000G009082F03LogUp - q11EdgeS000G009082F03LogDown) / q11EdgeS000G009082F03LogDown)) + ((q11EdgeS000G009082F03LogK : Rat) * L2.hi))) = N3.frac (3905503825110) 1099511627776 := root129_rup_cert (3905503825110 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS000G009082F03LogPositive.lo = N3.frac (976375956277) (274877906944) := rfl
  have hBridge121 : q11EdgeS000G009082F03LogPositive.hi = N3.frac (1952751912555) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (3905503825108 : Int) * 274877906944 = (976375956277 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS000G009082F03LogY * q11EdgeS000G009082F03LogH0)) - ((2 : Rat) * ((q11EdgeS000G009082F03LogY * q11EdgeS000G009082F03LogP6) / ((1 : Rat) - (q11EdgeS000G009082F03LogY ^ 2))))) + ((q11EdgeS000G009082F03LogK : Rat) * L2.lo))) = q11EdgeS000G009082F03LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (3905503825110 : Int) * 549755813888 = (1952751912555 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS000G009082F03LogY * q11EdgeS000G009082F03LogH0)) + ((2 : Rat) * ((q11EdgeS000G009082F03LogY * q11EdgeS000G009082F03LogP6) / ((1 : Rat) - (q11EdgeS000G009082F03LogY ^ 2))))) + ((q11EdgeS000G009082F03LogUp - q11EdgeS000G009082F03LogDown) / q11EdgeS000G009082F03LogDown)) + ((q11EdgeS000G009082F03LogK : Rat) * L2.hi))) = q11EdgeS000G009082F03LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS000G009082F03LogValue : QI := ⟨((976375956277 : Rat) / 274877906944), ((1952751912555 : Rat) / 549755813888)⟩
theorem q11EdgeS000G009082F03LogValue_exact : logI q11EdgeS000G009082F03LogArgument = q11EdgeS000G009082F03LogValue := by
  refine q11LogI082_exact q11EdgeS000G009082F03LogArgument q11EdgeS000G009082F03LogK q11EdgeS000G009082F03LogPositive q11EdgeS000G009082F03LogValue q11EdgeS000G009082F03LogK_exact q11EdgeS000G009082F03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G009082F03LogArgument = N3.frac (54512406816591703941896599133554805786271321) (1562665922017164178753632733461558025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1562665922017164178753632733461558025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1562665922017164178753632733461558024999999 rfl
  have hInt7 : (0 : Int) * 1562665922017164178753632733461558025000000 < (54512406816591703941896599133554805786271321 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54512406816591703941896599133554805786271320 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G009082F03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G009082F03LogPositive.lo = N3.frac (976375956277) (274877906944) := rfl
  have hBridge10 : q11EdgeS000G009082F03LogPositive.hi = N3.frac (1952751912555) (549755813888) := rfl
  have hBridge11 : q11EdgeS000G009082F03LogValue.lo = N3.frac (976375956277) (274877906944) := rfl
  have hBridge12 : q11EdgeS000G009082F03LogValue.hi = N3.frac (1952751912555) (549755813888) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (976375956277 : Int) * 274877906944 = (976375956277 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS000G009082F03LogPositive.lo = q11EdgeS000G009082F03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1952751912555 : Int) * 549755813888 = (1952751912555 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS000G009082F03LogPositive.hi = q11EdgeS000G009082F03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G009082F03AtanMagnitude : Rat := ((107003221975760109281 : Rat) / 302285725000000000)
def q11EdgeS000G009082F03AtanReduced : Rat := ((302285725000000000 : Rat) / 107003221975760109281)
def q11EdgeS000G009082F03AtanRatio : Rat := ((302285725000000000 : Rat) / 107003221975760109281)
def q11EdgeS000G009082F03AtanDown : Rat := ((48533391 : Rat) / 17179869184)
def q11EdgeS000G009082F03AtanUp : Rat := ((3106137025 : Rat) / 1099511627776)
def q11EdgeS000G009082F03AtanIndex : Nat := 0
theorem q11EdgeS000G009082F03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G009082F03AtanArgument = q11EdgeS000G009082F03AtanMagnitude := by
  have hBridge1 : q11EdgeS000G009082F03AtanArgument = N3.frac (107003221975760109281) (302285725000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (302285725000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 302285724999999999 rfl
  have hInt5 : (0 : Int) * 302285725000000000 ≤ (107003221975760109281 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 107003221975760109281 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G009082F03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G009082F03AtanMagnitude = N3.frac (107003221975760109281) (302285725000000000) := rfl
  have hInt8 : (302285725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (302285725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (107003221975760109281 : Int) * 302285725000000000 = (107003221975760109281 : Int) * 302285725000000000 := rfl
  have hBridge11 : q11EdgeS000G009082F03AtanArgument = q11EdgeS000G009082F03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G009082F03AtanReduced_exact : q11AtanPArg082 q11EdgeS000G009082F03AtanMagnitude = q11EdgeS000G009082F03AtanReduced := by
  have hBridge1 : q11EdgeS000G009082F03AtanMagnitude = N3.frac (107003221975760109281) (302285725000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (302285725000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 302285724999999999 rfl
  have hInt5 : (1 : Int) * 302285725000000000 < (107003221975760109281 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 106700936250760109280 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G009082F03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (302285725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (107003221975760109281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (107003221975760109281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 302285725000000000 * (107003221975760109281 : Int) = (302285725000000000 : Int) * 1 * (107003221975760109281 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G009082F03AtanMagnitude) = N3.frac (302285725000000000) (107003221975760109281) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G009082F03AtanReduced = N3.frac (302285725000000000) (107003221975760109281) := rfl
  have hInt14 : (107003221975760109281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (107003221975760109281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (302285725000000000 : Int) * 107003221975760109281 = (302285725000000000 : Int) * 107003221975760109281 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G009082F03AtanMagnitude) = q11EdgeS000G009082F03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G009082F03AtanIndex_exact : atIdx q11EdgeS000G009082F03AtanReduced = q11EdgeS000G009082F03AtanIndex := by
  have hBridge1 : q11EdgeS000G009082F03AtanReduced = N3.frac (302285725000000000) (107003221975760109281) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (107003221975760109281 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 107003221975760109280 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (302285725000000000 : Int) * 8 < (1 : Int) * 107003221975760109281 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 104584936175760109280 rfl
  have hBridge13 : q11EdgeS000G009082F03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G009082F03AtanIndex]
theorem q11EdgeS000G009082F03AtanRatio_exact : (q11EdgeS000G009082F03AtanReduced - (q11EdgeS000G009082F03AtanIndex : Rat) / 4) / (1 + q11EdgeS000G009082F03AtanReduced * ((q11EdgeS000G009082F03AtanIndex : Rat) / 4)) = q11EdgeS000G009082F03AtanRatio := by
  have hBridge1 : q11EdgeS000G009082F03AtanReduced = N3.frac (302285725000000000) (107003221975760109281) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G009082F03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G009082F03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G009082F03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G009082F03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (107003221975760109281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (107003221975760109281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((302285725000000000 : Int) * 1 - (0 : Int) * 107003221975760109281) * (107003221975760109281 : Int) = (302285725000000000 : Int) * 107003221975760109281 * 1 := rfl
  have hBridge16 : (q11EdgeS000G009082F03AtanReduced - ((q11EdgeS000G009082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (302285725000000000) (107003221975760109281) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (107003221975760109281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (302285725000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 107003221975760109281 * 1 := rfl
  have hBridge22 : (q11EdgeS000G009082F03AtanReduced * ((q11EdgeS000G009082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G009082F03AtanReduced * ((q11EdgeS000G009082F03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (107003221975760109281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (107003221975760109281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (302285725000000000 : Int) * 1 * (107003221975760109281 : Int) = (302285725000000000 : Int) * 107003221975760109281 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G009082F03AtanReduced - ((q11EdgeS000G009082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G009082F03AtanReduced * ((q11EdgeS000G009082F03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (302285725000000000) (107003221975760109281) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G009082F03AtanRatio = N3.frac (302285725000000000) (107003221975760109281) := rfl
  have hInt35 : (107003221975760109281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (107003221975760109281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (302285725000000000 : Int) * 107003221975760109281 = (302285725000000000 : Int) * 107003221975760109281 := rfl
  have hBridge38 : ((q11EdgeS000G009082F03AtanReduced - ((q11EdgeS000G009082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G009082F03AtanReduced * ((q11EdgeS000G009082F03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G009082F03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G009082F03AtanDown_exact : rdn q11EdgeS000G009082F03AtanRatio = q11EdgeS000G009082F03AtanDown := by
  have hBridge1 : q11EdgeS000G009082F03AtanRatio = N3.frac (302285725000000000) (107003221975760109281) := rfl
  have hInt2 : 0 < (107003221975760109281 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (3106137024 : Int) * 107003221975760109281 ≤ (302285725000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 81999391619999880256 rfl
  have hInt4 : (302285725000000000 : Int) * 1099511627776 < ((3106137024 : Int)+1) * 107003221975760109281 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25003830355760229024 rfl
  have hBridge5 : (rdn q11EdgeS000G009082F03AtanRatio) = N3.frac (3106137024) 1099511627776 := root129_rdn_cert (3106137024 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G009082F03AtanDown = N3.frac (48533391) (17179869184) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3106137024 : Int) * 17179869184 = (48533391 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G009082F03AtanRatio) = q11EdgeS000G009082F03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G009082F03AtanUp_exact : rup q11EdgeS000G009082F03AtanRatio = q11EdgeS000G009082F03AtanUp := by
  have hBridge1 : q11EdgeS000G009082F03AtanRatio = N3.frac (302285725000000000) (107003221975760109281) := rfl
  have hInt2 : 0 < (107003221975760109281 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((3106137025 : Int)-1) * 107003221975760109281 < (302285725000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 81999391619999880255 rfl
  have hInt4 : (302285725000000000 : Int) * 1099511627776 ≤ (3106137025 : Int) * 107003221975760109281 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25003830355760229025 rfl
  have hBridge5 : (rup q11EdgeS000G009082F03AtanRatio) = N3.frac (3106137025) 1099511627776 := root129_rup_cert (3106137025 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G009082F03AtanUp = N3.frac (3106137025) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3106137025 : Int) * 1099511627776 = (3106137025 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G009082F03AtanRatio) = q11EdgeS000G009082F03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G009082F03AtanH0 : Rat := ((862299431822572025789195987967477628632686757802791330376037041371949300081148177901409563524039808733117 : Rat) / (385 * 2 ^ 340))
def q11EdgeS000G009082F03AtanH1 : Rat := ((2921577898950828432114897149098397630224273585945761889095687849581108621831794732009 : Rat) / (1155 * 2 ^ 272))
def q11EdgeS000G009082F03AtanH2 : Rat := ((1979736385030415101496943245660277038370552122169272030513596157 : Rat) / (385 * 2 ^ 204))
def q11EdgeS000G009082F03AtanH3 : Rat := ((958229197312393298232720402681973465388615 : Rat) / (77 * 2 ^ 136))
def q11EdgeS000G009082F03AtanH4 : Rat := ((3246605757562503454487 : Rat) / (99 * 2 ^ 68))
def q11EdgeS000G009082F03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G009082F03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G009082F03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G009082F03AtanP1 : Rat := ((2355490041958881 : Rat) / (1 * 2 ^ 68))
def q11EdgeS000G009082F03AtanP2 : Rat := ((5548333337767450973927694772161 : Rat) / (1 * 2 ^ 136))
def q11EdgeS000G009082F03AtanP3 : Rat := ((13069043926579711362294226847243761439425511841 : Rat) / (1 * 2 ^ 204))
def q11EdgeS000G009082F03AtanP4 : Rat := ((30784002826981703215901274461265558903458563115600849700609921 : Rat) / (1 * 2 ^ 272))
def q11EdgeS000G009082F03AtanP5 : Rat := ((72511412110589443429012167394085294210088306261874983659774958903067302658401 : Rat) / (1 * 2 ^ 340))
def q11EdgeS000G009082F03AtanP6 : Rat := ((170799909154870039992785166869247448899425868127868147194330594204027988132528458724831209281 : Rat) / (1 * 2 ^ 408))
theorem q11EdgeS000G009082F03AtanH6_exact : hsum (-q11EdgeS000G009082F03AtanDown ^ 2) 6 0 = q11EdgeS000G009082F03AtanH6 := by
  have hBridge1 : q11EdgeS000G009082F03AtanDown = N3.frac (48533391) (17179869184) := rfl
  have hInt2 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (48533391 : Int) * (48533391 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (2355490041958881 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge6 : (q11EdgeS000G009082F03AtanDown * q11EdgeS000G009082F03AtanDown) = N3.frac (2355490041958881) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082F03AtanDown ^ 2) = (q11EdgeS000G009082F03AtanDown * q11EdgeS000G009082F03AtanDown) := pow_two q11EdgeS000G009082F03AtanDown
  have hBridge8 : (q11EdgeS000G009082F03AtanDown ^ 2) = N3.frac (2355490041958881) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G009082F03AtanDown ^ 2)) = N3.frac (-2355490041958881) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2355490041958881) (((1 * 2 ^ 68 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G009082F03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G009082F03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G009082F03AtanH5_exact : hsum (-q11EdgeS000G009082F03AtanDown ^ 2) 5 1 = q11EdgeS000G009082F03AtanH5 := by
  have hBridge1 : q11EdgeS000G009082F03AtanDown = N3.frac (48533391) (17179869184) := rfl
  have hInt2 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (48533391 : Int) * (48533391 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (2355490041958881 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge6 : (q11EdgeS000G009082F03AtanDown * q11EdgeS000G009082F03AtanDown) = N3.frac (2355490041958881) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082F03AtanDown ^ 2) = (q11EdgeS000G009082F03AtanDown * q11EdgeS000G009082F03AtanDown) := pow_two q11EdgeS000G009082F03AtanDown
  have hBridge8 : (q11EdgeS000G009082F03AtanDown ^ 2) = N3.frac (2355490041958881) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G009082F03AtanDown ^ 2)) = N3.frac (-2355490041958881) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2355490041958881) (((1 * 2 ^ 68 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G009082F03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G009082F03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-2355490041958881 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 68 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G009082F03AtanDown ^ 2)) * q11EdgeS000G009082F03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G009082F03AtanDown ^ 2)) * q11EdgeS000G009082F03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G009082F03AtanDown ^ 2)) * q11EdgeS000G009082F03AtanH6)) = q11EdgeS000G009082F03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G009082F03AtanDown ^ 2) 5 0 q11EdgeS000G009082F03AtanH6 q11EdgeS000G009082F03AtanH5 q11EdgeS000G009082F03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_4bb66c8b81c05c81 : q11EdgeS000G009082F03AtanH4 = N3.frac (3246605757562503454487) (((99 * 2 ^ 68 : Nat) : Int)) := by simp only [q11EdgeS000G009082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G009082F03AtanH4_exact : hsum (-q11EdgeS000G009082F03AtanDown ^ 2) 4 2 = q11EdgeS000G009082F03AtanH4 := by
  have hBridge1 : q11EdgeS000G009082F03AtanDown = N3.frac (48533391) (17179869184) := rfl
  have hInt2 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (48533391 : Int) * (48533391 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (2355490041958881 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge6 : (q11EdgeS000G009082F03AtanDown * q11EdgeS000G009082F03AtanDown) = N3.frac (2355490041958881) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082F03AtanDown ^ 2) = (q11EdgeS000G009082F03AtanDown * q11EdgeS000G009082F03AtanDown) := pow_two q11EdgeS000G009082F03AtanDown
  have hBridge8 : (q11EdgeS000G009082F03AtanDown ^ 2) = N3.frac (2355490041958881) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G009082F03AtanDown ^ 2)) = N3.frac (-2355490041958881) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2355490041958881) (((1 * 2 ^ 68 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G009082F03AtanH4 = N3.frac (3246605757562503454487) (((99 * 2 ^ 68 : Nat) : Int)) := root158SharedFracBridge_4bb66c8b81c05c81
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G009082F03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2355490041958881 : Int) * (1 : Int) * (((11 * 2 ^ 68 : Nat) : Int) : Int) = (-2355490041958881 : Int) * ((1 * 2 ^ 68 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G009082F03AtanDown ^ 2)) * q11EdgeS000G009082F03AtanH5) = N3.frac (-2355490041958881) (((11 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 68 : Nat) : Int) + (-2355490041958881 : Int) * 9) * (((99 * 2 ^ 68 : Nat) : Int) : Int) = (3246605757562503454487 : Int) * 9 * ((11 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G009082F03AtanDown ^ 2)) * q11EdgeS000G009082F03AtanH5)) = N3.frac (3246605757562503454487) (((99 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3246605757562503454487 : Int) * ((99 * 2 ^ 68 : Nat) : Int) = (3246605757562503454487 : Int) * ((99 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G009082F03AtanDown ^ 2)) * q11EdgeS000G009082F03AtanH5)) = q11EdgeS000G009082F03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G009082F03AtanDown ^ 2) 4 1 q11EdgeS000G009082F03AtanH5 q11EdgeS000G009082F03AtanH4 q11EdgeS000G009082F03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_0d1ea4d8beb471ad : q11EdgeS000G009082F03AtanH3 = N3.frac (958229197312393298232720402681973465388615) (((77 * 2 ^ 136 : Nat) : Int)) := by simp only [q11EdgeS000G009082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G009082F03AtanH3_exact : hsum (-q11EdgeS000G009082F03AtanDown ^ 2) 3 3 = q11EdgeS000G009082F03AtanH3 := by
  have hBridge1 : q11EdgeS000G009082F03AtanDown = N3.frac (48533391) (17179869184) := rfl
  have hInt2 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (48533391 : Int) * (48533391 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (2355490041958881 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge6 : (q11EdgeS000G009082F03AtanDown * q11EdgeS000G009082F03AtanDown) = N3.frac (2355490041958881) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082F03AtanDown ^ 2) = (q11EdgeS000G009082F03AtanDown * q11EdgeS000G009082F03AtanDown) := pow_two q11EdgeS000G009082F03AtanDown
  have hBridge8 : (q11EdgeS000G009082F03AtanDown ^ 2) = N3.frac (2355490041958881) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G009082F03AtanDown ^ 2)) = N3.frac (-2355490041958881) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2355490041958881) (((1 * 2 ^ 68 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G009082F03AtanH3 = N3.frac (958229197312393298232720402681973465388615) (((77 * 2 ^ 136 : Nat) : Int)) := root158SharedFracBridge_0d1ea4d8beb471ad
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G009082F03AtanH4 = N3.frac (3246605757562503454487) (((99 * 2 ^ 68 : Nat) : Int)) := root158SharedFracBridge_4bb66c8b81c05c81
  have hInt20 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2355490041958881 : Int) * (3246605757562503454487 : Int) * (((11 * 2 ^ 136 : Nat) : Int) : Int) = (-849705281344982877498835126545438783 : Int) * ((1 * 2 ^ 68 : Nat) : Int) * ((99 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G009082F03AtanDown ^ 2)) * q11EdgeS000G009082F03AtanH4) = N3.frac (-849705281344982877498835126545438783) (((11 * 2 ^ 136 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 136 : Nat) : Int) + (-849705281344982877498835126545438783 : Int) * 7) * (((77 * 2 ^ 136 : Nat) : Int) : Int) = (958229197312393298232720402681973465388615 : Int) * 7 * ((11 * 2 ^ 136 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G009082F03AtanDown ^ 2)) * q11EdgeS000G009082F03AtanH4)) = N3.frac (958229197312393298232720402681973465388615) (((77 * 2 ^ 136 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (958229197312393298232720402681973465388615 : Int) * ((77 * 2 ^ 136 : Nat) : Int) = (958229197312393298232720402681973465388615 : Int) * ((77 * 2 ^ 136 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G009082F03AtanDown ^ 2)) * q11EdgeS000G009082F03AtanH4)) = q11EdgeS000G009082F03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G009082F03AtanDown ^ 2) 3 2 q11EdgeS000G009082F03AtanH4 q11EdgeS000G009082F03AtanH3 q11EdgeS000G009082F03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_d5ed60c512a5f977 : q11EdgeS000G009082F03AtanH2 = N3.frac (1979736385030415101496943245660277038370552122169272030513596157) (((385 * 2 ^ 204 : Nat) : Int)) := by simp only [q11EdgeS000G009082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G009082F03AtanH2_exact : hsum (-q11EdgeS000G009082F03AtanDown ^ 2) 2 4 = q11EdgeS000G009082F03AtanH2 := by
  have hBridge1 : q11EdgeS000G009082F03AtanDown = N3.frac (48533391) (17179869184) := rfl
  have hInt2 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (48533391 : Int) * (48533391 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (2355490041958881 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge6 : (q11EdgeS000G009082F03AtanDown * q11EdgeS000G009082F03AtanDown) = N3.frac (2355490041958881) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082F03AtanDown ^ 2) = (q11EdgeS000G009082F03AtanDown * q11EdgeS000G009082F03AtanDown) := pow_two q11EdgeS000G009082F03AtanDown
  have hBridge8 : (q11EdgeS000G009082F03AtanDown ^ 2) = N3.frac (2355490041958881) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G009082F03AtanDown ^ 2)) = N3.frac (-2355490041958881) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2355490041958881) (((1 * 2 ^ 68 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G009082F03AtanH2 = N3.frac (1979736385030415101496943245660277038370552122169272030513596157) (((385 * 2 ^ 204 : Nat) : Int)) := root158SharedFracBridge_d5ed60c512a5f977
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G009082F03AtanH3 = N3.frac (958229197312393298232720402681973465388615) (((77 * 2 ^ 136 : Nat) : Int)) := root158SharedFracBridge_0d1ea4d8beb471ad
  have hInt20 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-2355490041958881 : Int) * (958229197312393298232720402681973465388615 : Int) * (((77 * 2 ^ 204 : Nat) : Int) : Int) = (-2257099332183594150810420807057587360393234225748515539815 : Int) * ((1 * 2 ^ 68 : Nat) : Int) * ((77 * 2 ^ 136 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G009082F03AtanDown ^ 2)) * q11EdgeS000G009082F03AtanH3) = N3.frac (-2257099332183594150810420807057587360393234225748515539815) (((77 * 2 ^ 204 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 204 : Nat) : Int) + (-2257099332183594150810420807057587360393234225748515539815 : Int) * 5) * (((385 * 2 ^ 204 : Nat) : Int) : Int) = (1979736385030415101496943245660277038370552122169272030513596157 : Int) * 5 * ((77 * 2 ^ 204 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G009082F03AtanDown ^ 2)) * q11EdgeS000G009082F03AtanH3)) = N3.frac (1979736385030415101496943245660277038370552122169272030513596157) (((385 * 2 ^ 204 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (1979736385030415101496943245660277038370552122169272030513596157 : Int) * ((385 * 2 ^ 204 : Nat) : Int) = (1979736385030415101496943245660277038370552122169272030513596157 : Int) * ((385 * 2 ^ 204 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G009082F03AtanDown ^ 2)) * q11EdgeS000G009082F03AtanH3)) = q11EdgeS000G009082F03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G009082F03AtanDown ^ 2) 2 3 q11EdgeS000G009082F03AtanH3 q11EdgeS000G009082F03AtanH2 q11EdgeS000G009082F03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_0acdaf7f7a8b0fc8 : q11EdgeS000G009082F03AtanH1 = N3.frac (2921577898950828432114897149098397630224273585945761889095687849581108621831794732009) (((1155 * 2 ^ 272 : Nat) : Int)) := by simp only [q11EdgeS000G009082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G009082F03AtanH1_exact : hsum (-q11EdgeS000G009082F03AtanDown ^ 2) 1 5 = q11EdgeS000G009082F03AtanH1 := by
  have hBridge1 : q11EdgeS000G009082F03AtanDown = N3.frac (48533391) (17179869184) := rfl
  have hInt2 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (48533391 : Int) * (48533391 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (2355490041958881 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge6 : (q11EdgeS000G009082F03AtanDown * q11EdgeS000G009082F03AtanDown) = N3.frac (2355490041958881) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082F03AtanDown ^ 2) = (q11EdgeS000G009082F03AtanDown * q11EdgeS000G009082F03AtanDown) := pow_two q11EdgeS000G009082F03AtanDown
  have hBridge8 : (q11EdgeS000G009082F03AtanDown ^ 2) = N3.frac (2355490041958881) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G009082F03AtanDown ^ 2)) = N3.frac (-2355490041958881) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2355490041958881) (((1 * 2 ^ 68 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G009082F03AtanH1 = N3.frac (2921577898950828432114897149098397630224273585945761889095687849581108621831794732009) (((1155 * 2 ^ 272 : Nat) : Int)) := root158SharedFracBridge_0acdaf7f7a8b0fc8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G009082F03AtanH2 = N3.frac (1979736385030415101496943245660277038370552122169272030513596157) (((385 * 2 ^ 204 : Nat) : Int)) := root158SharedFracBridge_d5ed60c512a5f977
  have hInt20 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-2355490041958881 : Int) * (1979736385030415101496943245660277038370552122169272030513596157 : Int) * (((385 * 2 ^ 272 : Nat) : Int) : Int) = (-4663249340642815858286403470033489469524782498270928973552417596800280033620317 : Int) * ((1 * 2 ^ 68 : Nat) : Int) * ((385 * 2 ^ 204 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G009082F03AtanDown ^ 2)) * q11EdgeS000G009082F03AtanH2) = N3.frac (-4663249340642815858286403470033489469524782498270928973552417596800280033620317) (((385 * 2 ^ 272 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 272 : Nat) : Int) + (-4663249340642815858286403470033489469524782498270928973552417596800280033620317 : Int) * 3) * (((1155 * 2 ^ 272 : Nat) : Int) : Int) = (2921577898950828432114897149098397630224273585945761889095687849581108621831794732009 : Int) * 3 * ((385 * 2 ^ 272 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G009082F03AtanDown ^ 2)) * q11EdgeS000G009082F03AtanH2)) = N3.frac (2921577898950828432114897149098397630224273585945761889095687849581108621831794732009) (((1155 * 2 ^ 272 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (2921577898950828432114897149098397630224273585945761889095687849581108621831794732009 : Int) * ((1155 * 2 ^ 272 : Nat) : Int) = (2921577898950828432114897149098397630224273585945761889095687849581108621831794732009 : Int) * ((1155 * 2 ^ 272 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G009082F03AtanDown ^ 2)) * q11EdgeS000G009082F03AtanH2)) = q11EdgeS000G009082F03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G009082F03AtanDown ^ 2) 1 4 q11EdgeS000G009082F03AtanH2 q11EdgeS000G009082F03AtanH1 q11EdgeS000G009082F03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_8f6cb71bdffb661c : q11EdgeS000G009082F03AtanH0 = N3.frac (862299431822572025789195987967477628632686757802791330376037041371949300081148177901409563524039808733117) (((385 * 2 ^ 340 : Nat) : Int)) := by simp only [q11EdgeS000G009082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G009082F03AtanH0_exact : hsum (-q11EdgeS000G009082F03AtanDown ^ 2) 0 6 = q11EdgeS000G009082F03AtanH0 := by
  have hBridge1 : q11EdgeS000G009082F03AtanDown = N3.frac (48533391) (17179869184) := rfl
  have hInt2 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (48533391 : Int) * (48533391 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (2355490041958881 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge6 : (q11EdgeS000G009082F03AtanDown * q11EdgeS000G009082F03AtanDown) = N3.frac (2355490041958881) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082F03AtanDown ^ 2) = (q11EdgeS000G009082F03AtanDown * q11EdgeS000G009082F03AtanDown) := pow_two q11EdgeS000G009082F03AtanDown
  have hBridge8 : (q11EdgeS000G009082F03AtanDown ^ 2) = N3.frac (2355490041958881) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G009082F03AtanDown ^ 2)) = N3.frac (-2355490041958881) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2355490041958881) (((1 * 2 ^ 68 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G009082F03AtanH0 = N3.frac (862299431822572025789195987967477628632686757802791330376037041371949300081148177901409563524039808733117) (((385 * 2 ^ 340 : Nat) : Int)) := root158SharedFracBridge_8f6cb71bdffb661c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G009082F03AtanH1 = N3.frac (2921577898950828432114897149098397630224273585945761889095687849581108621831794732009) (((1155 * 2 ^ 272 : Nat) : Int)) := root158SharedFracBridge_0acdaf7f7a8b0fc8
  have hInt20 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-2355490041958881 : Int) * (2921577898950828432114897149098397630224273585945761889095687849581108621831794732009 : Int) * (((385 * 2 ^ 340 : Nat) : Int) : Int) = (-2293915882595275419290051373418444146758632548740560458762499110570323213786070228271385528930840643 : Int) * ((1 * 2 ^ 68 : Nat) : Int) * ((1155 * 2 ^ 272 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G009082F03AtanDown ^ 2)) * q11EdgeS000G009082F03AtanH1) = N3.frac (-2293915882595275419290051373418444146758632548740560458762499110570323213786070228271385528930840643) (((385 * 2 ^ 340 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 340 : Nat) : Int) + (-2293915882595275419290051373418444146758632548740560458762499110570323213786070228271385528930840643 : Int) * 1) * (((385 * 2 ^ 340 : Nat) : Int) : Int) = (862299431822572025789195987967477628632686757802791330376037041371949300081148177901409563524039808733117 : Int) * 1 * ((385 * 2 ^ 340 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G009082F03AtanDown ^ 2)) * q11EdgeS000G009082F03AtanH1)) = N3.frac (862299431822572025789195987967477628632686757802791330376037041371949300081148177901409563524039808733117) (((385 * 2 ^ 340 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (862299431822572025789195987967477628632686757802791330376037041371949300081148177901409563524039808733117 : Int) * ((385 * 2 ^ 340 : Nat) : Int) = (862299431822572025789195987967477628632686757802791330376037041371949300081148177901409563524039808733117 : Int) * ((385 * 2 ^ 340 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G009082F03AtanDown ^ 2)) * q11EdgeS000G009082F03AtanH1)) = q11EdgeS000G009082F03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G009082F03AtanDown ^ 2) 0 5 q11EdgeS000G009082F03AtanH1 q11EdgeS000G009082F03AtanH0 q11EdgeS000G009082F03AtanH1_exact hBridge33
theorem q11EdgeS000G009082F03AtanP0_exact : (q11EdgeS000G009082F03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G009082F03AtanP0 := by
  have hBridge1 : q11EdgeS000G009082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G009082F03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_82f06965e30a3b46 : q11EdgeS000G009082F03AtanP1 = N3.frac (2355490041958881) (((1 * 2 ^ 68 : Nat) : Int)) := by simp only [q11EdgeS000G009082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G009082F03AtanP1_exact : (q11EdgeS000G009082F03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G009082F03AtanP1 := by
  have hBridge1 : q11EdgeS000G009082F03AtanP1 = N3.frac (2355490041958881) (((1 * 2 ^ 68 : Nat) : Int)) := root158SharedFracBridge_82f06965e30a3b46
  have hBridge2 : q11EdgeS000G009082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G009082F03AtanDown = N3.frac (48533391) (17179869184) := rfl
  have hInt4 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (48533391 : Int) * (48533391 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (2355490041958881 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge8 : (q11EdgeS000G009082F03AtanDown * q11EdgeS000G009082F03AtanDown) = N3.frac (2355490041958881) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G009082F03AtanDown ^ 2) = (q11EdgeS000G009082F03AtanDown * q11EdgeS000G009082F03AtanDown) := pow_two q11EdgeS000G009082F03AtanDown
  have hBridge10 : (q11EdgeS000G009082F03AtanDown ^ 2) = N3.frac (2355490041958881) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2355490041958881 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (2355490041958881 : Int) * 1 * ((1 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G009082F03AtanP0 * (q11EdgeS000G009082F03AtanDown ^ 2)) = N3.frac (2355490041958881) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2355490041958881 : Int) * ((1 * 2 ^ 68 : Nat) : Int) = (2355490041958881 : Int) * ((1 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G009082F03AtanP0 * (q11EdgeS000G009082F03AtanDown ^ 2)) = q11EdgeS000G009082F03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G009082F03AtanDown ^ 2) 0 q11EdgeS000G009082F03AtanP0 q11EdgeS000G009082F03AtanP1 q11EdgeS000G009082F03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_0e9896175c72a672 : q11EdgeS000G009082F03AtanP2 = N3.frac (5548333337767450973927694772161) (((1 * 2 ^ 136 : Nat) : Int)) := by simp only [q11EdgeS000G009082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G009082F03AtanP2_exact : (q11EdgeS000G009082F03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G009082F03AtanP2 := by
  have hBridge1 : q11EdgeS000G009082F03AtanP2 = N3.frac (5548333337767450973927694772161) (((1 * 2 ^ 136 : Nat) : Int)) := root158SharedFracBridge_0e9896175c72a672
  have hBridge2 : q11EdgeS000G009082F03AtanP1 = N3.frac (2355490041958881) (((1 * 2 ^ 68 : Nat) : Int)) := root158SharedFracBridge_82f06965e30a3b46
  have hBridge3 : q11EdgeS000G009082F03AtanDown = N3.frac (48533391) (17179869184) := rfl
  have hInt4 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (48533391 : Int) * (48533391 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (2355490041958881 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge8 : (q11EdgeS000G009082F03AtanDown * q11EdgeS000G009082F03AtanDown) = N3.frac (2355490041958881) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G009082F03AtanDown ^ 2) = (q11EdgeS000G009082F03AtanDown * q11EdgeS000G009082F03AtanDown) := pow_two q11EdgeS000G009082F03AtanDown
  have hBridge10 : (q11EdgeS000G009082F03AtanDown ^ 2) = N3.frac (2355490041958881) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2355490041958881 : Int) * (2355490041958881 : Int) * (((1 * 2 ^ 136 : Nat) : Int) : Int) = (5548333337767450973927694772161 : Int) * ((1 * 2 ^ 68 : Nat) : Int) * ((1 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G009082F03AtanP1 * (q11EdgeS000G009082F03AtanDown ^ 2)) = N3.frac (5548333337767450973927694772161) (((1 * 2 ^ 136 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5548333337767450973927694772161 : Int) * ((1 * 2 ^ 136 : Nat) : Int) = (5548333337767450973927694772161 : Int) * ((1 * 2 ^ 136 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G009082F03AtanP1 * (q11EdgeS000G009082F03AtanDown ^ 2)) = q11EdgeS000G009082F03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G009082F03AtanDown ^ 2) 1 q11EdgeS000G009082F03AtanP1 q11EdgeS000G009082F03AtanP2 q11EdgeS000G009082F03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_5bedc369f7729034 : q11EdgeS000G009082F03AtanP3 = N3.frac (13069043926579711362294226847243761439425511841) (((1 * 2 ^ 204 : Nat) : Int)) := by simp only [q11EdgeS000G009082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G009082F03AtanP3_exact : (q11EdgeS000G009082F03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G009082F03AtanP3 := by
  have hBridge1 : q11EdgeS000G009082F03AtanP3 = N3.frac (13069043926579711362294226847243761439425511841) (((1 * 2 ^ 204 : Nat) : Int)) := root158SharedFracBridge_5bedc369f7729034
  have hBridge2 : q11EdgeS000G009082F03AtanP2 = N3.frac (5548333337767450973927694772161) (((1 * 2 ^ 136 : Nat) : Int)) := root158SharedFracBridge_0e9896175c72a672
  have hBridge3 : q11EdgeS000G009082F03AtanDown = N3.frac (48533391) (17179869184) := rfl
  have hInt4 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (48533391 : Int) * (48533391 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (2355490041958881 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge8 : (q11EdgeS000G009082F03AtanDown * q11EdgeS000G009082F03AtanDown) = N3.frac (2355490041958881) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G009082F03AtanDown ^ 2) = (q11EdgeS000G009082F03AtanDown * q11EdgeS000G009082F03AtanDown) := pow_two q11EdgeS000G009082F03AtanDown
  have hBridge10 : (q11EdgeS000G009082F03AtanDown ^ 2) = N3.frac (2355490041958881) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5548333337767450973927694772161 : Int) * (2355490041958881 : Int) * (((1 * 2 ^ 204 : Nat) : Int) : Int) = (13069043926579711362294226847243761439425511841 : Int) * ((1 * 2 ^ 136 : Nat) : Int) * ((1 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G009082F03AtanP2 * (q11EdgeS000G009082F03AtanDown ^ 2)) = N3.frac (13069043926579711362294226847243761439425511841) (((1 * 2 ^ 204 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13069043926579711362294226847243761439425511841 : Int) * ((1 * 2 ^ 204 : Nat) : Int) = (13069043926579711362294226847243761439425511841 : Int) * ((1 * 2 ^ 204 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G009082F03AtanP2 * (q11EdgeS000G009082F03AtanDown ^ 2)) = q11EdgeS000G009082F03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G009082F03AtanDown ^ 2) 2 q11EdgeS000G009082F03AtanP2 q11EdgeS000G009082F03AtanP3 q11EdgeS000G009082F03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_29ba8f4b5bc3195a : q11EdgeS000G009082F03AtanP4 = N3.frac (30784002826981703215901274461265558903458563115600849700609921) (((1 * 2 ^ 272 : Nat) : Int)) := by simp only [q11EdgeS000G009082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G009082F03AtanP4_exact : (q11EdgeS000G009082F03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G009082F03AtanP4 := by
  have hBridge1 : q11EdgeS000G009082F03AtanP4 = N3.frac (30784002826981703215901274461265558903458563115600849700609921) (((1 * 2 ^ 272 : Nat) : Int)) := root158SharedFracBridge_29ba8f4b5bc3195a
  have hBridge2 : q11EdgeS000G009082F03AtanP3 = N3.frac (13069043926579711362294226847243761439425511841) (((1 * 2 ^ 204 : Nat) : Int)) := root158SharedFracBridge_5bedc369f7729034
  have hBridge3 : q11EdgeS000G009082F03AtanDown = N3.frac (48533391) (17179869184) := rfl
  have hInt4 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (48533391 : Int) * (48533391 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (2355490041958881 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge8 : (q11EdgeS000G009082F03AtanDown * q11EdgeS000G009082F03AtanDown) = N3.frac (2355490041958881) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G009082F03AtanDown ^ 2) = (q11EdgeS000G009082F03AtanDown * q11EdgeS000G009082F03AtanDown) := pow_two q11EdgeS000G009082F03AtanDown
  have hBridge10 : (q11EdgeS000G009082F03AtanDown ^ 2) = N3.frac (2355490041958881) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (13069043926579711362294226847243761439425511841 : Int) * (2355490041958881 : Int) * (((1 * 2 ^ 272 : Nat) : Int) : Int) = (30784002826981703215901274461265558903458563115600849700609921 : Int) * ((1 * 2 ^ 204 : Nat) : Int) * ((1 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G009082F03AtanP3 * (q11EdgeS000G009082F03AtanDown ^ 2)) = N3.frac (30784002826981703215901274461265558903458563115600849700609921) (((1 * 2 ^ 272 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (30784002826981703215901274461265558903458563115600849700609921 : Int) * ((1 * 2 ^ 272 : Nat) : Int) = (30784002826981703215901274461265558903458563115600849700609921 : Int) * ((1 * 2 ^ 272 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G009082F03AtanP3 * (q11EdgeS000G009082F03AtanDown ^ 2)) = q11EdgeS000G009082F03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G009082F03AtanDown ^ 2) 3 q11EdgeS000G009082F03AtanP3 q11EdgeS000G009082F03AtanP4 q11EdgeS000G009082F03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_b34ab8a07e979563 : q11EdgeS000G009082F03AtanP5 = N3.frac (72511412110589443429012167394085294210088306261874983659774958903067302658401) (((1 * 2 ^ 340 : Nat) : Int)) := by simp only [q11EdgeS000G009082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G009082F03AtanP5_exact : (q11EdgeS000G009082F03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G009082F03AtanP5 := by
  have hBridge1 : q11EdgeS000G009082F03AtanP5 = N3.frac (72511412110589443429012167394085294210088306261874983659774958903067302658401) (((1 * 2 ^ 340 : Nat) : Int)) := root158SharedFracBridge_b34ab8a07e979563
  have hBridge2 : q11EdgeS000G009082F03AtanP4 = N3.frac (30784002826981703215901274461265558903458563115600849700609921) (((1 * 2 ^ 272 : Nat) : Int)) := root158SharedFracBridge_29ba8f4b5bc3195a
  have hBridge3 : q11EdgeS000G009082F03AtanDown = N3.frac (48533391) (17179869184) := rfl
  have hInt4 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (48533391 : Int) * (48533391 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (2355490041958881 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge8 : (q11EdgeS000G009082F03AtanDown * q11EdgeS000G009082F03AtanDown) = N3.frac (2355490041958881) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G009082F03AtanDown ^ 2) = (q11EdgeS000G009082F03AtanDown * q11EdgeS000G009082F03AtanDown) := pow_two q11EdgeS000G009082F03AtanDown
  have hBridge10 : (q11EdgeS000G009082F03AtanDown ^ 2) = N3.frac (2355490041958881) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (30784002826981703215901274461265558903458563115600849700609921 : Int) * (2355490041958881 : Int) * (((1 * 2 ^ 340 : Nat) : Int) : Int) = (72511412110589443429012167394085294210088306261874983659774958903067302658401 : Int) * ((1 * 2 ^ 272 : Nat) : Int) * ((1 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G009082F03AtanP4 * (q11EdgeS000G009082F03AtanDown ^ 2)) = N3.frac (72511412110589443429012167394085294210088306261874983659774958903067302658401) (((1 * 2 ^ 340 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (72511412110589443429012167394085294210088306261874983659774958903067302658401 : Int) * ((1 * 2 ^ 340 : Nat) : Int) = (72511412110589443429012167394085294210088306261874983659774958903067302658401 : Int) * ((1 * 2 ^ 340 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G009082F03AtanP4 * (q11EdgeS000G009082F03AtanDown ^ 2)) = q11EdgeS000G009082F03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G009082F03AtanDown ^ 2) 4 q11EdgeS000G009082F03AtanP4 q11EdgeS000G009082F03AtanP5 q11EdgeS000G009082F03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_9b4281a2b51a6d49 : q11EdgeS000G009082F03AtanP6 = N3.frac (170799909154870039992785166869247448899425868127868147194330594204027988132528458724831209281) (((1 * 2 ^ 408 : Nat) : Int)) := by simp only [q11EdgeS000G009082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G009082F03AtanP6_exact : (q11EdgeS000G009082F03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G009082F03AtanP6 := by
  have hBridge1 : q11EdgeS000G009082F03AtanP6 = N3.frac (170799909154870039992785166869247448899425868127868147194330594204027988132528458724831209281) (((1 * 2 ^ 408 : Nat) : Int)) := root158SharedFracBridge_9b4281a2b51a6d49
  have hBridge2 : q11EdgeS000G009082F03AtanP5 = N3.frac (72511412110589443429012167394085294210088306261874983659774958903067302658401) (((1 * 2 ^ 340 : Nat) : Int)) := root158SharedFracBridge_b34ab8a07e979563
  have hBridge3 : q11EdgeS000G009082F03AtanDown = N3.frac (48533391) (17179869184) := rfl
  have hInt4 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (48533391 : Int) * (48533391 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (2355490041958881 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge8 : (q11EdgeS000G009082F03AtanDown * q11EdgeS000G009082F03AtanDown) = N3.frac (2355490041958881) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G009082F03AtanDown ^ 2) = (q11EdgeS000G009082F03AtanDown * q11EdgeS000G009082F03AtanDown) := pow_two q11EdgeS000G009082F03AtanDown
  have hBridge10 : (q11EdgeS000G009082F03AtanDown ^ 2) = N3.frac (2355490041958881) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 408 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 408 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (72511412110589443429012167394085294210088306261874983659774958903067302658401 : Int) * (2355490041958881 : Int) * (((1 * 2 ^ 408 : Nat) : Int) : Int) = (170799909154870039992785166869247448899425868127868147194330594204027988132528458724831209281 : Int) * ((1 * 2 ^ 340 : Nat) : Int) * ((1 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G009082F03AtanP5 * (q11EdgeS000G009082F03AtanDown ^ 2)) = N3.frac (170799909154870039992785166869247448899425868127868147194330594204027988132528458724831209281) (((1 * 2 ^ 408 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 408 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 408 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 408 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 408 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (170799909154870039992785166869247448899425868127868147194330594204027988132528458724831209281 : Int) * ((1 * 2 ^ 408 : Nat) : Int) = (170799909154870039992785166869247448899425868127868147194330594204027988132528458724831209281 : Int) * ((1 * 2 ^ 408 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G009082F03AtanP5 * (q11EdgeS000G009082F03AtanDown ^ 2)) = q11EdgeS000G009082F03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G009082F03AtanDown ^ 2) 5 q11EdgeS000G009082F03AtanP5 q11EdgeS000G009082F03AtanP6 q11EdgeS000G009082F03AtanP5_exact hBridge19
def q11EdgeS000G009082F03AtanSeries : QI := ⟨((160576428299505373059880854269539501645766173459069794022378612859049921571352936250708086023560435317940429124030028646118674936319281 : Rat) / (5005 * 2 ^ 442)), ((160576428351202015619180764234457386383322280079298473714175319968800876922903392125829102299823995437183482619276368236769638707147471 : Rat) / (5005 * 2 ^ 442))⟩
def q11EdgeS000G009082F03AtanShifted : QI := ⟨((160576428299505373059880854269539501645766173459069794022378612859049921571352936250708086023560435317940429124030028646118674936319281 : Rat) / (5005 * 2 ^ 442)), ((160576428351202015619180764234457386383322280079298473714175319968800876922903392125829102299823995437183482619276368236769638707147471 : Rat) / (5005 * 2 ^ 442))⟩
def q11EdgeS000G009082F03AtanPositive : QI := ⟨((1699927353279632819249545949415877427779951222505871704556122272196062041306215677446994465860230793816600806786542832921118075129338018246230278284717 : Rat) / (95462799072265625 * 2 ^ 442)), ((1699927353280618854460031507124990878742017997802825605898417341981843006277115355143968517820555632836039278124042361735064245872007664766483311745619 : Rat) / (95462799072265625 * 2 ^ 442))⟩
def q11EdgeS000G009082F03AtanValue : QI := ⟨((215500337177 : Rat) / 137438953472), ((862001348709 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_5b3b57a345c9697a : q11EdgeS000G009082F03AtanSeries.lo = N3.frac (160576428299505373059880854269539501645766173459069794022378612859049921571352936250708086023560435317940429124030028646118674936319281) (((5005 * 2 ^ 442 : Nat) : Int)) := by simp only [q11EdgeS000G009082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e18441ee57487230 : q11EdgeS000G009082F03AtanSeries.hi = N3.frac (160576428351202015619180764234457386383322280079298473714175319968800876922903392125829102299823995437183482619276368236769638707147471) (((5005 * 2 ^ 442 : Nat) : Int)) := by simp only [q11EdgeS000G009082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G009082F03AtanSeries_exact : atser q11EdgeS000G009082F03AtanRatio = q11EdgeS000G009082F03AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G009082F03AtanRatio q11EdgeS000G009082F03AtanDown q11EdgeS000G009082F03AtanUp q11EdgeS000G009082F03AtanH0 q11EdgeS000G009082F03AtanP6 q11EdgeS000G009082F03AtanSeries
    q11EdgeS000G009082F03AtanDown_exact q11EdgeS000G009082F03AtanUp_exact q11EdgeS000G009082F03AtanH0_exact q11EdgeS000G009082F03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G009082F03AtanDown = N3.frac (48533391) (17179869184) := rfl
  have hBridge5 : q11EdgeS000G009082F03AtanUp = N3.frac (3106137025) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G009082F03AtanH0 = N3.frac (862299431822572025789195987967477628632686757802791330376037041371949300081148177901409563524039808733117) (((385 * 2 ^ 340 : Nat) : Int)) := root158SharedFracBridge_8f6cb71bdffb661c
  have hBridge7 : q11EdgeS000G009082F03AtanP6 = N3.frac (170799909154870039992785166869247448899425868127868147194330594204027988132528458724831209281) (((1 * 2 ^ 408 : Nat) : Int)) := root158SharedFracBridge_9b4281a2b51a6d49
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (17179869184 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17179869183 rfl
  have hInt10 : (0 : Int) * 17179869184 ≤ (48533391 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 48533391 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G009082F03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 374 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 374 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (48533391 : Int) * (862299431822572025789195987967477628632686757802791330376037041371949300081148177901409563524039808733117 : Int) * (((385 * 2 ^ 374 : Nat) : Int) : Int) = (41850315483722730753289132459656887034182981796965172528550382759387991813014696247026669797651561936809582009747 : Int) * 17179869184 * ((385 * 2 ^ 340 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G009082F03AtanDown * q11EdgeS000G009082F03AtanH0) = N3.frac (41850315483722730753289132459656887034182981796965172528550382759387991813014696247026669797651561936809582009747) (((385 * 2 ^ 374 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 408 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 408 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (48533391 : Int) * (170799909154870039992785166869247448899425868127868147194330594204027988132528458724831209281 : Int) * (((1 * 2 ^ 442 : Nat) : Int) : Int) = (8289498773777787205155479682665432313188355333364262784227999711766424122979363505919594489037601871 : Int) * 17179869184 * ((1 * 2 ^ 408 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G009082F03AtanDown * q11EdgeS000G009082F03AtanP6) = N3.frac (8289498773777787205155479682665432313188355333364262784227999711766424122979363505919594489037601871) (((1 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (8289498773777787205155479682665432313188355333364262784227999711766424122979363505919594489037601871 : Int) * 1 * (((13 * 2 ^ 442 : Nat) : Int) : Int) = (8289498773777787205155479682665432313188355333364262784227999711766424122979363505919594489037601871 : Int) * ((1 * 2 ^ 442 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G009082F03AtanDown * q11EdgeS000G009082F03AtanP6) / (13 : Rat)) = N3.frac (8289498773777787205155479682665432313188355333364262784227999711766424122979363505919594489037601871) (((13 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 374 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 374 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((41850315483722730753289132459656887034182981796965172528550382759387991813014696247026669797651561936809582009747 : Int) * ((13 * 2 ^ 442 : Nat) : Int) - (8289498773777787205155479682665432313188355333364262784227999711766424122979363505919594489037601871 : Int) * ((385 * 2 ^ 374 : Nat) : Int)) * (((5005 * 2 ^ 442 : Nat) : Int) : Int) = (160576428299505373059880854269539501645766173459069794022378612859049921571352936250708086023560435317940429124030028646118674936319281 : Int) * ((385 * 2 ^ 374 : Nat) : Int) * ((13 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G009082F03AtanDown * q11EdgeS000G009082F03AtanH0) - ((q11EdgeS000G009082F03AtanDown * q11EdgeS000G009082F03AtanP6) / (13 : Rat))) = N3.frac (160576428299505373059880854269539501645766173459069794022378612859049921571352936250708086023560435317940429124030028646118674936319281) (((5005 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 374 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 374 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((41850315483722730753289132459656887034182981796965172528550382759387991813014696247026669797651561936809582009747 : Int) * ((13 * 2 ^ 442 : Nat) : Int) + (8289498773777787205155479682665432313188355333364262784227999711766424122979363505919594489037601871 : Int) * ((385 * 2 ^ 374 : Nat) : Int)) * (((5005 * 2 ^ 442 : Nat) : Int) : Int) = (160576428299505373059880854269545884559821982355217763741734265241931076604959626733051941583338495464515123233929586733875233889759951 : Int) * ((385 * 2 ^ 374 : Nat) : Int) * ((13 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G009082F03AtanDown * q11EdgeS000G009082F03AtanH0) + ((q11EdgeS000G009082F03AtanDown * q11EdgeS000G009082F03AtanP6) / (13 : Rat))) = N3.frac (160576428299505373059880854269545884559821982355217763741734265241931076604959626733051941583338495464515123233929586733875233889759951) (((5005 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((3106137025 : Int) * 17179869184 - (48533391 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 17179869184 := rfl
  have hBridge43 : (q11EdgeS000G009082F03AtanUp - q11EdgeS000G009082F03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((160576428299505373059880854269545884559821982355217763741734265241931076604959626733051941583338495464515123233929586733875233889759951 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 442 : Nat) : Int)) * (((5005 * 2 ^ 442 : Nat) : Int) : Int) = (160576428351202015619180764234457386383322280079298473714175319968800876922903392125829102299823995437183482619276368236769638707147471 : Int) * ((5005 * 2 ^ 442 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G009082F03AtanDown * q11EdgeS000G009082F03AtanH0) + ((q11EdgeS000G009082F03AtanDown * q11EdgeS000G009082F03AtanP6) / (13 : Rat))) + (q11EdgeS000G009082F03AtanUp - q11EdgeS000G009082F03AtanDown)) = N3.frac (160576428351202015619180764234457386383322280079298473714175319968800876922903392125829102299823995437183482619276368236769638707147471) (((5005 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G009082F03AtanSeries.lo = N3.frac (160576428299505373059880854269539501645766173459069794022378612859049921571352936250708086023560435317940429124030028646118674936319281) (((5005 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_5b3b57a345c9697a
  have hBridge52 : q11EdgeS000G009082F03AtanSeries.hi = N3.frac (160576428351202015619180764234457386383322280079298473714175319968800876922903392125829102299823995437183482619276368236769638707147471) (((5005 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_e18441ee57487230
  have hInt53 : (((5005 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (160576428299505373059880854269539501645766173459069794022378612859049921571352936250708086023560435317940429124030028646118674936319281 : Int) * ((5005 * 2 ^ 442 : Nat) : Int) = (160576428299505373059880854269539501645766173459069794022378612859049921571352936250708086023560435317940429124030028646118674936319281 : Int) * ((5005 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G009082F03AtanDown * q11EdgeS000G009082F03AtanH0) - ((q11EdgeS000G009082F03AtanDown * q11EdgeS000G009082F03AtanP6) / (13 : Rat))) = q11EdgeS000G009082F03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (160576428351202015619180764234457386383322280079298473714175319968800876922903392125829102299823995437183482619276368236769638707147471 : Int) * ((5005 * 2 ^ 442 : Nat) : Int) = (160576428351202015619180764234457386383322280079298473714175319968800876922903392125829102299823995437183482619276368236769638707147471 : Int) * ((5005 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G009082F03AtanDown * q11EdgeS000G009082F03AtanH0) + ((q11EdgeS000G009082F03AtanDown * q11EdgeS000G009082F03AtanP6) / (13 : Rat))) + (q11EdgeS000G009082F03AtanUp - q11EdgeS000G009082F03AtanDown)) = q11EdgeS000G009082F03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_3e63e41bf45e28a5 : q11EdgeS000G009082F03AtanShifted.lo = N3.frac (160576428299505373059880854269539501645766173459069794022378612859049921571352936250708086023560435317940429124030028646118674936319281) (((5005 * 2 ^ 442 : Nat) : Int)) := by simp only [q11EdgeS000G009082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ef5f1330715eb4ea : q11EdgeS000G009082F03AtanShifted.hi = N3.frac (160576428351202015619180764234457386383322280079298473714175319968800876922903392125829102299823995437183482619276368236769638707147471) (((5005 * 2 ^ 442 : Nat) : Int)) := by simp only [q11EdgeS000G009082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G009082F03AtanShifted_exact : atanS q11EdgeS000G009082F03AtanReduced = q11EdgeS000G009082F03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G009082F03AtanReduced q11EdgeS000G009082F03AtanRatio q11EdgeS000G009082F03AtanIndex q11EdgeS000G009082F03AtanSeries q11EdgeS000G009082F03AtanShifted
    q11EdgeS000G009082F03AtanIndex_exact q11EdgeS000G009082F03AtanRatio_exact q11EdgeS000G009082F03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G009082F03AtanSeries.lo = N3.frac (160576428299505373059880854269539501645766173459069794022378612859049921571352936250708086023560435317940429124030028646118674936319281) (((5005 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_5b3b57a345c9697a
  have hBridge5 : q11EdgeS000G009082F03AtanSeries.hi = N3.frac (160576428351202015619180764234457386383322280079298473714175319968800876922903392125829102299823995437183482619276368236769638707147471) (((5005 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_e18441ee57487230
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 442 : Nat) : Int) + (160576428299505373059880854269539501645766173459069794022378612859049921571352936250708086023560435317940429124030028646118674936319281 : Int) * 1) * (((5005 * 2 ^ 442 : Nat) : Int) : Int) = (160576428299505373059880854269539501645766173459069794022378612859049921571352936250708086023560435317940429124030028646118674936319281 : Int) * 1 * ((5005 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G009082F03AtanSeries.lo) = N3.frac (160576428299505373059880854269539501645766173459069794022378612859049921571352936250708086023560435317940429124030028646118674936319281) (((5005 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 442 : Nat) : Int) + (160576428351202015619180764234457386383322280079298473714175319968800876922903392125829102299823995437183482619276368236769638707147471 : Int) * 1) * (((5005 * 2 ^ 442 : Nat) : Int) : Int) = (160576428351202015619180764234457386383322280079298473714175319968800876922903392125829102299823995437183482619276368236769638707147471 : Int) * 1 * ((5005 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G009082F03AtanSeries.hi) = N3.frac (160576428351202015619180764234457386383322280079298473714175319968800876922903392125829102299823995437183482619276368236769638707147471) (((5005 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G009082F03AtanShifted.lo = N3.frac (160576428299505373059880854269539501645766173459069794022378612859049921571352936250708086023560435317940429124030028646118674936319281) (((5005 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_3e63e41bf45e28a5
  have hBridge17 : q11EdgeS000G009082F03AtanShifted.hi = N3.frac (160576428351202015619180764234457386383322280079298473714175319968800876922903392125829102299823995437183482619276368236769638707147471) (((5005 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_ef5f1330715eb4ea
  have hInt18 : (((5005 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (160576428299505373059880854269539501645766173459069794022378612859049921571352936250708086023560435317940429124030028646118674936319281 : Int) * ((5005 * 2 ^ 442 : Nat) : Int) = (160576428299505373059880854269539501645766173459069794022378612859049921571352936250708086023560435317940429124030028646118674936319281 : Int) * ((5005 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G009082F03AtanSeries.lo) = q11EdgeS000G009082F03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (160576428351202015619180764234457386383322280079298473714175319968800876922903392125829102299823995437183482619276368236769638707147471 : Int) * ((5005 * 2 ^ 442 : Nat) : Int) = (160576428351202015619180764234457386383322280079298473714175319968800876922903392125829102299823995437183482619276368236769638707147471 : Int) * ((5005 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G009082F03AtanSeries.hi) = q11EdgeS000G009082F03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G009082F03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_a43c0c20a402db76 : q11EdgeS000G009082F03AtanPositive.lo = N3.frac (1699927353279632819249545949415877427779951222505871704556122272196062041306215677446994465860230793816600806786542832921118075129338018246230278284717) (((95462799072265625 * 2 ^ 442 : Nat) : Int)) := by simp only [q11EdgeS000G009082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_91ff434e74f40707 : q11EdgeS000G009082F03AtanPositive.hi = N3.frac (1699927353280618854460031507124990878742017997802825605898417341981843006277115355143968517820555632836039278124042361735064245872007664766483311745619) (((95462799072265625 * 2 ^ 442 : Nat) : Int)) := by simp only [q11EdgeS000G009082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G009082F03AtanPositive_exact : atanP q11EdgeS000G009082F03AtanMagnitude = q11EdgeS000G009082F03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G009082F03AtanMagnitude q11EdgeS000G009082F03AtanReduced q11EdgeS000G009082F03AtanShifted q11EdgeS000G009082F03AtanPositive
    q11EdgeS000G009082F03AtanReduced_exact q11EdgeS000G009082F03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G009082F03AtanMagnitude = N3.frac (107003221975760109281) (302285725000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (302285725000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 302285724999999999 rfl
  have hInt7 : (1 : Int) * 302285725000000000 < (107003221975760109281 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 106700936250760109280 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G009082F03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G009082F03AtanShifted.lo = N3.frac (160576428299505373059880854269539501645766173459069794022378612859049921571352936250708086023560435317940429124030028646118674936319281) (((5005 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_3e63e41bf45e28a5
  have hBridge24 : q11EdgeS000G009082F03AtanShifted.hi = N3.frac (160576428351202015619180764234457386383322280079298473714175319968800876922903392125829102299823995437183482619276368236769638707147471) (((5005 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_ef5f1330715eb4ea
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 442 : Nat) : Int) - (160576428351202015619180764234457386383322280079298473714175319968800876922903392125829102299823995437183482619276368236769638707147471 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 442 : Nat) : Int) : Int) = (1699927353279632819249545949415877427779951222505871704556122272196062041306215677446994465860230793816600806786542832921118075129338018246230278284717 : Int) * 100000000000000000000 * ((5005 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G009082F03AtanShifted.hi) = N3.frac (1699927353279632819249545949415877427779951222505871704556122272196062041306215677446994465860230793816600806786542832921118075129338018246230278284717) (((95462799072265625 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 442 : Nat) : Int) - (160576428299505373059880854269539501645766173459069794022378612859049921571352936250708086023560435317940429124030028646118674936319281 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 442 : Nat) : Int) : Int) = (1699927353280618854460031507124990878742017997802825605898417341981843006277115355143968517820555632836039278124042361735064245872007664766483311745619 : Int) * 200000000000000000000 * ((5005 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G009082F03AtanShifted.lo) = N3.frac (1699927353280618854460031507124990878742017997802825605898417341981843006277115355143968517820555632836039278124042361735064245872007664766483311745619) (((95462799072265625 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G009082F03AtanPositive.lo = N3.frac (1699927353279632819249545949415877427779951222505871704556122272196062041306215677446994465860230793816600806786542832921118075129338018246230278284717) (((95462799072265625 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_a43c0c20a402db76
  have hBridge46 : q11EdgeS000G009082F03AtanPositive.hi = N3.frac (1699927353280618854460031507124990878742017997802825605898417341981843006277115355143968517820555632836039278124042361735064245872007664766483311745619) (((95462799072265625 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_91ff434e74f40707
  have hInt47 : (((95462799072265625 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (1699927353279632819249545949415877427779951222505871704556122272196062041306215677446994465860230793816600806786542832921118075129338018246230278284717 : Int) * ((95462799072265625 * 2 ^ 442 : Nat) : Int) = (1699927353279632819249545949415877427779951222505871704556122272196062041306215677446994465860230793816600806786542832921118075129338018246230278284717 : Int) * ((95462799072265625 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G009082F03AtanShifted.hi) = q11EdgeS000G009082F03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (1699927353280618854460031507124990878742017997802825605898417341981843006277115355143968517820555632836039278124042361735064245872007664766483311745619 : Int) * ((95462799072265625 * 2 ^ 442 : Nat) : Int) = (1699927353280618854460031507124990878742017997802825605898417341981843006277115355143968517820555632836039278124042361735064245872007664766483311745619 : Int) * ((95462799072265625 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G009082F03AtanShifted.lo) = q11EdgeS000G009082F03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G009082F03AtanValue_exact : atanI q11EdgeS000G009082F03AtanArgument = q11EdgeS000G009082F03AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G009082F03AtanArgument q11EdgeS000G009082F03AtanMagnitude q11EdgeS000G009082F03AtanPositive q11EdgeS000G009082F03AtanValue
    q11EdgeS000G009082F03AtanMagnitude_exact q11EdgeS000G009082F03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G009082F03AtanArgument = N3.frac (107003221975760109281) (302285725000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (302285725000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 302285724999999999 rfl
  have hInt7 : (0 : Int) * 302285725000000000 ≤ (107003221975760109281 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 107003221975760109281 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G009082F03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G009082F03AtanPositive.lo = N3.frac (1699927353279632819249545949415877427779951222505871704556122272196062041306215677446994465860230793816600806786542832921118075129338018246230278284717) (((95462799072265625 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_a43c0c20a402db76
  have hBridge10 : q11EdgeS000G009082F03AtanPositive.hi = N3.frac (1699927353280618854460031507124990878742017997802825605898417341981843006277115355143968517820555632836039278124042361735064245872007664766483311745619) (((95462799072265625 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_91ff434e74f40707
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 442) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1724002697416 : Int) * ((95462799072265625 * 2 ^ 442 : Nat) : Int) ≤ (1699927353279632819249545949415877427779951222505871704556122272196062041306215677446994465860230793816600806786542832921118075129338018246230278284717 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 909799857056175720697188222663958737926950541557193814018392588028471381626302588229462520100799817425744026712480607977105439388242052566653853499392 rfl
  have hInt13 : (1699927353279632819249545949415877427779951222505871704556122272196062041306215677446994465860230793816600806786542832921118075129338018246230278284717 : Int) * 1099511627776 < ((1724002697416 : Int)+1) * ((95462799072265625 * 2 ^ 442 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 174357316309033527130152636057614225799562549244053214007251966735292653183631493279527472286014134791243708511099460538833284042157947433346146500607 rfl
  have hBridge14 : (rdn q11EdgeS000G009082F03AtanPositive.lo) = N3.frac (1724002697416) 1099511627776 := root129_rdn_cert (1724002697416 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 442) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1724002697418 : Int)-1) * ((95462799072265625 * 2 ^ 442 : Nat) : Int) < (1699927353280618854460031507124990878742017997802825605898417341981843006277115355143968517820555632836039278124042361735064245872007664766483311745619 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 909799863016392812956363341101179110161447290056510321856292447814648442610071247251640047701939190979983087343869382775896581267789024564806726713343 rfl
  have hInt17 : (1699927353280618854460031507124990878742017997802825605898417341981843006277115355143968517820555632836039278124042361735064245872007664766483311745619 : Int) * 1099511627776 ≤ (1724002697418 : Int) * ((95462799072265625 * 2 ^ 442 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 174357310348816434870977517620393853565065800744736706169352106949115592199862834257349944684874761237004647879710685740042142162610975435193273286656 rfl
  have hBridge18 : (rup q11EdgeS000G009082F03AtanPositive.hi) = N3.frac (1724002697418) 1099511627776 := root129_rup_cert (1724002697418 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G009082F03AtanValue.lo = N3.frac (215500337177) (137438953472) := rfl
  have hBridge20 : q11EdgeS000G009082F03AtanValue.hi = N3.frac (862001348709) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1724002697416 : Int) * 137438953472 = (215500337177 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G009082F03AtanPositive.lo) = q11EdgeS000G009082F03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1724002697418 : Int) * 549755813888 = (862001348709 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G009082F03AtanPositive.hi) = q11EdgeS000G009082F03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G009082F03 : EV := ⟨⟨((1267057021081 : Rat) / 274877906944), ((5068228084331 : Rat) / 1099511627776)⟩, ⟨((976375956277 : Rat) / 549755813888), ((1952751912555 : Rat) / 1099511627776)⟩, ⟨((215500337177 : Rat) / 137438953472), ((862001348709 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS000G009082F03AtU_exact : edge q11EdgeS000G009082F03U q11EdgeS000G009082Y = q11EdgeS000G009082F03 := by
  refine q11Edge082_exact q11EdgeS000G009082F03U q11EdgeS000G009082Y q11EdgeS000G009082F03LogArgument q11EdgeS000G009082F03AtanArgument q11EdgeS000G009082F03LogValue q11EdgeS000G009082F03AtanValue q11EdgeS000G009082F03
    q11EdgeS000G009082F03LogArgument_exact q11EdgeS000G009082F03AtanArgument_exact q11EdgeS000G009082F03LogValue_exact q11EdgeS000G009082F03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G009082F03U = N3.frac (7383222316327447540389) (1250066367045031805000) := rfl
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
  have hInt18 : (0 : Int) * 1250066367045031805000 ≤ (7383222316327447540389 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7383222316327447540389 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G009082F03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250013273409006361 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250013273409006360 rfl
  have hInt22 : (0 : Int) * 250013273409006361 ≤ (4171543005000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4171543005000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G009082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G009082F03LogValue.lo = N3.frac (976375956277) (274877906944) := rfl
  have hBridge25 : q11EdgeS000G009082F03LogValue.hi = N3.frac (1952751912555) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (976375956277 : Int) * (549755813888 : Int) = (976375956277 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G009082F03LogValue.lo) = N3.frac (976375956277) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1952751912555 : Int) * (1099511627776 : Int) = (1952751912555 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G009082F03LogValue.hi) = N3.frac (1952751912555) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G009082F03AtanValue.lo = N3.frac (215500337177) (137438953472) := rfl
  have hBridge37 : q11EdgeS000G009082F03AtanValue.hi = N3.frac (862001348709) (549755813888) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((976375956277 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (426620142389 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G009082F03LogValue.lo) - (1 : Rat)) = N3.frac (426620142389) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1250066367045031805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (687231253028856801504620707840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (7383222316327447540389 : Int) * (426620142389 : Int) * (687231253028856801504620707840000 : Int) = (3149831355881258069229683008449321 : Int) * 1250066367045031805000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS000G009082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G009082F03LogValue.lo) - (1 : Rat))) = N3.frac (3149831355881258069229683008449321) (687231253028856801504620707840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250013273409006361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (536899416428794376175484928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (4171543005000000 : Int) * (215500337177 : Int) * (536899416428794376175484928 : Int) = (14046389439466496826328125 : Int) * 250013273409006361 * 137438953472 := rfl
  have hBridge52 : (q11EdgeS000G009082Y * q11EdgeS000G009082F03AtanValue.lo) = N3.frac (14046389439466496826328125) (536899416428794376175484928) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (687231253028856801504620707840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (536899416428794376175484928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (687231253028856801504620707840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((3149831355881258069229683008449321 : Int) * 536899416428794376175484928 + (14046389439466496826328125 : Int) * 687231253028856801504620707840000) * (687231253028856801504620707840000 : Int) = (3167810734363775185167383008449321 : Int) * 687231253028856801504620707840000 * 536899416428794376175484928 := rfl
  have hBridge57 : ((q11EdgeS000G009082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G009082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G009082Y * q11EdgeS000G009082F03AtanValue.lo)) = N3.frac (3167810734363775185167383008449321) (687231253028856801504620707840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1952751912555 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (853240284779 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G009082F03LogValue.hi) - (1 : Rat)) = N3.frac (853240284779) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1250066367045031805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1374462506057713603009241415680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (7383222316327447540389 : Int) * (853240284779 : Int) * (1374462506057713603009241415680000 : Int) = (6299662711769899360775693464439031 : Int) * 1250066367045031805000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS000G009082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G009082F03LogValue.hi) - (1 : Rat))) = N3.frac (6299662711769899360775693464439031) (1374462506057713603009241415680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250013273409006361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2147597665715177504701939712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (4171543005000000 : Int) * (862001348709 : Int) * (2147597665715177504701939712 : Int) = (56185557757931167664765625 : Int) * 250013273409006361 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS000G009082Y * q11EdgeS000G009082F03AtanValue.hi) = N3.frac (56185557757931167664765625) (2147597665715177504701939712) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1374462506057713603009241415680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2147597665715177504701939712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1374462506057713603009241415680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((6299662711769899360775693464439031 : Int) * 2147597665715177504701939712 + (56185557757931167664765625 : Int) * 1374462506057713603009241415680000) * (1374462506057713603009241415680000 : Int) = (6335621468734975308081143464439031 : Int) * 1374462506057713603009241415680000 * 2147597665715177504701939712 := rfl
  have hBridge77 : ((q11EdgeS000G009082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G009082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G009082Y * q11EdgeS000G009082F03AtanValue.hi)) = N3.frac (6335621468734975308081143464439031) (1374462506057713603009241415680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (687231253028856801504620707840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (5068228084324 : Int) * 687231253028856801504620707840000 ≤ (3167810734363775185167383008449321 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 575363790423371712012806411780096 rfl
  have hInt80 : (3167810734363775185167383008449321 : Int) * 1099511627776 < ((5068228084324 : Int)+1) * 687231253028856801504620707840000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 111867462605485089491814296059903 rfl
  have hBridge81 : (rdn ((q11EdgeS000G009082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G009082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G009082Y * q11EdgeS000G009082F03AtanValue.lo))) = N3.frac (5068228084324) 1099511627776 := root129_rdn_cert (5068228084324 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1374462506057713603009241415680000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((5068228084331 : Int)-1) * 1374462506057713603009241415680000 < (6335621468734975308081143464439031 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1067757932155394198399321223725055 rfl
  have hInt84 : (6335621468734975308081143464439031 : Int) * 1099511627776 ≤ (5068228084331 : Int) * 1374462506057713603009241415680000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 306704573902319404609920191954944 rfl
  have hBridge85 : (rup ((q11EdgeS000G009082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G009082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G009082Y * q11EdgeS000G009082F03AtanValue.hi))) = N3.frac (5068228084331) 1099511627776 := root129_rup_cert (5068228084331 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G009082F03.g.lo = N3.frac (1267057021081) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (5068228084324 : Int) * 274877906944 = (1267057021081 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G009082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G009082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G009082Y * q11EdgeS000G009082F03AtanValue.lo))) = q11EdgeS000G009082F03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G009082F03.g.hi = N3.frac (5068228084331) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5068228084331 : Int) * 1099511627776 = (5068228084331 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G009082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G009082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G009082Y * q11EdgeS000G009082F03AtanValue.hi))) = q11EdgeS000G009082F03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G009082F03.l.lo = N3.frac (976375956277) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (976375956277 : Int) * 549755813888 = (976375956277 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G009082F03LogValue.lo) = q11EdgeS000G009082F03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G009082F03.l.hi = N3.frac (1952751912555) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1952751912555 : Int) * 1099511627776 = (1952751912555 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G009082F03LogValue.hi) = q11EdgeS000G009082F03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G009082F03.a.lo = N3.frac (215500337177) (137438953472) := rfl
  have hInt107 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (215500337177 : Int) * 137438953472 = (215500337177 : Int) * 137438953472 := rfl
  have hBridge110 : q11EdgeS000G009082F03AtanValue.lo = q11EdgeS000G009082F03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G009082F03.a.hi = N3.frac (862001348709) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (862001348709 : Int) * 549755813888 = (862001348709 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS000G009082F03AtanValue.hi = q11EdgeS000G009082F03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G009082F03_exact : edge (q11EdgeS000G009082X + frequencyEdge 3) q11EdgeS000G009082Y = q11EdgeS000G009082F03 := by
  rw [q11EdgeS000G009082F03U_exact]
  exact q11EdgeS000G009082F03AtU_exact

end Li2Lean.P0.Q11Data
end
